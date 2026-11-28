/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Mathlib.Combinatorics.SimpleGraph.Clique
import CslibFrontier.Computability.PCP.Approximation.PoljakSubdivision
import CslibFrontier.Computability.PCP.Approximation.MaxCSP
import CslibFrontier.Computability.PCP.Encoded.DegreeReduction
import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum vertex cover on triangle-free graphs is NP-hard to approximate relative to edge count

For finite simple graphs `G` (`Cslib.Complexity.Graph`, read on `G.induced`), we consider the gap
problem `GapTriangleFreeEdgeVertexCover r α M₀` restricted to triangle-free graphs (`CliqueFree 3`)
without isolated declared vertices and with at least `max 1 M₀` edges: yes-instances have a vertex
cover of at most `r * |E|` vertices, and no-instances require at least `(1 + α) * r * |E|` vertices.

Composing Dinur's `GapTwoCSP_npHard` with edge repetition, arithmetic-expander degree
reduction (`Cslib.PCP.Encoded.Graph.degreeReduce`), a bounded-edge label-conflict graph, Poljak's
`2`-subdivision, and padding with disjoint `K₂` and `P₃` components yields universal
constants `0 < r < 1` and `0 < α < 1 / r - 1` for which `GapTriangleFreeEdgeVertexCover r α M₀` is
NP-hard for every `M₀ : ℕ`.

## Main definitions

* `Cslib.Complexity.GapTriangleFreeEdgeVertexCover`: minimum vertex cover gap problem on valid
  triangle-free graphs with thresholds proportional to `G.induced.edgeFinset.card`.

## Main results

* `Cslib.Complexity.disjoint_gapTriangleFreeEdgeVertexCover`,
  `Cslib.Complexity.mem_yes_gapTriangleFreeEdgeVertexCover`,
  `Cslib.Complexity.mem_no_gapTriangleFreeEdgeVertexCover`: disjointness and yes/no
  characterizations.
* `Cslib.Complexity.exists_npHard_gapTriangleFreeEdgeVertexCover`: constant-factor NP-hardness for
  universal `0 < r < 1`, `0 < α < 1 / r - 1`, and arbitrary `M₀ : ℕ`.
* `Cslib.Complexity.exists_notMem_PromiseP_gapTriangleFreeEdgeVertexCover`: separation from
  `PromiseP` unless `P = NP`.
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM ComputableInPolyTime

/-- The promise gap problem for **minimum vertex cover on triangle-free graphs with thresholds
proportional to the edge count**: yes-instances are triangle-free graphs without isolated vertices
with at least `max 1 M₀` edges and `vertexCoverNum ≤ r * |E|`, while no-instances satisfy
`vertexCoverNum ≥ (1 + α) * r * |E|` (when `r * |E| < (1 + α) * r * |E|`). -/
noncomputable def GapTriangleFreeEdgeVertexCover (r α : ℝ) (M₀ : ℕ) :
    PromiseProblem Cslib.Complexity.Graph :=
  (PromiseProblem.gapMin
    (fun G => (G.vertexCoverNum : ℝ))
    (fun G => r * (G.induced.edgeFinset.card : ℝ))
    (fun G => (1 + α) * r * (G.induced.edgeFinset.card : ℝ))).restrict
    {G | G.induced.CliqueFree 3 ∧
      (∀ v : {v // v ∈ G.vertices}, ∃ w : {v // v ∈ G.vertices}, G.induced.Adj v w) ∧
      max 1 M₀ ≤ G.induced.edgeFinset.card}

/-- Yes- and no-sets of `GapTriangleFreeEdgeVertexCover r α M₀` are disjoint. -/
@[simp]
theorem disjoint_gapTriangleFreeEdgeVertexCover (r α : ℝ) (M₀ : ℕ) :
    Disjoint (GapTriangleFreeEdgeVertexCover r α M₀).yes
      (GapTriangleFreeEdgeVertexCover r α M₀).no := by
  exact (GapTriangleFreeEdgeVertexCover r α M₀).disjoint

/-- Membership in the yes-set of `GapTriangleFreeEdgeVertexCover r α M₀`. -/
theorem mem_yes_gapTriangleFreeEdgeVertexCover {r α : ℝ} {M₀ : ℕ}
    {G : Cslib.Complexity.Graph} :
    G ∈ (GapTriangleFreeEdgeVertexCover r α M₀).yes ↔
      (G.vertexCoverNum : ℝ) ≤ r * (G.induced.edgeFinset.card : ℝ) ∧
        G.induced.CliqueFree 3 ∧
        (∀ v : {v // v ∈ G.vertices}, ∃ w : {v // v ∈ G.vertices}, G.induced.Adj v w) ∧
        max 1 M₀ ≤ G.induced.edgeFinset.card := by
  rfl

/-- For `0 < r` and `0 < α`, membership in the no-set of `GapTriangleFreeEdgeVertexCover r α M₀`
simplifies to the lower bound `(1 + α) * r * |E| ≤ vertexCoverNum` on valid instances. -/
theorem mem_no_gapTriangleFreeEdgeVertexCover {r α : ℝ} {M₀ : ℕ}
    (hr : 0 < r) (hα : 0 < α) {G : Cslib.Complexity.Graph} :
    G ∈ (GapTriangleFreeEdgeVertexCover r α M₀).no ↔
      (1 + α) * r * (G.induced.edgeFinset.card : ℝ) ≤ (G.vertexCoverNum : ℝ) ∧
        G.induced.CliqueFree 3 ∧
        (∀ v : {v // v ∈ G.vertices}, ∃ w : {v // v ∈ G.vertices}, G.induced.Adj v w) ∧
        max 1 M₀ ≤ G.induced.edgeFinset.card := by
  simp only [GapTriangleFreeEdgeVertexCover, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMin, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨hle, _⟩, hval⟩ => ⟨hle, hval⟩, fun ⟨hle, hval⟩ => ⟨⟨hle, ?_⟩, hval⟩⟩
  have hm1 : 1 ≤ G.induced.edgeFinset.card := (le_max_left 1 M₀).trans hval.2.2
  have hm : (0 : ℝ) < (G.induced.edgeFinset.card : ℝ) := by exact_mod_cast hm1
  have hpos : 0 < α * r * (G.induced.edgeFinset.card : ℝ) := mul_pos (mul_pos hα hr) hm
  linarith [show (1 + α) * r * (G.induced.edgeFinset.card : ℝ) =
      r * (G.induced.edgeFinset.card : ℝ) + α * r * (G.induced.edgeFinset.card : ℝ) by ring]

/-! ### Private Reduction Pipeline -/

private abbrev Alphabet : Type := Bool × (Fin 6 → Bool)

private abbrev Constraint : Type := Alphabet → Alphabet → Bool

private abbrev ExpLabel : Type := Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257

@[irreducible] private noncomputable def expLabels : List ExpLabel :=
  (@Finset.univ ExpLabel (Fintype.ofFinite ExpLabel)).toList

@[irreducible] private noncomputable def dRot : ℕ := Nat.card ExpLabel

private lemma card_expLabel_eq_dRot : Fintype.card ExpLabel = dRot := by
  unfold dRot
  exact Nat.card_eq_fintype_card.symm

private lemma card_unit_sum_expLabel : Fintype.card (Unit ⊕ ExpLabel) = 1 + dRot := by
  rw [← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_unique]
  unfold dRot
  rfl

private lemma nodup_expLabels : expLabels.Nodup := by
  unfold expLabels
  exact @Finset.nodup_toList ExpLabel (@Finset.univ ExpLabel (Fintype.ofFinite ExpLabel))

private lemma mem_expLabels (d : ExpLabel) : d ∈ expLabels := by
  unfold expLabels
  exact (@Finset.mem_toList ExpLabel d
    (@Finset.univ ExpLabel (Fintype.ofFinite ExpLabel))).mpr
    (@Finset.mem_univ ExpLabel (Fintype.ofFinite ExpLabel) d)

private lemma length_expLabels : expLabels.length = dRot := by
  unfold expLabels dRot
  rw [Finset.length_toList, @Finset.card_univ ExpLabel (Fintype.ofFinite ExpLabel),
    @Nat.card_eq_fintype_card ExpLabel (Fintype.ofFinite ExpLabel)]

private lemma dRot_pos : 0 < dRot := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  rw [← card_expLabel_eq_dRot,
    Cslib.RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm]
  positivity

private lemma card_alphabet : Fintype.card Alphabet = 128 := by
  simp [Alphabet, Fintype.card_prod]

private noncomputable def equivAlphabet : Fin 128 ≃ Alphabet :=
  Fintype.equivOfCardEq (by simp [Alphabet, Fintype.card_prod])

@[irreducible] private noncomputable def alphabetPairs : List (Fin 128 × Fin 128) :=
  (@Finset.univ (Fin 128 × Fin 128) (Fintype.ofFinite (Fin 128 × Fin 128))).toList

private lemma mem_alphabetPairs (p : Fin 128 × Fin 128) : p ∈ alphabetPairs := by
  unfold alphabetPairs
  exact (@Finset.mem_toList (Fin 128 × Fin 128) p
    (@Finset.univ (Fin 128 × Fin 128) (Fintype.ofFinite (Fin 128 × Fin 128)))).mpr
    (@Finset.mem_univ (Fin 128 × Fin 128) (Fintype.ofFinite (Fin 128 × Fin 128)) p)

private lemma length_alphabetPairs : alphabetPairs.length = 16384 := by
  unfold alphabetPairs
  rw [Finset.length_toList,
    @Finset.card_univ (Fin 128 × Fin 128) (Fintype.ofFinite (Fin 128 × Fin 128)),
    ← @Nat.card_eq_fintype_card (Fin 128 × Fin 128) (Fintype.ofFinite (Fin 128 × Fin 128)),
    Nat.card_prod, Nat.card_fin]

private noncomputable def μExp : ℝ := 1 - 9 / (400 * (257 : ℝ) ^ 16)

private lemma μExp_lt_one : μExp < 1 := by
  unfold μExp
  norm_num

private noncomputable def cDeg : ℝ :=
  min 1 ((1 - μExp) * (dRot : ℝ)) / (2 * (1 + (dRot : ℝ)))

private lemma cDeg_pos : 0 < cDeg := by
  have hd : (0 : ℝ) < (dRot : ℝ) := by exact_mod_cast dRot_pos
  have h1 : 0 < 1 - μExp := sub_pos.2 μExp_lt_one
  unfold cDeg
  exact div_pos (lt_min one_pos (mul_pos h1 hd)) (by positivity)

private lemma cDeg_le_half : cDeg ≤ 1 / 2 := by
  have hd : (0 : ℝ) ≤ (dRot : ℝ) := Nat.cast_nonneg _
  have hnum : min 1 ((1 - μExp) * (dRot : ℝ)) ≤ 1 := min_le_left _ _
  have hden : (2 : ℝ) ≤ 2 * (1 + (dRot : ℝ)) := by linarith
  unfold cDeg
  calc min 1 ((1 - μExp) * (dRot : ℝ)) / (2 * (1 + (dRot : ℝ)))
      ≤ 1 / (2 * (1 + (dRot : ℝ))) := by gcongr
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hden

private noncomputable def ε₁ : ℝ := cDeg * (1 / 2 ^ 61)

private lemma ε₁_pos : 0 < ε₁ := mul_pos cDeg_pos (by positivity)

private lemma ε₁_lt_one : ε₁ < 1 := by
  unfold ε₁
  have h := cDeg_le_half
  nlinarith

@[irreducible] private noncomputable def B₀ : ℕ := 32768 * (2 + dRot)

private lemma B₀_ge : 65536 ≤ B₀ := by
  unfold B₀
  exact le_trans (by norm_num : 65536 ≤ 32768 * 2)
    (Nat.mul_le_mul_left 32768 (Nat.le_add_right 2 dRot))

private noncomputable def rConst : ℝ := (254 + 2 * (B₀ : ℝ)) / (4 * (B₀ : ℝ))

private noncomputable def αConst : ℝ := ε₁ / (254 + 2 * (B₀ : ℝ))

private lemma rConst_bounds : 0 < rConst ∧ rConst < 1 := by
  have hB : (65536 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast B₀_ge
  unfold rConst
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]
    linarith

private lemma αConst_bounds : 0 < αConst ∧ αConst < 1 / rConst - 1 := by
  have hB : (65536 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast B₀_ge
  have hεpos := ε₁_pos
  have hεlt := ε₁_lt_one
  unfold αConst rConst
  refine ⟨div_pos hεpos (by linarith), ?_⟩
  have hne : (254 + 2 * (B₀ : ℝ)) ≠ 0 := by linarith
  have hBne : (4 * (B₀ : ℝ)) ≠ 0 := by linarith
  have hrew : 1 / ((254 + 2 * (B₀ : ℝ)) / (4 * (B₀ : ℝ))) - 1 =
      (2 * (B₀ : ℝ) - 254) / (254 + 2 * (B₀ : ℝ)) := by
    field_simp
    ring
  rw [hrew]
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-! #### Step 1: Nonempty Guard and `K`-Fold Edge Repetition -/

private def fallbackGraph : Cslib.PCP.Encoded.Graph Constraint :=
  ⟨1, [⟨0, 0, fun _ _ => true⟩]⟩

private def nonemptyGraph (g : Cslib.PCP.Encoded.Graph Constraint) :
    Cslib.PCP.Encoded.Graph Constraint :=
  if g.edges.isEmpty then fallbackGraph else g

private def padRepeat (K : ℕ) (g : Cslib.PCP.Encoded.Graph Constraint) :
    Cslib.PCP.Encoded.Graph Constraint :=
  ⟨(nonemptyGraph g).vertices, (List.replicate K (nonemptyGraph g).edges).flatten⟩

private lemma countP_flatten_replicate {β : Type*} (K : ℕ) (L : List β) (p : β → Bool) :
    (List.replicate K L).flatten.countP p = K * L.countP p := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.countP_append, ih]
    ring

private lemma length_flatten_replicate {β : Type*} (K : ℕ) (L : List β) :
    (List.replicate K L).flatten.length = K * L.length := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    ring

private lemma one_le_edges_nonemptyGraph (g : Cslib.PCP.Encoded.Graph Constraint) :
    1 ≤ (nonemptyGraph g).edges.length := by
  unfold nonemptyGraph fallbackGraph
  split_ifs with h
  · simp
  · cases he : g.edges with
    | nil => simp [he] at h
    | cons _ _ => simp

private lemma le_edges_padRepeat {K : ℕ} (g : Cslib.PCP.Encoded.Graph Constraint) :
    K ≤ (padRepeat K g).edges.length := by
  rw [padRepeat, length_flatten_replicate]
  exact Nat.le_mul_of_pos_right K (one_le_edges_nonemptyGraph g)

private lemma unsatFrac_nonemptyGraph (g : Cslib.PCP.Encoded.Graph Constraint)
    (σ : ℕ → Alphabet) :
    ((nonemptyGraph g).toGraph id).unsatFrac σ = (g.toGraph id).unsatFrac σ := by
  unfold nonemptyGraph fallbackGraph
  cases h : g.edges.isEmpty
  · simp
  · have hnil : g.edges = [] := List.isEmpty_iff.1 h
    simp only [↓reduceIte, Cslib.PCP.Encoded.Graph.unsatFrac_toGraph, hnil]
    simp

private lemma unsatFrac_padRepeat {K : ℕ} (hK : 1 ≤ K)
    (g : Cslib.PCP.Encoded.Graph Constraint) (σ : ℕ → Alphabet) :
    ((padRepeat K g).toGraph id).unsatFrac σ = (g.toGraph id).unsatFrac σ := by
  rw [ ← unsatFrac_nonemptyGraph g σ, Cslib.PCP.Encoded.Graph.unsatFrac_toGraph,
    Cslib.PCP.Encoded.Graph.unsatFrac_toGraph]
  simp only [padRepeat, countP_flatten_replicate, length_flatten_replicate, Nat.cast_mul]
  have hKne : (K : ℝ) ≠ 0 := by positivity
  exact mul_div_mul_left _ _ hKne

private lemma unsatVal_padRepeat {K : ℕ} (hK : 1 ≤ K)
    (g : Cslib.PCP.Encoded.Graph Constraint) :
    ((padRepeat K g).toGraph id).unsatVal = (g.toGraph id).unsatVal :=
  iInf_congr (unsatFrac_padRepeat hK g)

private lemma satisfiable_padRepeat_iff {K : ℕ} (hK : 1 ≤ K)
    (g : Cslib.PCP.Encoded.Graph Constraint) :
    ((padRepeat K g).toGraph id).Satisfiable ↔ (g.toGraph id).Satisfiable := by
  have : Nonempty Alphabet := ⟨(false, fun _ => false)⟩
  rw [← ConstraintGraph.unsatVal_eq_zero_iff, ← ConstraintGraph.unsatVal_eq_zero_iff,
    unsatVal_padRepeat hK g]

private lemma isPolyTime_nonemptyGraph :
    ComputableInPolyTime nonemptyGraph
      (Cslib.PCP.Encoded.Graph.encoding Cslib.PCP.Encoded.encConstraintTable)
      (Cslib.PCP.Encoded.Graph.encoding Cslib.PCP.Encoded.encConstraintTable) := by
  unfold nonemptyGraph
  have hempty : ComputableInPolyTime
      (fun g : Cslib.PCP.Encoded.Graph Constraint => g.edges.isEmpty)
      (Cslib.PCP.Encoded.Graph.encoding Cslib.PCP.Encoded.encConstraintTable) encBool :=
    (listIsEmpty' (Cslib.PCP.Encoded.Edge.encoding Cslib.PCP.Encoded.encConstraintTable)).comp
      (Cslib.PCP.Encoded.Graph.isPolyTime_edges id')
  exact hempty.ite (const fallbackGraph) id'

private lemma isPolyTime_padRepeat (K : ℕ) :
    ComputableInPolyTime (padRepeat K)
      (Cslib.PCP.Encoded.Graph.encoding Cslib.PCP.Encoded.encConstraintTable)
      (Cslib.PCP.Encoded.Graph.encoding Cslib.PCP.Encoded.encConstraintTable) := by
  have hne := isPolyTime_nonemptyGraph
  unfold padRepeat
  refine Cslib.PCP.Encoded.Graph.isPolyTime_mk
    (Cslib.PCP.Encoded.Graph.isPolyTime_vertices hne) ?_
  exact (flatten (Cslib.PCP.Encoded.Edge.encoding Cslib.PCP.Encoded.encConstraintTable)).comp
    (replicate (const K) (Cslib.PCP.Encoded.Graph.isPolyTime_edges hne))

/-! #### Step 2: Expander Degree Reduction -/

private noncomputable def degRedGraph (g₀ : Cslib.PCP.Encoded.Graph Constraint) :
    Cslib.PCP.Encoded.Graph (Option (Bool × Constraint)) :=
  g₀.degreeReduce (fun _ _ => true) Cslib.RotationMap.arithmeticExpanderRotate expLabels

private lemma isPolyTime_degRedGraph :
    ComputableInPolyTime degRedGraph
      (Cslib.PCP.Encoded.Graph.encoding Cslib.PCP.Encoded.encConstraintTable)
      (Cslib.PCP.Encoded.Graph.encoding
        (Cslib.PCP.Encoded.Graph.encDegreeReduceConstraint
          Cslib.PCP.Encoded.encConstraintTable)) := by
  unfold degRedGraph
  exact Cslib.PCP.Encoded.Graph.isPolyTime_degreeReduce (fun _ _ => true) expLabels
    Cslib.RotationMap.arithmeticExpanderRotate
    (Cslib.RotationMap.polytime_arithmeticExpanderRotate (encFinite ExpLabel))

private lemma length_edges_degRedGraph (g₀ : Cslib.PCP.Encoded.Graph Constraint) :
    (degRedGraph g₀).edges.length = 2 * g₀.edges.length * (1 + dRot) := by
  rw [degRedGraph, Cslib.PCP.Encoded.Graph.length_edges_degreeReduce, length_expLabels]

private lemma vertices_degRedGraph (g₀ : Cslib.PCP.Encoded.Graph Constraint) :
    (degRedGraph g₀).vertices = 2 * g₀.edges.length := rfl

private lemma satisfiable_degRedGraph_iff (g₀ : Cslib.PCP.Encoded.Graph Constraint) :
    ((degRedGraph g₀).toGraph (Cslib.PCP.Encoded.Graph.degreeReduceEval id)).Satisfiable ↔
      (g₀.toGraph id).Satisfiable := by
  have : Nonempty Alphabet := ⟨(false, fun _ => false)⟩
  have : Nonempty ExpLabel := Fintype.card_pos_iff.mp (card_expLabel_eq_dRot ▸ dRot_pos)
  rw [degRedGraph, Cslib.PCP.Encoded.Graph.satisfiable_degreeReduce_iff g₀ id (fun _ _ => true)
    Cslib.RotationMap.arithmeticExpander Cslib.RotationMap.arithmeticExpanderRotate
    Cslib.RotationMap.arithmeticExpanderRotate_eq expLabels nodup_expLabels mem_expLabels]
  exact (g₀.toGraph id).satisfiable_degreeReduce_iff _ μExp_lt_one fun v => by
    simpa only [μExp, Cslib.PCP.Encoded.Graph.cloudFamily,
      Cslib.RotationMap.spectralExpansion_reindex] using
      Cslib.RotationMap.spectralExpansion_arithmeticExpander_le
        (g₀.cloud (fun _ _ => true) v).length

private lemma le_unsatVal_degRedGraph (g₀ : Cslib.PCP.Encoded.Graph Constraint) :
    cDeg * (g₀.toGraph id).unsatVal ≤
      ((degRedGraph g₀).toGraph (Cslib.PCP.Encoded.Graph.degreeReduceEval id)).unsatVal := by
  have : Nonempty Alphabet := ⟨(false, fun _ => false)⟩
  unfold degRedGraph cDeg μExp
  rw [← card_expLabel_eq_dRot]
  exact Cslib.PCP.Encoded.Graph.le_unsatVal_degreeReduce g₀ id (fun _ _ => true)
    Cslib.RotationMap.arithmeticExpander Cslib.RotationMap.arithmeticExpanderRotate
    Cslib.RotationMap.arithmeticExpanderRotate_eq expLabels nodup_expLabels mem_expLabels _
    Cslib.RotationMap.spectralExpansion_arithmeticExpander_le

/-! #### Step 3: Conflict Graph Edge Extraction -/

private noncomputable def clusterRawEdges (V₁ : ℕ) : List (ℕ × ℕ) :=
  (List.range V₁).flatMap fun u =>
    alphabetPairs.map fun p => (128 * u + p.1.val, 128 * u + p.2.val)

private noncomputable def edgeConflictPairs
    (e : Cslib.PCP.Encoded.Edge (Option (Bool × Constraint))) : List (ℕ × ℕ) :=
  (alphabetPairs.filter fun p =>
      !Cslib.PCP.Encoded.Graph.degreeReduceEval id e.constraint
        (equivAlphabet p.1) (equivAlphabet p.2)).map
    fun p => (128 * e.src + p.1.val, 128 * e.dst + p.2.val)

private noncomputable def rawConflictEdges
    (g₁ : Cslib.PCP.Encoded.Graph (Option (Bool × Constraint))) : List (ℕ × ℕ) :=
  clusterRawEdges g₁.vertices ++ g₁.edges.flatMap edgeConflictPairs

private def normFilterEdges (N₀ : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (L.filter fun e => (!(e.1 == e.2)) && decide (e.1 < N₀) && decide (e.2 < N₀)).map
    fun e => (min e.1 e.2, max e.1 e.2)

private def dedupPairList (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  selectDistinct L (List.replicate L.length true)

private noncomputable def conflictEdgeList
    (g₁ : Cslib.PCP.Encoded.Graph (Option (Bool × Constraint))) : List (ℕ × ℕ) :=
  dedupPairList (normFilterEdges (128 * g₁.vertices) (rawConflictEdges g₁))

private lemma length_clusterRawEdges (V₁ : ℕ) :
    (clusterRawEdges V₁).length = 16384 * V₁ := by
  simp [clusterRawEdges, List.length_flatMap, length_alphabetPairs, List.map_const', Nat.mul_comm]

private lemma length_edgeConflictPairs_le
    (e : Cslib.PCP.Encoded.Edge (Option (Bool × Constraint))) :
    (edgeConflictPairs e).length ≤ 16384 := by
  rw [edgeConflictPairs, List.length_map, ← length_alphabetPairs]
  exact List.length_filter_le _ _

private lemma length_conflictEdgeList_le (g₀ : Cslib.PCP.Encoded.Graph Constraint) :
    (conflictEdgeList (degRedGraph g₀)).length ≤ B₀ * g₀.edges.length := by
  set g₁ := degRedGraph g₀
  have h1 : (conflictEdgeList g₁).length ≤ (rawConflictEdges g₁).length := by
    rw [conflictEdgeList, dedupPairList, length_selectDistinct_replicate]
    exact (List.toFinset_card_le _).trans
      ((List.length_map _).trans_le (List.length_filter_le _ _))
  have h2 : (g₁.edges.flatMap edgeConflictPairs).length ≤ g₁.edges.length * 16384 := by
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ 16384 fun n hn => ?_).trans (by simp)
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hn
    exact length_edgeConflictPairs_le e
  have h3 : (rawConflictEdges g₁).length ≤ B₀ * g₀.edges.length := by
    rw [rawConflictEdges, List.length_append, length_clusterRawEdges,
      vertices_degRedGraph]
    have hlen := length_edges_degRedGraph g₀
    unfold B₀
    calc 16384 * (2 * g₀.edges.length) + (g₁.edges.flatMap edgeConflictPairs).length
        ≤ 16384 * (2 * g₀.edges.length) + g₁.edges.length * 16384 := Nat.add_le_add_left h2 _
      _ = 16384 * (2 * g₀.edges.length) + (2 * g₀.edges.length * (1 + dRot)) * 16384 := by
          rw [hlen]
      _ = 32768 * (2 + dRot) * g₀.edges.length := by ring
  exact h1.trans h3

private lemma nodup_conflictEdgeList
    (g₁ : Cslib.PCP.Encoded.Graph (Option (Bool × Constraint))) :
    (conflictEdgeList g₁).Nodup :=
  nodup_selectDistinct _ _

private lemma mem_conflictEdgeList_bounds
    {g₁ : Cslib.PCP.Encoded.Graph (Option (Bool × Constraint))} {p : ℕ × ℕ}
    (hp : p ∈ conflictEdgeList g₁) :
    p.1 < p.2 ∧ p.2 < 128 * g₁.vertices := by
  rw [conflictEdgeList, dedupPairList, mem_selectDistinct_replicate, normFilterEdges,
    List.mem_map] at hp
  obtain ⟨e, he, rfl⟩ := hp
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    decide_eq_true_eq] at he
  omega

private lemma mem_conflictEdgeList_iff
    {g₁ : Cslib.PCP.Encoded.Graph (Option (Bool × Constraint))} {x y : ℕ}
    (hxy : x < y) (hy : y < 128 * g₁.vertices) :
    (x, y) ∈ conflictEdgeList g₁ ↔
      (x, y) ∈ rawConflictEdges g₁ ∨ (y, x) ∈ rawConflictEdges g₁ := by
  rw [conflictEdgeList, dedupPairList, mem_selectDistinct_replicate, normFilterEdges,
    List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, he, heq⟩
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      decide_eq_true_eq, Prod.mk.injEq] at he heq
    rcases le_total a b with hle | hle
    · have hx : a = x := by omega
      have hy' : b = y := by omega
      exact Or.inl (hx ▸ hy' ▸ he.1)
    · have hx : b = x := by omega
      have hy' : a = y := by omega
      exact Or.inr (hx ▸ hy' ▸ he.1)
  · intro h
    rcases h with h | h
    · refine ⟨(x, y), ?_, by simp [le_of_lt hxy]⟩
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
        decide_eq_true_eq]
      exact ⟨h, ⟨ne_of_lt hxy, lt_trans hxy hy⟩, hy⟩
    · refine ⟨(y, x), ?_, by simp [le_of_lt hxy]⟩
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
        decide_eq_true_eq]
      exact ⟨h, ⟨ne_of_gt hxy, hy⟩, lt_trans hxy hy⟩

private lemma cluster_adj_in_conflictEdgeList
    {g₁ : Cslib.PCP.Encoded.Graph (Option (Bool × Constraint))}
    {u : ℕ} (hu : u < g₁.vertices) {i j : Fin 128} (hij : i ≠ j) :
    (min (128 * u + i.val) (128 * u + j.val), max (128 * u + i.val) (128 * u + j.val)) ∈
      conflictEdgeList g₁ := by
  have hne : 128 * u + i.val ≠ 128 * u + j.val := by
    intro h
    apply hij
    ext
    omega
  have hlt : min (128 * u + i.val) (128 * u + j.val) <
      max (128 * u + i.val) (128 * u + j.val) := by omega
  have hmax : max (128 * u + i.val) (128 * u + j.val) < 128 * g₁.vertices := by omega
  rw [mem_conflictEdgeList_iff hlt hmax]
  have hraw : (128 * u + i.val, 128 * u + j.val) ∈ rawConflictEdges g₁ := by
    rw [rawConflictEdges, List.mem_append]
    refine Or.inl ?_
    rw [clusterRawEdges, List.mem_flatMap]
    exact ⟨u, List.mem_range.2 hu, List.mem_map.2 ⟨(i, j), mem_alphabetPairs (i, j), rfl⟩⟩
  rcases le_total (128 * u + i.val) (128 * u + j.val) with hle | hle
  · simp only [min_eq_left hle, max_eq_right hle]
    exact Or.inl hraw
  · simp only [min_eq_right hle, max_eq_left hle]
    exact Or.inr hraw

private lemma edge_conflict_in_conflictEdgeList
    {g₁ : Cslib.PCP.Encoded.Graph (Option (Bool × Constraint))}
    {e : Cslib.PCP.Encoded.Edge (Option (Bool × Constraint))} (he : e ∈ g₁.edges)
    (hsrc : e.src < g₁.vertices) (hdst : e.dst < g₁.vertices) (hne : e.src ≠ e.dst)
    {i j : Fin 128}
    (hviol : Cslib.PCP.Encoded.Graph.degreeReduceEval id e.constraint
      (equivAlphabet i) (equivAlphabet j) = false) :
    (min (128 * e.src + i.val) (128 * e.dst + j.val),
      max (128 * e.src + i.val) (128 * e.dst + j.val)) ∈ conflictEdgeList g₁ := by
  have hlt : min (128 * e.src + i.val) (128 * e.dst + j.val) <
      max (128 * e.src + i.val) (128 * e.dst + j.val) := by omega
  have hmax : max (128 * e.src + i.val) (128 * e.dst + j.val) < 128 * g₁.vertices := by omega
  rw [mem_conflictEdgeList_iff hlt hmax]
  have hraw : (128 * e.src + i.val, 128 * e.dst + j.val) ∈ rawConflictEdges g₁ := by
    rw [rawConflictEdges, List.mem_append]
    refine Or.inr (List.mem_flatMap.2 ⟨e, he, ?_⟩)
    rw [edgeConflictPairs, List.mem_map]
    refine ⟨(i, j), List.mem_filter.2 ⟨mem_alphabetPairs (i, j), ?_⟩, rfl⟩
    simp [hviol]
  rcases le_total (128 * e.src + i.val) (128 * e.dst + j.val) with hle | hle
  · simp only [min_eq_left hle, max_eq_right hle]
    exact Or.inl hraw
  · simp only [min_eq_right hle, max_eq_left hle]
    exact Or.inr hraw

private lemma isPolyTime_conflictEdgeList :
    ComputableInPolyTime conflictEdgeList
      (Cslib.PCP.Encoded.Graph.encoding
        (Cslib.PCP.Encoded.Graph.encDegreeReduceConstraint
          Cslib.PCP.Encoded.encConstraintTable))
      (encList (encPair encNat encNat)) := by
  let encIn := Cslib.PCP.Encoded.Graph.encoding
    (Cslib.PCP.Encoded.Graph.encDegreeReduceConstraint
      (Cslib.PCP.Encoded.encConstraintTable (α := Alphabet)))
  let encEdge := Cslib.PCP.Encoded.Edge.encoding
    (Cslib.PCP.Encoded.Graph.encDegreeReduceConstraint
      (Cslib.PCP.Encoded.encConstraintTable (α := Alphabet)))
  have hcluster : ComputableInPolyTime
      (fun g₁ : Cslib.PCP.Encoded.Graph (Option (Bool × Constraint)) =>
        clusterRawEdges g₁.vertices)
      encIn (encList (encPair encUnary encUnary)) := by
    unfold clusterRawEdges
    refine flatMapWithInput (range.comp (Cslib.PCP.Encoded.Graph.isPolyTime_vertices id')) ?_
    refine mapConst alphabetPairs fun p _ => ?_
    have hu := snd encIn encUnary
    exact (unary_add' (unary_mul' (const 128) hu) (const p.1.val)).prod
      (unary_add' (unary_mul' (const 128) hu) (const p.2.val))
  have htest_pair (a b : Alphabet) : ComputableInPolyTime
      (fun c : Option (Bool × Constraint) =>
        !Cslib.PCP.Encoded.Graph.degreeReduceEval id c a b)
      (Cslib.PCP.Encoded.Graph.encDegreeReduceConstraint
        (Cslib.PCP.Encoded.encConstraintTable (α := Alphabet)))
      encBool := by
    have hsome : ComputableInPolyTime
        (fun q : Bool × Constraint => if q.1 then q.2 b a else q.2 a b)
        (encPair encBool (encPi (encPi encBool))) encBool := by
      have hb : ComputableInPolyTime (fun q : Bool × Constraint => q.1)
          (encPair encBool (encPi (encPi encBool))) encBool := fst _ _
      have hba : ComputableInPolyTime (fun q : Bool × Constraint => q.2 b a)
          (encPair encBool (encPi (encPi encBool))) encBool :=
        (pi_apply encBool a).comp ((pi_apply (encPi encBool) b).comp (snd _ _))
      have hab : ComputableInPolyTime (fun q : Bool × Constraint => q.2 a b)
          (encPair encBool (encPi (encPi encBool))) encBool :=
        (pi_apply encBool b).comp ((pi_apply (encPi encBool) a).comp (snd _ _))
      exact hb.ite hba hab
    have helim : ComputableInPolyTime
        (fun c : Option (Bool × Constraint) =>
          Cslib.PCP.Encoded.Graph.degreeReduceEval id c a b)
        (Cslib.PCP.Encoded.Graph.encDegreeReduceConstraint
          (Cslib.PCP.Encoded.encConstraintTable (α := Alphabet)))
        encBool := by
      unfold Cslib.PCP.Encoded.Graph.degreeReduceEval
      simpa only [id_eq] using optionElimWithInput id' (const (decide (a = b)))
        (hsome.comp (snd _ _))
    exact bool_not.comp helim
  have hedge_pairs : ComputableInPolyTime edgeConflictPairs
      encEdge (encList (encPair encUnary encUnary)) := by
    unfold edgeConflictPairs
    refine mapFilterConst alphabetPairs
      (fun p _ => (htest_pair (equivAlphabet p.1) (equivAlphabet p.2)).comp
        (Cslib.PCP.Encoded.Edge.isPolyTime_constraint id'))
      (fun p _ => ?_)
    have hsrc := Cslib.PCP.Encoded.Edge.isPolyTime_src (input := encEdge) id'
    have hdst := Cslib.PCP.Encoded.Edge.isPolyTime_dst (input := encEdge) id'
    exact (unary_add' (unary_mul' (const 128) hsrc) (const p.1.val)).prod
      (unary_add' (unary_mul' (const 128) hdst) (const p.2.val))
  have hraw : ComputableInPolyTime rawConflictEdges encIn (encList (encPair encUnary encUnary))
    := by
    unfold rawConflictEdges
    exact (listAppend (encPair encUnary encUnary)).comp
      (hcluster.prod (flatMapWithInput (Cslib.PCP.Encoded.Graph.isPolyTime_edges id')
        (hedge_pairs.comp (snd _ _))))
  have hnorm : ComputableInPolyTime
      (fun g₁ => normFilterEdges (128 * g₁.vertices) (rawConflictEdges g₁))
      encIn (encList (encPair encNat encNat)) := by
    unfold normFilterEdges
    have hN₀ : ComputableInPolyTime
        (fun g₁ : Cslib.PCP.Encoded.Graph (Option (Bool × Constraint)) => 128 * g₁.vertices)
        encIn encUnary :=
      unary_mul' (const 128) (Cslib.PCP.Encoded.Graph.isPolyTime_vertices (input := encIn) id')
    have hfilt : ComputableInPolyTime
        (fun g₁ : Cslib.PCP.Encoded.Graph (Option (Bool × Constraint)) =>
          (rawConflictEdges g₁).filter fun e =>
            (!(e.1 == e.2)) && decide (e.1 < 128 * g₁.vertices) &&
              decide (e.2 < 128 * g₁.vertices))
        encIn (encList (encPair encUnary encUnary)) := by
      refine filterWithInput hraw ?_
      have hN := hN₀.comp (fst encIn (encPair encUnary encUnary))
      have he1 := (snd encIn (encPair encUnary encUnary)).fst'
      have he2 := (snd encIn (encPair encUnary encUnary)).snd'
      have h1 : ComputableInPolyTime
          (fun q : Cslib.PCP.Encoded.Graph (Option (Bool × Constraint)) × (ℕ × ℕ) =>
            !(q.2.1 == q.2.2))
          (encPair encIn (encPair encUnary encUnary)) encBool :=
        bool_not.comp (unary_beq he1 he2)
      have h2 : ComputableInPolyTime
          (fun q : Cslib.PCP.Encoded.Graph (Option (Bool × Constraint)) × (ℕ × ℕ) =>
            decide (q.2.1 < 128 * q.1.vertices))
          (encPair encIn (encPair encUnary encUnary)) encBool :=
        unary_lt.comp (he1.prod hN)
      have h3 : ComputableInPolyTime
          (fun q : Cslib.PCP.Encoded.Graph (Option (Bool × Constraint)) × (ℕ × ℕ) =>
            decide (q.2.2 < 128 * q.1.vertices))
          (encPair encIn (encPair encUnary encUnary)) encBool :=
        unary_lt.comp (he2.prod hN)
      exact bool_and' (bool_and' h1 h2) h3
    refine mapWithInput hfilt ?_
    have he := snd encIn (encPair encUnary encUnary)
    exact (unary_to_binary.comp (unary_min.comp he)).prod
      (unary_to_binary.comp (unary_max.comp he))
  have hrep : ComputableInPolyTime (fun n => List.replicate n true) encUnary encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hres := (computableInPolyTime_selectDistinct (encPair encNat encNat)).comp
    (hnorm.prod (hrep.comp ((length_list (encPair encNat encNat)).comp hnorm)))
  exact hres.of_enc_eq fun _ => rfl

/-! #### Step 4: Poljak `2`-Subdivision and `K₂` / `P₃` Padding -/

private noncomputable def buildTFGraph (M : ℕ) (U₀ : List (ℕ × ℕ)) : Cslib.Complexity.Graph :=
  poljakPaddedGraph (256 * M) (B₀ * M) U₀

private noncomputable def fullReduction (M₀ : ℕ)
    (g : Cslib.PCP.Encoded.Graph Constraint) : Cslib.Complexity.Graph :=
  let g₀ := padRepeat (max 1 M₀) g
  let g₁ := degRedGraph g₀
  buildTFGraph g₀.edges.length (conflictEdgeList g₁)

private lemma isPolyTime_fullReduction (M₀ : ℕ) :
    ComputableInPolyTime (fullReduction M₀)
      (Cslib.PCP.Encoded.Graph.encoding Cslib.PCP.Encoded.encConstraintTable) encGraph := by
  let encIn := Cslib.PCP.Encoded.Graph.encoding
    (Cslib.PCP.Encoded.encConstraintTable (α := Alphabet))
  have hg₀ : ComputableInPolyTime (padRepeat (max 1 M₀)) encIn encIn :=
    isPolyTime_padRepeat (max 1 M₀)
  have hg₁ := isPolyTime_degRedGraph.comp hg₀
  have hM : ComputableInPolyTime (fun g => (padRepeat (max 1 M₀) g).edges.length) encIn encUnary :=
    (length_list (Cslib.PCP.Encoded.Edge.encoding Cslib.PCP.Encoded.encConstraintTable)).comp
      (Cslib.PCP.Encoded.Graph.isPolyTime_edges hg₀)
  have hU₀ : ComputableInPolyTime
      (fun g => conflictEdgeList (degRedGraph (padRepeat (max 1 M₀) g)))
      encIn (encList (encPair encNat encNat)) :=
    isPolyTime_conflictEdgeList.comp hg₁
  have hN₀ : ComputableInPolyTime
      (fun g => 256 * (padRepeat (max 1 M₀) g).edges.length) encIn encUnary :=
    unary_mul' (const 256) hM
  have hEmax : ComputableInPolyTime
      (fun g => B₀ * (padRepeat (max 1 M₀) g).edges.length) encIn encUnary :=
    unary_mul' (const B₀) hM
  exact (isPolyTime_poljakPaddedGraph hN₀ hEmax hU₀).of_enc_eq fun _ => rfl

private lemma fullReduction_cliqueFree_noIsolated_edges (M₀ : ℕ)
    (g : Cslib.PCP.Encoded.Graph Constraint) :
    (fullReduction M₀ g).induced.CliqueFree 3 ∧
      (∀ v : {v // v ∈ (fullReduction M₀ g).vertices},
        ∃ w : {v // v ∈ (fullReduction M₀ g).vertices},
          (fullReduction M₀ g).induced.Adj v w) ∧
      max 1 M₀ ≤ (fullReduction M₀ g).induced.edgeFinset.card := by
  set g₀ := padRepeat (max 1 M₀) g
  set M := g₀.edges.length
  set g₁ := degRedGraph g₀
  set U₀ := conflictEdgeList g₁
  have hM : max 1 M₀ ≤ M := le_edges_padRepeat g
  have hV₁ : 128 * g₁.vertices = 256 * M := by
    rw [vertices_degRedGraph]
    ring
  have hU : ∀ e ∈ U₀, e.1 < e.2 ∧ e.2 < 256 * M := by
    intro e he
    have hb := mem_conflictEdgeList_bounds he
    rwa [hV₁] at hb
  have hlen : U₀.length ≤ B₀ * M := length_conflictEdgeList_le g₀
  have hcov0 : ∀ x < 256 * M, ∃ e ∈ U₀, e.1 = x ∨ e.2 = x := by
    intro x hx
    set u := x / 128
    have hu : u < g₁.vertices := by
      rw [vertices_degRedGraph]
      omega
    set i : Fin 128 := ⟨x % 128, Nat.mod_lt _ (by norm_num)⟩
    set j : Fin 128 := ⟨(x % 128 + 1) % 128, Nat.mod_lt _ (by norm_num)⟩
    have hij : i ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [i, j] at hv
      omega
    have hmem := cluster_adj_in_conflictEdgeList hu hij
    refine ⟨_, hmem, ?_⟩
    have hx_eq : 128 * u + i.val = x := by
      dsimp [u, i]
      omega
    rw [hx_eq]
    rcases le_total x (128 * u + j.val) with hle | hle
    · exact Or.inl (min_eq_left hle)
    · exact Or.inr (max_eq_left hle)
  refine ⟨cliqueFree_poljakPaddedGraph hU, no_isolated_poljakPaddedGraph hU hcov0, ?_⟩
  change max 1 M₀ ≤ (poljakPaddedGraph (256 * M) (B₀ * M) U₀).induced.edgeFinset.card
  rw [card_edgeFinset_poljakPaddedGraph hU hlen]
  calc max 1 M₀ ≤ M := hM
    _ = 1 * M := (Nat.one_mul M).symm
    _ ≤ (4 * B₀) * M := Nat.mul_le_mul_right M (by have := B₀_ge; omega)
    _ = 4 * (B₀ * M) := Nat.mul_assoc 4 B₀ M

/-! #### Completeness (YES Case) -/

private lemma yes_fullReduction (M₀ : ℕ) {g : Cslib.PCP.Encoded.Graph Constraint}
    (hg : (g.toGraph id).Satisfiable) :
    fullReduction M₀ g ∈ (GapTriangleFreeEdgeVertexCover rConst αConst M₀).yes := by
  classical
  refine ⟨?_, fullReduction_cliqueFree_noIsolated_edges M₀ g⟩
  set g₀ := padRepeat (max 1 M₀) g
  set M := g₀.edges.length
  set g₁ := degRedGraph g₀
  set U₀ := conflictEdgeList g₁
  have hsat₀ : (g₀.toGraph id).Satisfiable :=
    (satisfiable_padRepeat_iff (le_max_left 1 M₀) g).2 hg
  obtain ⟨A, hA⟩ := (satisfiable_degRedGraph_iff g₀).2 hsat₀
  let S : Finset ℕ := (Finset.range (2 * M)).image fun u =>
    128 * u + (equivAlphabet.symm (A u)).val
  have hS_sub : S ⊆ Finset.range (256 * M) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hu ⊢
    have := (equivAlphabet.symm (A u)).isLt
    omega
  have hS_card : S.card = 2 * M := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro u v h
      dsimp only at h
      have h1 := (equivAlphabet.symm (A u)).isLt
      have h2 := (equivAlphabet.symm (A v)).isLt
      omega
  let C₀ : Finset ℕ := Finset.range (256 * M) \ S
  have hC₀_sub : ∀ x ∈ C₀, x < 256 * M := fun x hx =>
    Finset.mem_range.1 (Finset.mem_sdiff.1 hx).1
  have hC₀_card : C₀.card = 254 * M := by
    rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_range, hS_card]
    omega
  have hV₁ : 128 * g₁.vertices = 256 * M := by
    rw [vertices_degRedGraph]
    ring
  have hU : ∀ e ∈ U₀, e.1 < e.2 ∧ e.2 < 256 * M := by
    intro e he
    have hb := mem_conflictEdgeList_bounds he
    rwa [hV₁] at hb
  have hC₀_cov : ∀ e ∈ U₀, e.1 ∈ C₀ ∨ e.2 ∈ C₀ := by
    intro e he
    have hb := hU e he
    by_contra hnot
    rw [not_or] at hnot
    have he1S : e.1 ∈ S := by
      by_contra h1
      exact hnot.1 (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (lt_trans hb.1 hb.2), h1⟩)
    have he2S : e.2 ∈ S := by
      by_contra h2
      exact hnot.2 (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hb.2, h2⟩)
    obtain ⟨u1, hu1, h1_eq⟩ := Finset.mem_image.1 he1S
    obtain ⟨u2, hu2, h2_eq⟩ := Finset.mem_image.1 he2S
    have hraw := (mem_conflictEdgeList_iff hb.1 (hV₁.symm ▸ hb.2)).1 he
    have hnot_raw (u1 u2 x y : ℕ) (hx : x = 128 * u1 + (equivAlphabet.symm (A u1)).val)
        (hy : y = 128 * u2 + (equivAlphabet.symm (A u2)).val) (hxy_ne : x ≠ y)
        (hr : (x, y) ∈ rawConflictEdges g₁) : False := by
      rw [rawConflictEdges, List.mem_append] at hr
      rcases hr with hcl | hcf
      · rw [clusterRawEdges, List.mem_flatMap] at hcl
        obtain ⟨u, _, hp⟩ := hcl
        obtain ⟨p, _, hp_eq⟩ := List.mem_map.1 hp
        obtain ⟨hx', hy'⟩ := Prod.mk.inj hp_eq
        have hp1 := p.1.isLt
        have hp2 := p.2.isLt
        have hi1 := (equivAlphabet.symm (A u1)).isLt
        have hi2 := (equivAlphabet.symm (A u2)).isLt
        have hu1_eq : u1 = u := by omega
        have hu2_eq : u2 = u := by omega
        subst hu1_eq hu2_eq
        exact hxy_ne (hx.trans hy.symm)
      · rw [List.mem_flatMap] at hcf
        obtain ⟨ed, hed, hp⟩ := hcf
        rw [edgeConflictPairs, List.mem_map] at hp
        obtain ⟨p, hp_filt, hp_eq⟩ := hp
        obtain ⟨_, hviol⟩ := List.mem_filter.1 hp_filt
        obtain ⟨hx', hy'⟩ := Prod.mk.inj hp_eq
        have hp1 := p.1.isLt
        have hp2 := p.2.isLt
        have hi1 := (equivAlphabet.symm (A u1)).isLt
        have hi2 := (equivAlphabet.symm (A u2)).isLt
        have hsrc_eq : ed.src = u1 := by omega
        have hdst_eq : ed.dst = u2 := by omega
        have hp1_eq : p.1 = equivAlphabet.symm (A u1) := by ext; omega
        have hp2_eq : p.2 = equivAlphabet.symm (A u2) := by ext; omega
        obtain ⟨idx, rfl⟩ := List.get_of_mem hed
        have hsat_idx := hA idx
        simp only [ConstraintGraph.Satisfies, Cslib.PCP.Encoded.Graph.toGraph] at hsat_idx
        rw [hp1_eq, hp2_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          ← hsrc_eq, ← hdst_eq, hsat_idx] at hviol
        simp at hviol
    rcases e with ⟨x, y⟩
    rcases hraw with hr | hr
    · exact hnot_raw u1 u2 x y h1_eq.symm h2_eq.symm (ne_of_lt hb.1) hr
    · exact hnot_raw u2 u1 y x h2_eq.symm h1_eq.symm (ne_of_gt hb.1) hr
  have hlen : U₀.length ≤ B₀ * M := length_conflictEdgeList_le g₀
  have hvc := vertexCoverNum_poljakPaddedGraph_le hU hlen hC₀_sub hC₀_cov
  rw [hC₀_card] at hvc
  have hm := card_edgeFinset_poljakPaddedGraph hU hlen
  change ((poljakPaddedGraph (256 * M) (B₀ * M) U₀).vertexCoverNum : ℝ) ≤
    rConst * ((poljakPaddedGraph (256 * M) (B₀ * M) U₀).induced.edgeFinset.card : ℝ)
  rw [hm]
  have hvc_r : ((poljakPaddedGraph (256 * M) (B₀ * M) U₀).vertexCoverNum : ℝ) ≤
      ((254 * M + 2 * (B₀ * M) : ℕ) : ℝ) := by
    exact_mod_cast hvc
  have hBne : (B₀ : ℝ) ≠ 0 := by
    have hB : (65536 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast B₀_ge
    linarith
  unfold rConst
  push_cast at hvc_r ⊢
  have heq : (254 + 2 * (B₀ : ℝ)) / (4 * (B₀ : ℝ)) * (4 * ((B₀ : ℝ) * (M : ℝ))) =
      254 * (M : ℝ) + 2 * ((B₀ : ℝ) * (M : ℝ)) := by
    field_simp
  linarith only [hvc_r, heq]

/-! #### Soundness (NO Case) -/

private lemma indepSet_conflict_card_le {g₀ : Cslib.PCP.Encoded.Graph Constraint}
    (hM1 : 1 ≤ g₀.edges.length)
    (hval : ε₁ ≤ ((degRedGraph g₀).toGraph
      (Cslib.PCP.Encoded.Graph.degreeReduceEval id)).unsatVal)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.range (256 * g₀.edges.length))
    (hS_indep : ∀ e ∈ conflictEdgeList (degRedGraph g₀), ¬ (e.1 ∈ S ∧ e.2 ∈ S)) :
    (S.card : ℝ) ≤ (2 - ε₁) * (g₀.edges.length : ℝ) := by
  classical
  set M := g₀.edges.length
  let g₁ := g₀.degreeReduce (fun _ _ => true) Cslib.RotationMap.arithmeticExpanderRotate expLabels
  let U₀ := conflictEdgeList g₁
  have hcl_le_one (u : ℕ) (hu : u < 2 * M) :
      (S.filter fun x => x / 128 = u).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    have hxS := (Finset.mem_filter.1 hx).1
    have hyS := (Finset.mem_filter.1 hy).1
    have hxu := (Finset.mem_filter.1 hx).2
    have hyu := (Finset.mem_filter.1 hy).2
    let ix : Fin 128 := ⟨x % 128, Nat.mod_lt _ (by norm_num)⟩
    let iy : Fin 128 := ⟨y % 128, Nat.mod_lt _ (by norm_num)⟩
    have hx_eq : 128 * u + ix.val = x := by dsimp [ix]; omega
    have hy_eq : 128 * u + iy.val = y := by dsimp [iy]; omega
    have hixy : ix ≠ iy := fun h => hxy (by rw [← hx_eq, ← hy_eq, h])
    have hu' : u < g₁.vertices := hu
    have hmem := cluster_adj_in_conflictEdgeList hu' hixy
    rw [hx_eq, hy_eq] at hmem
    refine hS_indep _ hmem ?_
    rcases le_total x y with hle | hle
    · simp [min_eq_left hle, max_eq_right hle, hxS, hyS]
    · simp [min_eq_right hle, max_eq_left hle, hxS, hyS]
  let halfNum : Fin M × Bool → ℕ := fun p =>
    Cslib.PCP.Encoded.Graph.halfEdgeNumber (p.1.val, p.2)
  have hhalf_inj : Function.Injective halfNum :=
    Cslib.PCP.Encoded.Graph.halfEdgeNumber_fin_injective M
  have hhalf_lt (p : Fin M × Bool) : halfNum p < 2 * M :=
    Cslib.PCP.Encoded.Graph.halfEdgeNumber_lt p.1.isLt
  let U : Finset (Fin M × Bool) :=
    Finset.univ.filter fun p => ∃ x ∈ S, x / 128 = halfNum p
  have hS_eq_U : S.card = U.card := by
    have hpart : S.card = ∑ u ∈ Finset.range (2 * M), (S.filter fun x => x / 128 = u).card :=
      Finset.card_eq_sum_card_fiberwise fun x hx => by
        have hx' := Finset.mem_range.1 (hS_sub hx)
        rw [Finset.mem_coe, Finset.mem_range]; omega
    have hU_bij : U.card = ((Finset.range (2 * M)).filter fun u => ∃ x ∈ S, x / 128 = u).card := by
      refine Finset.card_bij (fun p _ => halfNum p)
        (fun p hp => ?_) (fun p _ q _ h => hhalf_inj h) (fun u hu => ?_)
      · obtain ⟨_, hx⟩ := Finset.mem_filter.1 hp
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hhalf_lt p), hx⟩
      · obtain ⟨hu_lt, hx⟩ := Finset.mem_filter.1 hu
        rw [Finset.mem_range] at hu_lt
        let p : Fin M × Bool := (⟨u / 2, by omega⟩, decide (u % 2 = 1))
        have hp_eq : halfNum p = u := by
          dsimp [halfNum, p, Cslib.PCP.Encoded.Graph.halfEdgeNumber]
          split_ifs with hodd <;> simp only [decide_eq_true_eq] at hodd <;> omega
        exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp_eq.symm ▸ hx⟩, hp_eq⟩
    rw [hpart, hU_bij, Finset.card_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range] at hu
    by_cases hex : ∃ x ∈ S, x / 128 = u
    · simp only [hex, ite_true]
      obtain ⟨x, hxS, hxu⟩ := hex
      have hpos : 1 ≤ (S.filter fun y => y / 128 = u).card :=
        Finset.one_le_card.2 ⟨x, Finset.mem_filter.2 ⟨hxS, hxu⟩⟩
      have hle1 := hcl_le_one u hu
      omega
    · simp only [hex, ite_false]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hxS hxu; exact hex ⟨x, hxS, hxu⟩
  have hchoice (p : Fin M × Bool) :
      ∃ a : Alphabet, ∀ x ∈ S, x / 128 = halfNum p →
        equivAlphabet ⟨x % 128, Nat.mod_lt _ (by norm_num)⟩ = a := by
    by_cases hex : ∃ x ∈ S, x / 128 = halfNum p
    · obtain ⟨x, hxS, hxu⟩ := hex
      refine ⟨equivAlphabet ⟨x % 128, Nat.mod_lt _ (by norm_num)⟩, fun y hyS hyu => ?_⟩
      have hle1 := hcl_le_one (halfNum p) (hhalf_lt p)
      have hxy : y = x := Finset.card_le_one.1 hle1 y
        (Finset.mem_filter.2 ⟨hyS, hyu⟩) x (Finset.mem_filter.2 ⟨hxS, hxu⟩)
      subst hxy; rfl
    · exact ⟨(false, fun _ => false), fun x hxS hxu => (hex ⟨x, hxS, hxu⟩).elim⟩
  choose A hA using hchoice
  set R := (g₀.toGraph id).degreeReduce
    (g₀.cloudFamily id (fun _ _ => true) Cslib.RotationMap.arithmeticExpander)
  have : Nonempty Alphabet := ⟨(false, fun _ => false)⟩
  have hval_R : ε₁ ≤ R.toConstraintGraph.unsatVal := by
    change ε₁ ≤ ((degRedGraph g₀).toGraph (Cslib.PCP.Encoded.Graph.degreeReduceEval id)).unsatVal
      at hval
    rwa [degRedGraph, Cslib.PCP.Encoded.Graph.unsatVal_degreeReduce g₀ id (fun _ _ => true)
      Cslib.RotationMap.arithmeticExpander Cslib.RotationMap.arithmeticExpanderRotate
      Cslib.RotationMap.arithmeticExpanderRotate_eq expLabels nodup_expLabels mem_expLabels] at hval
  let henum := g₀.degreeReduceEnumeration (fun _ _ => true)
    Cslib.RotationMap.arithmeticExpanderRotate expLabels nodup_expLabels mem_expLabels
  have htoG := Cslib.PCP.Encoded.Graph.toGraph_degreeReduce g₀ id (fun _ _ => true)
    Cslib.RotationMap.arithmeticExpander Cslib.RotationMap.arithmeticExpanderRotate
    Cslib.RotationMap.arithmeticExpanderRotate_eq expLabels nodup_expLabels mem_expLabels
  have hunsat_sub : R.toConstraintGraph.unsatEdges A ⊆
      (Finset.univ.filter fun q : (Fin M × Bool) × (Unit ⊕ ExpLabel) => q.1 ∉ U) ∪
      (Finset.univ.filter fun q : (Fin M × Bool) × (Unit ⊕ ExpLabel) =>
        R.graph.neighbor q.1 q.2 ∉ U) := by
    intro q hq
    rw [ConstraintGraph.mem_unsatEdges] at hq
    by_contra hboth
    have hq1U : q.1 ∈ U := by
      by_contra h1
      exact hboth (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ q, h1⟩))
    have hq2U : R.graph.neighbor q.1 q.2 ∈ U := by
      by_contra h2
      exact hboth (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ q, h2⟩))
    set p1 := q.1
    set p2 := R.graph.neighbor q.1 q.2
    by_cases hp12 : p1 = p2
    · rcases q with ⟨⟨e_idx, b⟩, tag | d⟩
      · have hne_b : (e_idx, b) ≠ (e_idx, !b) := by cases b <;> simp
        exact hne_b hp12
      · apply hq
        change A (e_idx, b) = A (R.graph.neighbor (e_idx, b) (Sum.inr d))
        exact congrArg A hp12
    · obtain ⟨_, x1, hx1S, hx1u⟩ := Finset.mem_filter.1 hq1U
      obtain ⟨_, x2, hx2S, hx2u⟩ := Finset.mem_filter.1 hq2U
      let i1 : Fin 128 := ⟨x1 % 128, Nat.mod_lt _ (by norm_num)⟩
      let i2 : Fin 128 := ⟨x2 % 128, Nat.mod_lt _ (by norm_num)⟩
      have hA1 : A p1 = equivAlphabet i1 := (hA p1 x1 hx1S hx1u).symm
      have hA2 : A p2 = equivAlphabet i2 := (hA p2 x2 hx2S hx2u).symm
      let idx : Fin g₁.edges.length := henum.equiv.symm q
      let ed := g₁.edges.get idx
      have hed_mem : ed ∈ g₁.edges := List.get_mem _ _
      have hA_ext : ∃ τ : ℕ → Alphabet, ∀ p : Fin M × Bool, τ (halfNum p) = A p :=
        ⟨Function.extend halfNum A fun _ => (false, fun _ => false),
          fun p => congrFun (Function.extend_comp hhalf_inj A _) p⟩
      obtain ⟨τ, hτ⟩ := hA_ext
      have hsat_iff : (g₁.toGraph (Cslib.PCP.Encoded.Graph.degreeReduceEval id)).Satisfies τ idx ↔
          R.toConstraintGraph.Satisfies A q := by
        dsimp only [g₁, R, idx, henum]
        rw [htoG, ConstraintGraph.satisfies_comap, Equiv.apply_symm_apply,
          ConstraintGraph.satisfies_map]
        have hcomp : τ ∘ halfNum = A := funext hτ
        simpa only [halfNum] using
          Iff.of_eq (congrArg (fun f => R.toConstraintGraph.Satisfies f q) hcomp)
      have hnot_sat :
          ¬ (g₁.toGraph (Cslib.PCP.Encoded.Graph.degreeReduceEval id)).Satisfies τ idx :=
        fun hs => hq (hsat_iff.1 hs)
      simp only [ConstraintGraph.Satisfies, Cslib.PCP.Encoded.Graph.toGraph,
        Bool.not_eq_true] at hnot_sat
      have hsrc_eq : ed.src = halfNum p1 := by
        have := congrArg (fun G => G.src idx) htoG
        simpa [ed, idx, henum, p1, halfNum, Cslib.PCP.Encoded.Graph.toGraph, ConstraintGraph.comap,
          ConstraintGraph.map, RegularConstraintGraph.toConstraintGraph] using this
      have hdst_eq : ed.dst = halfNum p2 := by
        have := congrArg (fun G => G.dst idx) htoG
        simpa [ed, idx, henum, p2, R, halfNum, Cslib.PCP.Encoded.Graph.toGraph,
          ConstraintGraph.comap, ConstraintGraph.map,
          RegularConstraintGraph.toConstraintGraph] using this
      rw [hsrc_eq, hdst_eq, hτ p1, hτ p2, hA1, hA2] at hnot_sat
      have hsrc_lt : ed.src < g₁.vertices := by rw [hsrc_eq]; exact hhalf_lt p1
      have hdst_lt : ed.dst < g₁.vertices := by rw [hdst_eq]; exact hhalf_lt p2
      have hne_end : ed.src ≠ ed.dst := by
        rw [hsrc_eq, hdst_eq]; exact fun h => hp12 (hhalf_inj h)
      have hmem := edge_conflict_in_conflictEdgeList hed_mem hsrc_lt hdst_lt hne_end hnot_sat
      have hx1_eq : 128 * ed.src + i1.val = x1 := by rw [hsrc_eq]; dsimp [i1]; omega
      have hx2_eq : 128 * ed.dst + i2.val = x2 := by rw [hdst_eq]; dsimp [i2]; omega
      rw [hx1_eq, hx2_eq] at hmem
      refine hS_indep _ hmem ?_
      rcases le_total x1 x2 with hle | hle
      · simp [min_eq_left hle, max_eq_right hle, hx1S, hx2S]
      · simp [min_eq_right hle, max_eq_left hle, hx1S, hx2S]
  have hcard_left :
      (Finset.univ.filter fun q : (Fin M × Bool) × (Unit ⊕ ExpLabel) => q.1 ∉ U).card =
        (2 * M - U.card) * (1 + dRot) := by
    have heq : (Finset.univ.filter fun q : (Fin M × Bool) × (Unit ⊕ ExpLabel) => q.1 ∉ U) =
        Uᶜ ×ˢ (Finset.univ : Finset (Unit ⊕ ExpLabel)) := by
      ext ⟨p, tag⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_compl, and_true]
    rw [heq, Finset.card_product, Finset.card_compl, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Finset.card_univ, card_unit_sum_expLabel, Nat.mul_comm M 2]
  have hcard_right :
      (Finset.univ.filter fun q : (Fin M × Bool) × (Unit ⊕ ExpLabel) =>
        R.graph.neighbor q.1 q.2 ∉ U).card =
        (Finset.univ.filter fun q : (Fin M × Bool) × (Unit ⊕ ExpLabel) => q.1 ∉ U).card := by
    refine Finset.card_bij (fun q _ => R.graph.rot q)
      (fun q hq => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq)
      (fun q1 _ q2 _ h => R.graph.rot_involutive.injective h)
      (fun q hq => ⟨R.graph.rot q, ?_, R.graph.rot_involutive q⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    change (R.graph.rot (R.graph.rot q)).1 ∉ U
    rwa [R.graph.rot_involutive q]
  have hunsat_le : (R.toConstraintGraph.unsatEdges A).card ≤
      2 * (1 + dRot) * (2 * M - S.card) := by
    calc (R.toConstraintGraph.unsatEdges A).card
        ≤ ((Finset.univ.filter fun q : (Fin M × Bool) × (Unit ⊕ ExpLabel) => q.1 ∉ U) ∪
            (Finset.univ.filter fun q : (Fin M × Bool) × (Unit ⊕ ExpLabel) =>
              R.graph.neighbor q.1 q.2 ∉ U)).card := Finset.card_le_card hunsat_sub
      _ ≤ (Finset.univ.filter fun q : (Fin M × Bool) × (Unit ⊕ ExpLabel) => q.1 ∉ U).card +
            (Finset.univ.filter fun q : (Fin M × Bool) × (Unit ⊕ ExpLabel) =>
              R.graph.neighbor q.1 q.2 ∉ U).card := Finset.card_union_le _ _
      _ = 2 * (1 + dRot) * (2 * M - S.card) := by
          rw [hcard_right, hcard_left, hS_eq_U]; ring
  have hS_le_2M : S.card ≤ 2 * M := by
    rw [hS_eq_U]
    calc U.card ≤ Fintype.card (Fin M × Bool) := Finset.card_le_univ _
      _ = 2 * M := by simp [Fintype.card_prod, Nat.mul_comm]
  have hfrac := hval_R.trans (R.toConstraintGraph.unsatVal_le A)
  have hdarts := R.card_mul_card_mul_unsatFrac A
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, card_unit_sum_expLabel] at hdarts
  have hunsat_r : ((R.toConstraintGraph.unsatEdges A).card : ℝ) ≤
      ((2 * (1 + dRot) * (2 * M - S.card) : ℕ) : ℝ) := by exact_mod_cast hunsat_le
  rw [← hdarts] at hunsat_r
  push_cast [Nat.cast_sub hS_le_2M] at hunsat_r
  have hd_pos : (0 : ℝ) < 2 * (1 + (dRot : ℝ)) :=
    mul_pos two_pos (add_pos_of_pos_of_nonneg one_pos (Nat.cast_nonneg _))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hmul := mul_le_mul_of_nonneg_left hfrac (mul_nonneg hM_pos.le hd_pos.le)
  have hineq : 2 * (1 + (dRot : ℝ)) * (ε₁ * (M : ℝ)) ≤
      2 * (1 + (dRot : ℝ)) * (2 * (M : ℝ) - (S.card : ℝ)) := by
    rw [show 2 * (1 + (dRot : ℝ)) * (ε₁ * (M : ℝ)) =
      (M : ℝ) * (2 * (1 + (dRot : ℝ))) * ε₁ by ring]
    refine hmul.trans (le_trans (le_of_eq ?_) hunsat_r)
    have hcoeff : (M : ℝ) * (2 * (1 + (dRot : ℝ))) =
        (g₀.edges.length : ℝ) * 2 * (1 + (dRot : ℝ)) := by
      change (g₀.edges.length : ℝ) * (2 * (1 + (dRot : ℝ))) = _
      ring
    refine congr_arg₂ (· * ·) hcoeff ?_
    unfold ConstraintGraph.unsatFrac
    congr 1
  have hineq' : ε₁ * (M : ℝ) ≤ 2 * (M : ℝ) - (S.card : ℝ) :=
    le_of_mul_le_mul_left hineq hd_pos
  linarith only [hineq', show (2 - ε₁) * (M : ℝ) = 2 * (M : ℝ) - ε₁ * (M : ℝ) by ring]

private lemma no_fullReduction (M₀ : ℕ) {g : Cslib.PCP.Encoded.Graph Constraint}
    (hg : 1 / 2 ^ 61 ≤ (g.toGraph id).unsatVal) :
    fullReduction M₀ g ∈ (GapTriangleFreeEdgeVertexCover rConst αConst M₀).no := by
  classical
  rw [mem_no_gapTriangleFreeEdgeVertexCover rConst_bounds.1 αConst_bounds.1]
  refine ⟨?_, fullReduction_cliqueFree_noIsolated_edges M₀ g⟩
  set g₀ := padRepeat (max 1 M₀) g
  set M := g₀.edges.length
  set g₁ := degRedGraph g₀
  set U₀ := conflictEdgeList g₁
  have hM1 : 1 ≤ M := (le_max_left 1 M₀).trans (le_edges_padRepeat g)
  have hval₀ : 1 / 2 ^ 61 ≤ (g₀.toGraph id).unsatVal := by
    rwa [unsatVal_padRepeat (le_max_left 1 M₀) g]
  have hval₁ : ε₁ ≤ ((degRedGraph g₀).toGraph
      (Cslib.PCP.Encoded.Graph.degreeReduceEval id)).unsatVal := by
    calc ε₁ = cDeg * (1 / 2 ^ 61) := rfl
      _ ≤ cDeg * (g₀.toGraph id).unsatVal :=
          mul_le_mul_of_nonneg_left hval₀ cDeg_pos.le
      _ ≤ _ := le_unsatVal_degRedGraph g₀
  have hV₁ : 128 * g₁.vertices = 256 * M := by rw [vertices_degRedGraph]; ring
  have hU : ∀ e ∈ U₀, e.1 < e.2 ∧ e.2 < 256 * M := by
    intro e he
    have hb := mem_conflictEdgeList_bounds he
    rwa [hV₁] at hb
  have hlen : U₀.length ≤ B₀ * M := length_conflictEdgeList_le g₀
  obtain ⟨C₀', hC₀'_sub, hC₀'_cov, hC_total_nat⟩ :=
    exists_cover_le_vertexCoverNum_poljakPaddedGraph hU hlen
  let S : Finset ℕ := Finset.range (256 * M) \ C₀'
  have hS_sub : S ⊆ Finset.range (256 * M) := Finset.sdiff_subset
  have hS_indep : ∀ e ∈ U₀, ¬ (e.1 ∈ S ∧ e.2 ∈ S) := by
    intro e he ⟨h1, h2⟩
    rcases hC₀'_cov e he with hc1 | hc2
    · exact (Finset.mem_sdiff.1 h1).2 hc1
    · exact (Finset.mem_sdiff.1 h2).2 hc2
  have hS_bound := indepSet_conflict_card_le hM1 hval₁ hS_sub hS_indep
  have hS_card : C₀'.card + S.card = 256 * M := by
    have := Finset.card_sdiff_add_card_eq_card hC₀'_sub
    rw [Finset.card_range] at this
    linarith
  have hC₀'_r : (254 + ε₁) * (M : ℝ) ≤ (C₀'.card : ℝ) := by
    have hsum_r : (C₀'.card : ℝ) + (S.card : ℝ) = 256 * (M : ℝ) := by exact_mod_cast hS_card
    linarith
  have hC_total_r : (C₀'.card : ℝ) + 2 * ((B₀ : ℝ) * (M : ℝ)) ≤
      ((poljakPaddedGraph (256 * M) (B₀ * M) U₀).vertexCoverNum : ℝ) := by
    exact_mod_cast hC_total_nat
  have hm := card_edgeFinset_poljakPaddedGraph hU hlen
  change (1 + αConst) * rConst *
      ((poljakPaddedGraph (256 * M) (B₀ * M) U₀).induced.edgeFinset.card : ℝ) ≤
    ((poljakPaddedGraph (256 * M) (B₀ * M) U₀).vertexCoverNum : ℝ)
  rw [hm]
  unfold αConst rConst
  have hB_r : (65536 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast B₀_ge
  have hne1 : (254 + 2 * (B₀ : ℝ)) ≠ 0 := by linarith
  have hne2 : (4 * (B₀ : ℝ)) ≠ 0 := by linarith
  push_cast
  have hrew : (1 + ε₁ / (254 + 2 * (B₀ : ℝ))) * ((254 + 2 * (B₀ : ℝ)) / (4 * (B₀ : ℝ))) *
      (4 * ((B₀ : ℝ) * (M : ℝ))) = (254 + 2 * (B₀ : ℝ) + ε₁) * (M : ℝ) := by
    field_simp
  rw [hrew]
  linarith only [hC₀'_r, hC_total_r,
    show (254 + 2 * (B₀ : ℝ) + ε₁) * (M : ℝ) =
      (254 + ε₁) * (M : ℝ) + 2 * ((B₀ : ℝ) * (M : ℝ)) by ring]

private lemma card_edgeFinset_of_ordered_nodup {G : Cslib.Complexity.Graph} {N : ℕ}
    (hV : G.vertices = List.range N)
    (hE : ∀ p ∈ G.edges, p.1 < p.2 ∧ p.2 < N)
    (hnd : G.edges.Nodup) :
    G.induced.edgeFinset.card = G.edges.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  symm
  refine Finset.card_bij
    (fun p hp =>
      have hp' : p ∈ G.edges := List.mem_toFinset.1 hp
      have hb := hE p hp'
      s(⟨p.1, by rw [hV, List.mem_range]; omega⟩,
        ⟨p.2, by rw [hV, List.mem_range]; exact hb.2⟩))
    (fun p hp => ?_) (fun p hp q hq heq => ?_) (fun e he => ?_)
  · have hp' : p ∈ G.edges := List.mem_toFinset.1 hp
    have hb := hE p hp'
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Graph.induced_adj,
      Graph.toSimpleGraph_adj]
    exact ⟨ne_of_lt hb.1, Or.inl hp'⟩
  · have hp' := hE p (List.mem_toFinset.1 hp)
    have hq' := hE q (List.mem_toFinset.1 hq)
    rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
    · have h1' := congrArg Subtype.val h1
      have h2' := congrArg Subtype.val h2
      dsimp only at h1' h2'
      omega
  · refine Sym2.ind (fun u w he' => ?_) e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Graph.induced_adj,
      Graph.toSimpleGraph_adj] at he'
    rcases he'.2 with h | h
    · exact ⟨(u.1, w.1), List.mem_toFinset.2 h, rfl⟩
    · exact ⟨(w.1, u.1), List.mem_toFinset.2 h, Sym2.eq_swap⟩

/-! ### Main Theorems -/

/-- **NP-hardness of approximating minimum vertex cover on triangle-free graphs relative to edge
count**: there exist universal constants `0 < r < 1` and `0 < α < 1 / r - 1` such that for every
minimum edge count `M₀ : ℕ`, `GapTriangleFreeEdgeVertexCover r α M₀` is `PromiseProblem.NPHard`
under `Cslib.Complexity.encGraph`. -/
theorem exists_npHard_gapTriangleFreeEdgeVertexCover :
    ∃ (r α : ℝ), 0 < r ∧ r < 1 ∧ 0 < α ∧ α < 1 / r - 1 ∧
      ∀ M₀ : ℕ, PromiseProblem.NPHard encGraph (GapTriangleFreeEdgeVertexCover r α M₀) := by
  refine ⟨rConst, αConst, rConst_bounds.1, rConst_bounds.2, αConst_bounds.1, αConst_bounds.2,
    fun M₀ => ?_⟩
  have hred : PromiseProblem.PolyTimeReducible
      (Cslib.PCP.Encoded.Graph.encoding Cslib.PCP.Encoded.encConstraintTable) encGraph
      (GapTwoCSP Alphabet (1 - 1 / 2 ^ 61))
      (GapTriangleFreeEdgeVertexCover rConst αConst M₀) := by
    have : Nonempty Alphabet := ⟨(false, fun _ => false)⟩
    refine ⟨fullReduction M₀, isPolyTime_fullReduction M₀, fun g hg => ?_, fun g hg => ?_⟩
    · exact yes_fullReduction M₀ (mem_yes_GapTwoCSP.1 hg)
    · have hno := (mem_no_GapTwoCSP (by norm_num : (1 - 1 / 2 ^ 61 : ℝ) < 1)).1 hg
      exact no_fullReduction M₀ (by linarith)
  exact GapTwoCSP_npHard.trans hred

/-- Unless `P = NP`, there exist universal constants `0 < r < 1` and `0 < α < 1 / r - 1` such that
for every minimum edge count `M₀ : ℕ`, `GapTriangleFreeEdgeVertexCover r α M₀` does not belong to
`PromiseP encGraph`. -/
theorem exists_notMem_PromiseP_gapTriangleFreeEdgeVertexCover
    {β : Type} {enc : β ↪ List Bool} (h : P enc ≠ NP enc) :
    ∃ (r α : ℝ), 0 < r ∧ r < 1 ∧ 0 < α ∧ α < 1 / r - 1 ∧
      ∀ M₀ : ℕ, GapTriangleFreeEdgeVertexCover r α M₀ ∉ PromiseP encGraph := by
  obtain ⟨r, α, hr0, hr1, hα0, hα1, hhard⟩ := exists_npHard_gapTriangleFreeEdgeVertexCover
  exact ⟨r, α, hr0, hr1, hα0, hα1, fun M₀ => (hhard M₀).notMem_PromiseP h⟩

/-! ### Private Non-Vacuity Witness -/

private example :
    ∃ G : Cslib.Complexity.Graph, G ∈ (GapTriangleFreeEdgeVertexCover (1 / 2) (1 / 4) 2).yes := by
  let G : Cslib.Complexity.Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  refine ⟨G, ⟨?_, ?_, ?_, ?_⟩⟩
  · have hvc : (⟨G, 1⟩ : VertexCoverInstance) ∈ VertexCover := by
      rw [mem_VertexCover_iff]
      refine ⟨{1}, fun v hv => by simp at hv; simp [G, hv], fun u hu v hv hadj => ?_, by simp⟩
      rw [Graph.toSimpleGraph_adj] at hadj
      rcases hadj.2 with h | h <;>
        simp only [G, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hle : G.vertexCoverNum ≤ 1 := Graph.vertexCoverNum_le_of_mem_VertexCover hvc
    have hm : G.induced.edgeFinset.card = 2 :=
      card_edgeFinset_of_ordered_nodup (N := 3) rfl (by decide) (by decide)
    change (G.vertexCoverNum : ℝ) ≤ (1 / 2) * (G.induced.edgeFinset.card : ℝ)
    rw [hm]
    have hle_r : (G.vertexCoverNum : ℝ) ≤ 1 := by exact_mod_cast hle
    linarith
  · intro t ht
    rw [SimpleGraph.isNClique_iff] at ht
    obtain ⟨hclq, hcard⟩ := ht
    have h3 : Fintype.card {v // v ∈ G.vertices} = 3 := by
      rw [Graph.card_vertexSubtype]
      decide
    have ht_univ : t = Finset.univ := Finset.eq_univ_of_card t (hcard.trans h3.symm)
    subst ht_univ
    have hadj : G.induced.Adj ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      hclq (Finset.mem_univ _) (Finset.mem_univ _) (by decide)
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
    simp [G] at hadj
  · intro ⟨v, hv⟩
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa [G] using hv
    rcases hv' with rfl | rfl | rfl
    · exact ⟨⟨1, by decide⟩, by rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; simp [G]⟩
    · exact ⟨⟨0, by decide⟩, by rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; simp [G]⟩
    · exact ⟨⟨1, by decide⟩, by rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; simp [G]⟩
  · have hm : G.induced.edgeFinset.card = 2 :=
      card_edgeFinset_of_ordered_nodup (N := 3) rfl (by decide) (by decide)
    omega

end Cslib.Complexity
