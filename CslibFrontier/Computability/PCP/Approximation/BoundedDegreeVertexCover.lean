module

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.PCP.Approximation.IndependentSet
public import CslibFrontier.Computability.PCP.Encoded.DegreeReduction
public import CslibFrontier.Computability.PCP.Encoded.GapTheorem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.TowerTable.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.PCP.Encoded.Constraints
import CslibFrontier.Computability.PCP.DegreeReduction
import Mathlib.Data.FinEnum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# NP-Hardness of Bounded-Degree Gap Vertex Cover

This module proves unconditionally under standard Lean axioms that approximating Minimum Vertex
Cover within a constant factor `1 + δ` on constant-degree graphs is `NP`-hard.

The reduction starts from the PCP gap graph (`Cslib.PCP.Encoded.gapGraph`), applies one
degree-reduction step (`Cslib.PCP.Encoded.Graph.degreeReduce` with
`Cslib.RotationMap.arithmeticExpander`), and reduces sequentially through MAX-3SAT, MAX-E3SAT, and
the conflict-graph Independent Set / Vertex Cover reduction. Tracking vertex incidences across each
stage yields an explicit constant maximum degree and constant approximation gap.

## Main definitions

* `CslibFrontier.Computability.PCP.Approximation.BoundedDegreeGapVertexCover`: `GapVertexCover r`
  restricted to `Nodup` graphs with `1 ≤ k`, nonempty edge set, and maximum degree at most `d`.
* `CslibFrontier.Computability.PCP.Approximation.boundedDegreeVC_deg`, `boundedDegreeVC_gap`:
  explicit constant maximum degree and approximation gap.
* `CslibFrontier.Computability.PCP.Approximation.satToBoundedDegreeVC`: polynomial-time reduction
  from `SAT` to `BoundedDegreeGapVertexCover`.

## Main results

* `CslibFrontier.Computability.PCP.Approximation.computableInPolyTime_satToBoundedDegreeVC`:
  polynomial-time computability of the reduction.
* `CslibFrontier.Computability.PCP.Approximation.polyTimeReducible_SAT_boundedDegreeGapVertexCover`:
  `SAT` reduces in polynomial time to `BoundedDegreeGapVertexCover`.
* `CslibFrontier.Computability.PCP.Approximation.boundedDegreeGapVertexCover_npHard`:
  `BoundedDegreeGapVertexCover` is `NP`-hard for explicit constants `d ≥ 1` and `δ > 0`.
* `CslibFrontier.Computability.PCP.Approximation.exists_boundedDegree_gapVertexCover_npHard`:
  existential summary of constant-degree `GapVertexCover` `NP`-hardness.
-/

public section

namespace CslibFrontier.Computability.PCP.Approximation

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Bounded-degree Gap Vertex Cover promise problem -/

/-- `GapVertexCover r` restricted to non-degenerate graphs (`vertices.Nodup`, `1 ≤ k`, at least
one edge in `induced`, and maximum degree at most `d`). -/
@[expose] noncomputable def BoundedDegreeGapVertexCover (d : ℕ) (r : ℝ) :
    PromiseProblem VertexCoverInstance :=
  (GapVertexCover r).restrict
    {x | x.graph.vertices.Nodup ∧ 1 ≤ x.k ∧
      x.graph.induced.edgeFinset.Nonempty ∧
      ∀ v, x.graph.induced.degree v ≤ d}

/-! ### Degree-reduced Dinur PCP constraint graph -/

section DegreeReducedGapGraph

local notation "SelAlpha" => (Bool × (Fin 6 → Bool))
local notation "SelConstraint" => (SelAlpha → SelAlpha → Bool)
local notation "ExpLabel" => RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257

private local instance instFinEnumZMod257 : FinEnum (ZMod 257) :=
  FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm

attribute [local instance] HadamardTester.instFinEnumBool
  Cslib.PCP.HadamardTester.Rand.finEnum

/-- Existence of a duplicate-free complete enumeration list for any finite type. -/
private theorem exists_nodup_univ_list (α : Type) [Finite α] :
    ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l) ∧ l.length = Nat.card α := by
  classical
  have : Fintype α := Fintype.ofFinite α
  refine ⟨(Finset.univ : Finset α).toList, Finset.nodup_toList _,
    fun x => Finset.mem_toList.mpr (Finset.mem_univ x), ?_⟩
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_eq_nat_card]

/-- Opaque nodup enumeration of the arithmetic expander labels (avoids kernel reduction of the
`2 * 257^12`-element list). -/
private noncomputable def expLabels : List ExpLabel :=
  (exists_nodup_univ_list ExpLabel).choose

private theorem nodup_expLabels : expLabels.Nodup :=
  (exists_nodup_univ_list ExpLabel).choose_spec.1

private theorem mem_expLabels (d : ExpLabel) : d ∈ expLabels :=
  (exists_nodup_univ_list ExpLabel).choose_spec.2.1 d

private theorem length_expLabels : expLabels.length = Nat.card ExpLabel :=
  (exists_nodup_univ_list ExpLabel).choose_spec.2.2

/-- Apply Dinur's PCP `gapGraph`, one degree-reduction pass using the arithmetic expander, and
tabulate the resulting constraints back to `SelConstraint`. -/
noncomputable def degRedGapGraph (φ : CNF ℕ) : Cslib.PCP.Encoded.Graph SelConstraint :=
  ((gapGraph φ).degreeReduce (fun _ _ => true) RotationMap.arithmeticExpanderRotate expLabels)
    |>.mapConstraints (Cslib.PCP.Encoded.Graph.degreeReduceEval id)

/-- Fixed positive soundness gap retained by `degRedGapGraph` on unsatisfiable CNF formulas. -/
noncomputable def degRedGap : ℝ :=
  min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * (Nat.card ExpLabel : ℝ)) /
    (2 * (1 + (Nat.card ExpLabel : ℝ))) *
    ConstraintGraph.Amplification.Arithmetic.gap

private theorem degRedGap_pos : 0 < degRedGap := by
  unfold degRedGap
  have hcard : (0 : ℝ) < Nat.card ExpLabel :=
    Nat.cast_pos.mpr (by rw [← Fintype.card_eq_nat_card]; exact Fintype.card_pos)
  have h1 : (0 : ℝ) < 1 - (1 - 9 / (400 * (257 : ℝ) ^ 16)) := by norm_num
  have hmin : 0 < min (1 : ℝ)
      ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * (Nat.card ExpLabel : ℝ)) :=
    lt_min zero_lt_one (mul_pos h1 hcard)
  have hgap : 0 < ConstraintGraph.Amplification.Arithmetic.gap :=
    ConstraintGraph.Amplification.Arithmetic.gap_pos
  positivity

private theorem degRedGap_lt_one : degRedGap < 1 := by
  unfold degRedGap
  have hcard : (0 : ℝ) ≤ Nat.card ExpLabel := Nat.cast_nonneg _
  have hmin : min (1 : ℝ)
      ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * (Nat.card ExpLabel : ℝ)) ≤ 1 :=
    min_le_left _ _
  have hdiv : min (1 : ℝ)
      ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * (Nat.card ExpLabel : ℝ)) /
      (2 * (1 + (Nat.card ExpLabel : ℝ))) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hgap : ConstraintGraph.Amplification.Arithmetic.gap ≤ 1 :=
    ConstraintGraph.Amplification.Arithmetic.gap_le_one
  have hgap0 : 0 ≤ ConstraintGraph.Amplification.Arithmetic.gap :=
    ConstraintGraph.Amplification.Arithmetic.gap_pos.le
  nlinarith

/-- `degRedGapGraph` is computable in polynomial time. -/
theorem isPolyTime_degRedGapGraph :
    ComputableInPolyTime degRedGapGraph encCNF
      (Cslib.PCP.Encoded.Graph.encoding encConstraintTable) := by
  have hrot := RotationMap.polytime_arithmeticExpanderRotate (encFinEnum ExpLabel)
  have h1 : ComputableInPolyTime (gapGraph (V := ℕ)) encCNF
      (Cslib.PCP.Encoded.Graph.encoding encConstraintTable) :=
    isPolyTime_gapGraph .id'
  have h2 := (Cslib.PCP.Encoded.Graph.isPolyTime_degreeReduce
    (enc := encConstraintTable (α := SelAlpha))
    (labelEncoding := encFinEnum ExpLabel) (fun _ _ => true) expLabels
    RotationMap.arithmeticExpanderRotate hrot).comp h1
  have heval0 := Cslib.PCP.Encoded.Graph.isPolyTime_constraintTableEval
    (α := SelAlpha) (encFinEnum SelAlpha)
  have heval := Cslib.PCP.Encoded.Graph.isPolyTime_degreeReduceEval
    (enc := encConstraintTable (α := SelAlpha))
    (alphabet := encFinEnum SelAlpha) (eval := id) heval0
  have h3 := Cslib.PCP.Encoded.Graph.isPolyTime_tabulateConstraints
    (enc := Cslib.PCP.Encoded.Graph.encDegreeReduceConstraint (encConstraintTable (α := SelAlpha)))
    (alphabet := encFinEnum SelAlpha) (eval := Cslib.PCP.Encoded.Graph.degreeReduceEval id) heval
  exact h3.comp h2

/-- `degRedGapGraph` preserves satisfiability. -/
theorem satisfiable_degRedGapGraph_iff (φ : CNF ℕ) :
    ((degRedGapGraph φ).toGraph id).Satisfiable ↔ φ.Satisfiable := by
  unfold degRedGapGraph
  rw [Cslib.PCP.Encoded.Graph.satisfiable_mapConstraints_iff]
  change ((gapGraph φ).degreeReduce (fun _ _ => true) RotationMap.arithmeticExpanderRotate
    expLabels |>.toGraph (Cslib.PCP.Encoded.Graph.degreeReduceEval id)).Satisfiable ↔ φ.Satisfiable
  rw [Cslib.PCP.Encoded.Graph.satisfiable_degreeReduce_iff (gapGraph φ) id (fun _ _ => true)
    RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
    RotationMap.arithmeticExpanderRotate_eq expLabels nodup_expLabels mem_expLabels]
  have hred : (((gapGraph φ).toGraph id).degreeReduce
      ((gapGraph φ).cloudFamily id (fun _ _ => true)
        RotationMap.arithmeticExpander)).toConstraintGraph.Satisfiable ↔
      ((gapGraph φ).toGraph id).Satisfiable :=
    ConstraintGraph.satisfiable_degreeReduce_iff
      ((gapGraph φ).cloudFamily id (fun _ _ => true) RotationMap.arithmeticExpander)
      (μ := 1 - 9 / (400 * (257 : ℝ) ^ 16))
      (by norm_num) (fun v => by
        have hexp :
            (RotationMap.arithmeticExpander
              ((gapGraph φ).cloud (fun _ _ => true) v).length).spectralExpansion ≤
            1 - 9 / (400 * (257 : ℝ) ^ 16) := by
          convert RotationMap.spectralExpansion_arithmeticExpander_le
            ((gapGraph φ).cloud (fun _ _ => true) v).length using 2
        simpa only [Cslib.PCP.Encoded.Graph.cloudFamily,
          RotationMap.spectralExpansion_reindex] using hexp)
  exact hred.trans (satisfiable_gapGraph_iff φ)

/-- Unsatisfiable CNF formulas yield `unsatVal ≥ degRedGap`. -/
theorem degRedGap_le_unsatVal_degRedGapGraph (φ : CNF ℕ) (hφ : ¬ φ.Satisfiable) :
    degRedGap ≤ ((degRedGapGraph φ).toGraph id).unsatVal := by
  unfold degRedGapGraph
  rw [Cslib.PCP.Encoded.Graph.unsatVal_mapConstraints]
  have h1 := Cslib.PCP.Encoded.Graph.le_unsatVal_degreeReduce (gapGraph φ) id (fun _ _ => true)
    RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
    RotationMap.arithmeticExpanderRotate_eq expLabels nodup_expLabels mem_expLabels
    (1 - 9 / (400 * (257 : ℝ) ^ 16))
    (fun n => by convert RotationMap.spectralExpansion_arithmeticExpander_le n using 2)
  rw [Fintype.card_eq_nat_card] at h1
  have h2 := gap_le_unsatVal_gapGraph φ hφ
  have hc : 0 ≤ min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * (Nat.card ExpLabel : ℝ)) /
      (2 * (1 + (Nat.card ExpLabel : ℝ))) := by
    have hcard : (0 : ℝ) ≤ Nat.card ExpLabel := Nat.cast_nonneg _
    have h1' : (0 : ℝ) ≤ 1 - (1 - 9 / (400 * (257 : ℝ) ^ 16)) := by norm_num
    have hmin : 0 ≤ min (1 : ℝ)
        ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * (Nat.card ExpLabel : ℝ)) :=
      le_min zero_le_one (mul_nonneg h1' hcard)
    positivity
  exact (mul_le_mul_of_nonneg_left h2 hc).trans h1

/-- Constant upper bound on vertex incidence count (`src` + `dst`) in `degRedGapGraph φ`. -/
noncomputable def degRedEdgeIncidenceBound : ℕ := 2 * (1 + Nat.card ExpLabel)

/-- Helper: `List.countP p l` equals the cardinality of the matching `Fin l.length` filter. -/
private theorem countP_eq_card_fin_filter {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (Finset.univ.filter fun i : Fin l.length => p l[i] = true).card := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ih]
    simp only [List.length_cons]
    rw [Fin.card_filter_univ_succ]
    cases hp : p a <;> simp [hp, Nat.add_comm]

/-- Every vertex `u` appears as `src` or `dst` in at most `degRedEdgeIncidenceBound` edges of
`degRedGapGraph φ`. -/
theorem incidence_degRedGapGraph_le (φ : CNF ℕ) (u : ℕ) :
    ((degRedGapGraph φ).edges.countP fun e => decide (e.src = u)) +
      ((degRedGapGraph φ).edges.countP fun e => decide (e.dst = u)) ≤
      degRedEdgeIncidenceBound := by
  let g0 := gapGraph φ
  let g1 := g0.degreeReduce (fun _ _ => true) RotationMap.arithmeticExpanderRotate expLabels
  have heq_src : ((degRedGapGraph φ).edges.countP fun e => decide (e.src = u)) =
      (g1.edges.countP fun e => decide (e.src = u)) := by
    simp [degRedGapGraph, g1, g0, Cslib.PCP.Encoded.Graph.mapConstraints, List.countP_map,
      Function.comp_def]
  have heq_dst : ((degRedGapGraph φ).edges.countP fun e => decide (e.dst = u)) =
      (g1.edges.countP fun e => decide (e.dst = u)) := by
    simp [degRedGapGraph, g1, g0, Cslib.PCP.Encoded.Graph.mapConstraints, List.countP_map,
      Function.comp_def]
  rw [heq_src, heq_dst, countP_eq_card_fin_filter, countP_eq_card_fin_filter]
  classical
  let enum := g0.degreeReduceEnumeration (fun _ _ => true)
    RotationMap.arithmeticExpanderRotate expLabels nodup_expLabels mem_expLabels
  let toFin : Unit ⊕ ExpLabel → Fin (1 + expLabels.length) := fun d =>
    match d with
    | .inl () => ⟨0, by omega⟩
    | .inr x => ⟨expLabels.idxOf x + 1, by
        have := List.idxOf_lt_length_iff.mpr (mem_expLabels x); omega⟩
  have htoFin_inj : Function.Injective toFin := by
    rintro (⟨⟩ | x) (⟨⟩ | y) h
    · rfl
    · simp [toFin] at h
    · simp [toFin] at h
    · simp only [toFin, Fin.mk.injEq, Nat.add_right_cancel_iff] at h
      have hx := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_expLabels x))
      have hy := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_expLabels y))
      simp_rw [h] at hx
      exact congrArg Sum.inr (hx.symm.trans hy)
  have hsrc_i : ∀ i : Fin g1.edges.length,
      g1.edges[i].src =
        Cslib.PCP.Encoded.Graph.halfEdgeNumber ((enum.equiv i).1.1.val, (enum.equiv i).1.2) := by
    intro i
    have hget := enum.get_eq i
    rw [List.get_eq_getElem] at hget
    change (g0.degreeReduce (fun _ _ => true) RotationMap.arithmeticExpanderRotate
      expLabels).edges[i.val].src = _
    rw [hget, Cslib.PCP.Encoded.Graph.src_degreeReduceEdge]
    rfl
  have hsrc :
      (Finset.univ.filter fun i : Fin g1.edges.length =>
        decide (g1.edges[i].src = u) = true).card ≤ 1 + expLabels.length := by
    have hinj : Set.InjOn (fun i : Fin g1.edges.length => toFin (enum.equiv i).2)
        (Finset.univ.filter fun i : Fin g1.edges.length =>
          decide (g1.edges[i].src = u) = true) := by
      intro i hi j hj h2'
      have h2 := htoFin_inj h2'
      have hi' : g1.edges[i].src = u := decide_eq_true_eq.mp (Finset.mem_filter.mp hi).2
      have hj' : g1.edges[j].src = u := decide_eq_true_eq.mp (Finset.mem_filter.mp hj).2
      have h1 : (enum.equiv i).1 = (enum.equiv j).1 :=
        Cslib.PCP.Encoded.Graph.halfEdgeNumber_fin_injective g0.edges.length
          ((hsrc_i i).symm.trans (hi'.trans (hj'.symm.trans (hsrc_i j))))
      exact enum.equiv.injective (Prod.ext h1 h2)
    calc (Finset.univ.filter fun i : Fin g1.edges.length =>
            decide (g1.edges[i].src = u) = true).card
        ≤ (Finset.univ : Finset (Fin (1 + expLabels.length))).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
      _ = 1 + expLabels.length := by simp
  have hdst :
      (Finset.univ.filter fun i : Fin g1.edges.length =>
        decide (g1.edges[i].dst = u) = true).card ≤ 1 + expLabels.length := by
    let R := ((g0.toGraph id).degreeReduce
      (g0.cloudFamily id (fun _ _ => true) RotationMap.arithmeticExpander)).graph
    have hdst_eq : ∀ i : Fin g1.edges.length,
        g1.edges[i].dst =
          Cslib.PCP.Encoded.Graph.halfEdgeNumber
            ((R.rot (enum.equiv i)).1.1.val, (R.rot (enum.equiv i)).1.2) := by
      intro i
      have hget := enum.get_eq i
      rw [List.get_eq_getElem] at hget
      change (g0.degreeReduce (fun _ _ => true) RotationMap.arithmeticExpanderRotate
        expLabels).edges[i.val].dst = _
      rw [hget]
      rcases hp : enum.equiv i with ⟨⟨eIdx, b⟩, u' | d⟩
      · rfl
      · exact congrArg (fun p => Cslib.PCP.Encoded.Graph.halfEdgeNumber p.1)
          (g0.cloudRotation_eq id (fun _ _ => true) RotationMap.arithmeticExpander
            RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq
            ((g0.toGraph id).endpoint (eIdx, b)) ⟨(eIdx, b), rfl⟩ d)
    have hinj : Set.InjOn (fun i : Fin g1.edges.length => toFin (R.rot (enum.equiv i)).2)
        (Finset.univ.filter fun i : Fin g1.edges.length =>
          decide (g1.edges[i].dst = u) = true) := by
      intro i hi j hj h2'
      have h2 := htoFin_inj h2'
      have hi' : g1.edges[i].dst = u := decide_eq_true_eq.mp (Finset.mem_filter.mp hi).2
      have hj' : g1.edges[j].dst = u := decide_eq_true_eq.mp (Finset.mem_filter.mp hj).2
      have h1 : (R.rot (enum.equiv i)).1 = (R.rot (enum.equiv j)).1 :=
        Cslib.PCP.Encoded.Graph.halfEdgeNumber_fin_injective g0.edges.length
          ((hdst_eq i).symm.trans (hi'.trans (hj'.symm.trans (hdst_eq j))))
      have hrot_eq : R.rot (enum.equiv i) = R.rot (enum.equiv j) := Prod.ext h1 h2
      have he_eq : enum.equiv i = enum.equiv j := by
        rw [← R.rot_rot (enum.equiv i), hrot_eq, R.rot_rot]
      exact enum.equiv.injective he_eq
    calc (Finset.univ.filter fun i : Fin g1.edges.length =>
            decide (g1.edges[i].dst = u) = true).card
        ≤ (Finset.univ : Finset (Fin (1 + expLabels.length))).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
      _ = 1 + expLabels.length := by simp
  rw [degRedEdgeIncidenceBound, ← length_expLabels]
  omega

/-! ### Tracking variable occurrence counts through `toCNF`, `toThreeSAT`, `GapExactThreeSAT` -/

/-- Total number of occurrences of variable `v` in a CNF formula `φ`. -/
def varCount {V : Type*} [DecidableEq V] (φ : CNF V) (v : V) : ℕ :=
  (φ.map fun c => c.countP fun l => decide (l.1 = v)).sum

private theorem varCount_nil {V : Type*} [DecidableEq V] (v : V) : varCount ([] : CNF V) v = 0 :=
  rfl

private theorem varCount_cons {V : Type*} [DecidableEq V] (c : Clause V) (φ : CNF V) (v : V) :
    varCount (c :: φ) v = (c.countP fun l => decide (l.1 = v)) + varCount φ v :=
  rfl

private theorem varCount_append {V : Type*} [DecidableEq V] (φ₁ φ₂ : CNF V) (v : V) :
    varCount (φ₁ ++ φ₂) v = varCount φ₁ v + varCount φ₂ v := by
  simp [varCount]

private theorem varCount_flatMap {α V : Type*} [DecidableEq V] (l : List α) (f : α → CNF V)
    (v : V) : varCount (l.flatMap f) v = (l.map fun a => varCount (f a) v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [varCount_append, ih]

private theorem varCount_relabel_le_of_inj {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) (φ : CNF V) (w : W) {B : ℕ}
    (hB : ∀ v, f v = w → varCount φ v ≤ B) :
    varCount (φ.relabel f) w ≤ B := by
  classical
  by_cases hex : ∃ v, f v = w
  · obtain ⟨v, rfl⟩ := hex
    have heq : ∀ ψ : CNF V, varCount (ψ.relabel f) (f v) = varCount ψ v := by
      intro ψ
      induction ψ with
      | nil => simp [varCount, CNF.relabel]
      | cons c ψ ih =>
        simp only [CNF.relabel, List.map_cons, varCount_cons]
        change (Clause.relabel f c).countP (fun l => decide (l.1 = f v)) +
            varCount (CNF.relabel f ψ) (f v) = _
        rw [ih]
        congr 1
        simp only [Clause.relabel, List.countP_map, Function.comp_def, Prod.map_fst, hf.eq_iff]
    rw [heq]
    exact hB v rfl
  · have hzero : ∀ ψ : CNF V, varCount (ψ.relabel f) w = 0 := by
      intro ψ
      induction ψ with
      | nil => simp [varCount, CNF.relabel]
      | cons c ψ ih =>
        simp only [CNF.relabel, List.map_cons, varCount_cons]
        change (Clause.relabel f c).countP (fun l => decide (l.1 = w)) +
            varCount (CNF.relabel f ψ) w = 0
        rw [ih, Nat.add_zero, List.countP_eq_zero]
        intro l hl
        obtain ⟨l₀, -, rfl⟩ := List.mem_map.mp hl
        simp only [decide_eq_true_eq]
        exact fun heq => hex ⟨l₀.1, heq⟩
    rw [hzero]
    exact Nat.zero_le B

private theorem countP_excludeClause_le {α : Type} {k : ℕ} (e : α ≃ (Fin k → Bool))
    (u w : ℕ) (p : α × α) (v : ℕ) :
    ((Cslib.PCP.Encoded.Graph.excludeClause e u w p).countP fun l => decide (l.1 = v)) ≤
      (if u = v.unpair.1 then 1 else 0) + (if w = v.unpair.1 then 1 else 0) := by
  unfold Cslib.PCP.Encoded.Graph.excludeClause
  rw [List.countP_append]
  have hhalf (a : ℕ) (g : Fin k → Bool) :
      (((List.finRange k).map fun i : Fin k => (Nat.pair a i.val, g i)).countP
        fun l => decide (l.1 = v)) ≤ if a = v.unpair.1 then 1 else 0 := by
    rw [List.countP_map, countP_eq_card_fin_filter]
    split_ifs with ha
    · have hsub : (Finset.univ.filter fun idx : Fin (List.finRange k).length =>
          decide (Nat.pair a (List.finRange k)[idx].val = v) = true).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        have hi' := decide_eq_true_eq.mp (Finset.mem_filter.mp hi).2
        have hj' := decide_eq_true_eq.mp (Finset.mem_filter.mp hj).2
        have heq := (Nat.pair_eq_pair.mp (hi'.trans hj'.symm)).2
        have hgi : (List.finRange k)[i].val = i.val := by simp
        have hgj : (List.finRange k)[j].val = j.val := by simp
        rw [hgi, hgj] at heq
        exact Fin.ext heq
      exact hsub
    · apply Nat.le_of_eq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro idx _ hdec
      have hpair := decide_eq_true_eq.mp hdec
      have := congrArg (fun n => n.unpair.1) hpair
      rw [Nat.unpair_pair] at this
      exact ha this
  exact Nat.add_le_add (hhalf u _) (hhalf w _)

private theorem varCount_toCNF_le {α : Type} {k : ℕ} (e : α ≃ (Fin k → Bool))
    (pairs : List (α × α)) (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) (v : ℕ) :
    varCount (Cslib.PCP.Encoded.Graph.toCNF e pairs g) v ≤
      pairs.length *
        ((g.edges.countP fun d => decide (d.src = v.unpair.1)) +
          (g.edges.countP fun d => decide (d.dst = v.unpair.1))) := by
  unfold Cslib.PCP.Encoded.Graph.toCNF
  rw [varCount_flatMap]
  have hedge : ∀ d : Cslib.PCP.Encoded.Edge (α → α → Bool),
      varCount (Cslib.PCP.Encoded.Graph.edgeCNF e pairs d) v ≤
        pairs.length * ((if d.src = v.unpair.1 then 1 else 0) +
          (if d.dst = v.unpair.1 then 1 else 0)) := by
    intro d
    unfold Cslib.PCP.Encoded.Graph.edgeCNF varCount
    rw [List.map_map]
    have hsum_bound : ∀ l : List (α × α),
        (l.map fun p => (Cslib.PCP.Encoded.Graph.excludeClause e d.src d.dst p).countP
          fun l => decide (l.1 = v)).sum ≤
        l.length * ((if d.src = v.unpair.1 then 1 else 0) +
          (if d.dst = v.unpair.1 then 1 else 0)) := by
      intro l
      induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have := countP_excludeClause_le e d.src d.dst p v
        omega
    exact (hsum_bound _).trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _))
  have hsum_le (l : List (Cslib.PCP.Encoded.Edge (α → α → Bool))) :
      (l.map fun d => varCount (Cslib.PCP.Encoded.Graph.edgeCNF e pairs d) v).sum ≤
      (l.map fun d => pairs.length *
        ((if d.src = v.unpair.1 then 1 else 0) + (if d.dst = v.unpair.1 then 1 else 0))).sum := by
    induction l with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hedge d) ih
  have hcount_sum (l : List (Cslib.PCP.Encoded.Edge (α → α → Bool))) :
      (l.map fun d => pairs.length *
        ((if d.src = v.unpair.1 then 1 else 0) + (if d.dst = v.unpair.1 then 1 else 0))).sum =
      pairs.length *
        ((l.countP fun d => decide (d.src = v.unpair.1)) +
          (l.countP fun d => decide (d.dst = v.unpair.1))) := by
    induction l with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
      by_cases h1 : d.src = v.unpair.1 <;> by_cases h2 : d.dst = v.unpair.1 <;>
        simp [h1, h2] <;> ring
  exact (hsum_le g.edges).trans_eq (hcount_sum g.edges)

/-- Occurrence count of an original variable `Sum.inl v` is preserved by `Clause.splitAux`. -/
private theorem varCount_splitAux_inl {V : Type*} [DecidableEq V] (idx : ℕ) (j : ℕ)
    (carry : Literal (V ⊕ (ℕ × ℕ))) (rest : Clause (V ⊕ (ℕ × ℕ))) (v : V) :
    varCount (Clause.splitAux (fun k => Sum.inr (idx, k)) j carry rest) (Sum.inl v) =
      (carry :: rest).countP fun l => decide (l.1 = Sum.inl v) := by
  fun_induction Clause.splitAux (fun k => Sum.inr (idx, k)) j carry rest with
  | case1 j carry b c d rest ih =>
    rw [varCount_cons, ih]
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, reduceCtorEq,
      decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega
  | case2 j carry rest =>
    simp [varCount]

/-- Occurrence count of an auxiliary variable `Sum.inr (idx', m)` in `Clause.splitAux` when no
original literal in `rest` has `Sum.inr` variable. -/
private theorem varCount_splitAux_inr {V : Type*} [DecidableEq V] (idx : ℕ) (j : ℕ)
    (carry : Literal (V ⊕ (ℕ × ℕ))) (rest : Clause (V ⊕ (ℕ × ℕ)))
    (hrest : ∀ l ∈ rest, ∀ p, l.1 ≠ Sum.inr p) (idx' m : ℕ) :
    varCount (Clause.splitAux (fun k => Sum.inr (idx, k)) j carry rest) (Sum.inr (idx', m)) ≤
      (if carry.1 = Sum.inr (idx', m) then 1 else 0) +
        (if idx = idx' ∧ j ≤ m then 2 else 0) := by
  fun_induction Clause.splitAux (fun k => Sum.inr (idx, k)) j carry rest with
  | case1 j carry b c d rest ih =>
    have hb : b.1 ≠ Sum.inr (idx', m) := hrest b (List.mem_cons_self ..) (idx', m)
    have hrest' : ∀ l ∈ c :: d :: rest, ∀ p, l.1 ≠ Sum.inr p := fun l hl =>
      hrest l (List.mem_cons_of_mem b hl)
    have hih := ih hrest'
    simp only [varCount_cons, List.countP_cons, List.countP_nil, hb, decide_eq_true_eq,
      ↓reduceIte, Nat.add_zero]
    by_cases hjm : idx = idx' ∧ j = m
    · obtain ⟨rfl, rfl⟩ := hjm
      simp only [↓reduceIte, Nat.le_refl, and_self, show ¬ (j + 1 ≤ j) by omega, and_false] at hih ⊢
      omega
    · have hne : ¬ (Sum.inr (idx, j) = (Sum.inr (idx', m) : V ⊕ (ℕ × ℕ))) := by
        intro h
        exact hjm (Prod.mk.inj (Sum.inr.inj h))
      simp only [hne, ↓reduceIte, Nat.add_zero] at hih ⊢
      by_cases hlt : idx = idx' ∧ j + 1 ≤ m
      · have hle : idx = idx' ∧ j ≤ m := ⟨hlt.1, by omega⟩
        simp only [hlt, hle] at hih ⊢
        omega
      · have hnot : ¬ (idx = idx' ∧ j ≤ m) := fun ⟨h1, h2⟩ =>
          if h3 : j = m then hjm ⟨h1, h3⟩ else hlt ⟨h1, by omega⟩
        simp only [hlt, hnot, ↓reduceIte] at hih ⊢
        omega
  | case2 j carry rest =>
    have hzero : (rest.countP fun l => decide (l.1 = Sum.inr (idx', m))) = 0 := by
      rw [List.countP_eq_zero]
      intro l hl
      simp [hrest l hl]
    simp only [varCount_cons, varCount_nil, List.countP_cons, hzero, decide_eq_true_eq,
      Nat.add_zero]
    split_ifs <;> omega

private theorem map_fst_zipIdx {α : Type*} (l : List α) (k : ℕ) :
    (l.zipIdx k).map Prod.fst = l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp [List.zipIdx_cons, ih]

private theorem pairwise_snd_zipIdx {α : Type*} (l : List α) (k : ℕ) :
    List.Pairwise (fun x y : α × ℕ => x.2 ≠ y.2) (l.zipIdx k) := by
  induction l generalizing k with
  | nil => simp
  | cons c cs ih =>
    simp only [List.zipIdx_cons, List.pairwise_cons]
    refine ⟨fun y hy heq => ?_, ih (k + 1)⟩
    have hge : k + 1 ≤ y.2 := (List.mem_zipIdx hy).1
    omega

/-- Splitting a CNF formula to 3-CNF via `toThreeSAT` keeps every variable's occurrence count
bounded by `max 2 (max_v varCount φ v)`. -/
private theorem varCount_toThreeSAT_le (φ : CNF ℕ) {B : ℕ} (hB2 : 2 ≤ B)
    (hB : ∀ v, varCount φ v ≤ B) (w : ℕ) :
    varCount (toThreeSAT φ) w ≤ B := by
  unfold toThreeSAT
  refine varCount_relabel_le_of_inj splitVarToNat_injective φ.to3CNF w ?_
  rintro (v | ⟨idx', m⟩) -
  · -- Original variable `Sum.inl v`.
    unfold CNF.to3CNF
    rw [varCount_flatMap]
    have heq : (φ.zipIdx.map fun x =>
        varCount (Clause.split3 (fun j => Sum.inr (x.2, j)) 0 (x.1.relabel Sum.inl))
          (Sum.inl v)).sum = varCount φ v := by
      have hterm : ∀ x : Clause ℕ × ℕ,
          varCount (Clause.split3 (fun j => Sum.inr (x.2, j)) 0 (x.1.relabel Sum.inl))
            (Sum.inl v) = x.1.countP fun l => decide (l.1 = v) := by
        intro ⟨c, idx⟩
        cases c with
        | nil => simp [Clause.split3, Clause.relabel, varCount]
        | cons a rest =>
          simp only [Clause.relabel, List.map_cons, Clause.split3,
            varCount_splitAux_inl, List.countP_cons, List.countP_map, Function.comp_def,
            Prod.map_fst, Sum.inl.injEq]
      simp only [hterm]
      have hmap : (φ.zipIdx.map fun x => x.1.countP fun l => decide (l.1 = v)) =
          φ.map fun c => c.countP fun l => decide (l.1 = v) := by
        have hfst := map_fst_zipIdx φ 0
        conv_rhs => rw [← hfst]
        rw [List.map_map]
        rfl
      rw [hmap]
      rfl
    rw [heq]
    exact hB v
  · -- Fresh auxiliary variable `Sum.inr (idx', m)`: appears only in clause `idx'`, at most twice.
    unfold CNF.to3CNF
    rw [varCount_flatMap]
    have hterm : ∀ x : Clause ℕ × ℕ,
        varCount (Clause.split3 (fun j => Sum.inr (x.2, j)) 0 (x.1.relabel Sum.inl))
          (Sum.inr (idx', m)) ≤ if x.2 = idx' then 2 else 0 := by
      intro ⟨c, idx⟩
      cases c with
      | nil => simp [Clause.split3, Clause.relabel, varCount]
      | cons a rest =>
        simp only [Clause.relabel, List.map_cons, Clause.split3]
        have hrest : ∀ l ∈ rest.map (Prod.map (Sum.inl (β := ℕ × ℕ)) id),
            ∀ p : ℕ × ℕ, l.1 ≠ Sum.inr p := by
          intro l hl p
          obtain ⟨l₀, -, rfl⟩ := List.mem_map.mp hl
          simp
        have h := varCount_splitAux_inr idx 0 (Prod.map Sum.inl id a)
          (rest.map (Prod.map Sum.inl id)) hrest idx' m
        simp only [Prod.map_fst, reduceCtorEq, ↓reduceIte, Nat.zero_le, and_true,
          zero_add] at h
        exact h
    have hsum_le :
        (φ.zipIdx.map fun x =>
          varCount (Clause.split3 (fun j => Sum.inr (x.2, j)) 0 (x.1.relabel Sum.inl))
            (Sum.inr (idx', m))).sum ≤
        (φ.zipIdx.map fun x => if x.2 = idx' then 2 else 0).sum := by
      have hsub : ∀ l : List (Clause ℕ × ℕ),
          (l.map fun x => varCount (Clause.split3 (fun j => Sum.inr (x.2, j)) 0
            (x.1.relabel Sum.inl)) (Sum.inr (idx', m))).sum ≤
          (l.map fun x => if x.2 = idx' then 2 else 0).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hterm x) ih
      exact hsub φ.zipIdx
    have hzip_le : ∀ (l : List (Clause ℕ)) (k : ℕ),
        ((l.zipIdx k).map fun x => if x.2 = idx' then 2 else 0).sum ≤ 2 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons c cs ih =>
        intro k
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
        by_cases hk : k = idx'
        · subst hk
          have hzero : ((cs.zipIdx (k + 1)).map fun x => if x.2 = k then 2 else 0).sum = 0 := by
            rw [List.sum_eq_zero_iff]
            intro n hn
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
            have hge : k + 1 ≤ x.2 := (List.mem_zipIdx hx).1
            have hne : x.2 ≠ k := by omega
            simp [hne]
          simp only [↓reduceIte, hzero, Nat.add_zero, le_refl]
        · simp only [hk, ↓reduceIte, zero_add]
          exact ih (k + 1)
    exact (hsum_le.trans (hzip_le φ 0)).trans hB2

private theorem varCount_padClause_le (c : Clause ℕ) (w : ℕ) :
    ((ExactThreeSAT.padClause c).countP fun l => decide (l.1 = w)) ≤
      3 * (c.countP fun l => decide (l.1 = w)) := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, t⟩⟩⟩
  · simp [ExactThreeSAT.padClause]
  · simp only [ExactThreeSAT.padClause, List.length_singleton, ↓reduceIte, List.countP_append,
      List.countP_cons, List.countP_nil]
    omega
  · simp only [ExactThreeSAT.padClause, List.length_cons, List.length_nil,
      show ¬ (2 = 1) by omega, ↓reduceIte, List.headD_cons, List.countP_append, List.countP_cons,
      List.countP_nil]
    omega
  · simp only [ExactThreeSAT.padClause, List.length_cons,
      show ¬ (t.length + 1 + 1 + 1 = 1) by omega,
      show ¬ (t.length + 1 + 1 + 1 = 2) by omega, ↓reduceIte]
    omega

private theorem varCount_gapExactThreeSAT_reduce_le (φ : CNF ℕ) {B : ℕ} (hB2 : 2 ≤ B)
    (hB : ∀ w, varCount φ w ≤ B) (w : ℕ) :
    varCount (GapExactThreeSAT.reduce φ) w ≤ 3 * B := by
  unfold GapExactThreeSAT.reduce
  split_ifs
  · -- `contradiction` has only 6 literals total.
    unfold GapExactThreeSAT.contradiction varCount
    by_cases hw : 0 = w
    · simp [hw]; omega
    · simp [hw]
  · unfold toExactThreeSAT varCount
    rw [List.map_map]
    have hle : ∀ l : CNF ℕ,
        (l.map fun c => (ExactThreeSAT.padClause c).countP fun l => decide (l.1 = w)).sum ≤
          3 * (l.map fun c => c.countP fun l => decide (l.1 = w)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        have := varCount_padClause_le c w
        omega
    exact (hle φ).trans (Nat.mul_le_mul_left 3 (hB w))

/-! ### Degree bound on Karp's graph for bounded-occurrence Exact-3SAT -/

/-- The number of occurrences in `occurrences φ` with variable `v` equals `varCount φ v`. -/
private theorem countP_occurrences_var (φ : CNF ℕ) (v : ℕ) :
    ((occurrences φ).countP fun o => decide (o.lit.1 = v)) = varCount φ v := by
  unfold occurrences varCount
  rw [List.countP_flatMap]
  have h1 : ∀ x : Clause ℕ × ℕ,
      ((x.1.zipIdx.map fun y => (⟨x.2, y.2, y.1⟩ : Occurrence ℕ)).countP
        fun o => decide (o.lit.1 = v)) = x.1.countP fun l => decide (l.1 = v) := by
    intro ⟨c, i⟩
    rw [List.countP_map]
    have hfst := map_fst_zipIdx c 0
    conv_rhs => rw [← hfst]
    rw [List.countP_map]
    rfl
  simp only [Function.comp_def, h1]
  congr 1
  have hfst := map_fst_zipIdx φ 0
  conv_rhs => rw [← hfst]
  rw [List.map_map]
  rfl

/-- Every vertex of Karp's graph `(SAT.toIndependentSet φ).graph.induced` has degree at most
`2 + D_var` when every clause of `φ` has length `3` and every variable appears at most `D_var`
times in `φ`. -/
theorem degree_toIndependentSet_le {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3)
    {D_var : ℕ} (hocc : ∀ v, varCount φ v ≤ D_var)
    (x : {v // v ∈ (SAT.toIndependentSet φ).graph.vertices}) :
    (SAT.toIndependentSet φ).graph.induced.degree x ≤ 2 + D_var := by
  classical
  have hmem_occ : ∀ v ∈ (SAT.toIndependentSet φ).graph.vertices,
      ∃ o ∈ occurrences φ, o.vertex = v := by
    intro v hv
    simpa [SAT.toIndependentSet] using hv
  choose! occ hocc_mem hocc_vert using hmem_occ
  let ox := occ x.1
  have hox_mem : ox ∈ occurrences φ := hocc_mem x.1 x.2
  have hox_vert : ox.vertex = x.1 := hocc_vert x.1 x.2
  let nbrs := (SAT.toIndependentSet φ).graph.induced.neighborFinset x
  let sameCl := nbrs.filter fun y => (occ y.1).clause = ox.clause
  let sameVar := nbrs.filter fun y => (occ y.1).lit.1 = ox.lit.1
  have hsub : nbrs ⊆ sameCl ∪ sameVar := by
    intro y hy
    have hadj : (SAT.toIndependentSet φ).graph.toSimpleGraph.Adj x.1 y.1 := by
      simpa [nbrs, SimpleGraph.mem_neighborFinset, Graph.induced_adj] using hy
    rw [← hox_vert, ← hocc_vert y.1 y.2,
      SAT.adj_toIndependentSet_iff hox_mem (hocc_mem y.1 y.2)] at hadj
    rcases hadj with ⟨hcl, -⟩ | ⟨hvar, -⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hcl.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hvar.symm⟩)
  have hcard_cl : sameCl.card ≤ 2 := by
    obtain ⟨hox_cl, hox_pos, -⟩ := mem_occurrences.mp hox_mem
    have hcl_len : φ[ox.clause].length = 3 := h3 _ (List.getElem_mem hox_cl)
    let posFin : Finset (Fin 3) := Finset.univ.erase ⟨ox.pos, hcl_len ▸ hox_pos⟩
    have hpos_card : posFin.card = 2 := by simp [posFin]
    rw [← hpos_card]
    refine Finset.card_le_card_of_injOn
      (fun y => ⟨(occ y.1).pos % 3, Nat.mod_lt _ (by decide)⟩) ?_ ?_
    · intro y hy
      have hy_nbr := (Finset.mem_filter.mp hy).1
      have hy_cl : (occ y.1).clause = ox.clause := (Finset.mem_filter.mp hy).2
      obtain ⟨hy_c, hy_p, -⟩ := mem_occurrences.mp (hocc_mem y.1 y.2)
      have hy_lt : (occ y.1).pos < 3 := by
        have := h3 _ (List.getElem_mem hy_c)
        omega
      have hy_ne_x : y ≠ x :=
        (SAT.toIndependentSet φ).graph.induced.ne_of_adj
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hy_nbr).symm
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hpeq
      have hpos_eq : (occ y.1).pos = ox.pos := by
        have := congrArg Fin.val hpeq
        simpa [Nat.mod_eq_of_lt hy_lt] using this
      apply hy_ne_x
      apply Subtype.ext
      rw [← hocc_vert y.1 y.2, ← hox_vert]
      simp [Occurrence.vertex, hy_cl, hpos_eq]
    · intro y₁ hy₁ y₂ hy₂ heq
      have hcl₁ : (occ y₁.1).clause = ox.clause := (Finset.mem_filter.mp hy₁).2
      have hcl₂ : (occ y₂.1).clause = ox.clause := (Finset.mem_filter.mp hy₂).2
      obtain ⟨h1c, h1p, -⟩ := mem_occurrences.mp (hocc_mem y₁.1 y₁.2)
      obtain ⟨h2c, h2p, -⟩ := mem_occurrences.mp (hocc_mem y₂.1 y₂.2)
      have hlt₁ : (occ y₁.1).pos < 3 := by have := h3 _ (List.getElem_mem h1c); omega
      have hlt₂ : (occ y₂.1).pos < 3 := by have := h3 _ (List.getElem_mem h2c); omega
      have hpos_eq : (occ y₁.1).pos = (occ y₂.1).pos := by
        have := congrArg Fin.val heq
        simpa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] using this
      apply Subtype.ext
      rw [← hocc_vert y₁.1 y₁.2, ← hocc_vert y₂.1 y₂.2]
      simp [Occurrence.vertex, hcl₁, hcl₂, hpos_eq]
  have hcard_var : sameVar.card ≤ D_var := by
    have hcount := countP_occurrences_var φ ox.lit.1
    rw [countP_eq_card_fin_filter] at hcount
    have : Nonempty (Fin (occurrences φ).length) := ⟨⟨0, List.length_pos_of_mem hox_mem⟩⟩
    have hle_count : sameVar.card ≤
        (Finset.univ.filter fun idx : Fin (occurrences φ).length =>
          decide ((occurrences φ)[idx].lit.1 = ox.lit.1) = true).card := by
      have hex_idx : ∀ y ∈ sameVar,
          ∃ idx : Fin (occurrences φ).length, (occurrences φ)[idx] = occ y.1 := by
        intro y _
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hocc_mem y.1 y.2)
        exact ⟨⟨k, hk⟩, hget⟩
      choose! toIdx htoIdx using hex_idx
      refine Finset.card_le_card_of_injOn toIdx ?_ ?_
      · intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [htoIdx y hy]
        exact decide_eq_true_eq.mpr (Finset.mem_filter.mp hy).2
      · intro y₁ hy₁ y₂ hy₂ heq
        have ho_eq : occ y₁.1 = occ y₂.1 := by
          rw [← htoIdx y₁ hy₁, ← htoIdx y₂ hy₂, heq]
        apply Subtype.ext
        rw [← hocc_vert y₁.1 y₁.2, ← hocc_vert y₂.1 y₂.2, ho_eq]
    exact hle_count.trans (hcount.le.trans (hocc ox.lit.1))
  calc (SAT.toIndependentSet φ).graph.induced.degree x
      = nbrs.card := rfl
    _ ≤ (sameCl ∪ sameVar).card := Finset.card_le_card hsub
    _ ≤ sameCl.card + sameVar.card := Finset.card_union_le sameCl sameVar
    _ ≤ 2 + D_var := Nat.add_le_add hcard_cl hcard_var

/-- Vertices of Karp's graph `(SAT.toIndependentSet φ).graph` are duplicate-free. -/
theorem nodup_vertices_toIndependentSet (φ : CNF ℕ) :
    (SAT.toIndependentSet φ).graph.vertices.Nodup := by
  have hpair_nodup : ∀ l : List (Occurrence ℕ),
      (∀ o₁ ∈ l, ∀ o₂ ∈ l, o₁.vertex = o₂.vertex → o₁ = o₂) →
      l.Nodup → (l.map Occurrence.vertex).Nodup := fun l hinj hnd =>
    hnd.map_on fun o₁ ho₁ o₂ ho₂ heq => hinj o₁ ho₁ o₂ ho₂ heq
  apply hpair_nodup (occurrences φ)
  · intro o₁ ho₁ o₂ ho₂ h
    rcases o₁ with ⟨i₁, j₁, l₁⟩
    rcases o₂ with ⟨i₂, j₂, l₂⟩
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp h
    obtain ⟨_, _, hl₁⟩ := mem_occurrences.mp ho₁
    obtain ⟨_, _, hl₂⟩ := mem_occurrences.mp ho₂
    simp only at hl₁ hl₂
    rw [hl₁, hl₂]
  · unfold occurrences
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro ⟨c, i⟩ _
      have hnd : c.zipIdx.Nodup := by
        rw [List.Nodup]
        exact (pairwise_snd_zipIdx c 0).imp fun h heq => h (congrArg Prod.snd heq)
      refine hnd.map fun a b hab => ?_
      injection hab with _ h2 h1
      exact Prod.ext h1 h2
    · refine (pairwise_snd_zipIdx φ 0).imp fun {x₁ x₂} hne o ho₁ ho₂ => ?_
      obtain ⟨y₁, -, rfl⟩ := List.mem_map.mp ho₁
      obtain ⟨y₂, -, heq⟩ := List.mem_map.mp ho₂
      injection heq with hi _ _
      exact hne hi.symm

/-! ### Complete polynomial-time reduction `SAT → BoundedDegreeGapVertexCover` -/

/-- Fixed 7-bit encoding of the 128-symbol PCP alphabet. -/
private def selAlphaBits : SelAlpha ≃ (Fin 7 → Bool) :=
  Fin.consEquiv fun _ : Fin 7 => Bool

/-- Opaque list of all `128^2 = 16384` alphabet pairs (avoids kernel reduction of `Finset.univ`). -/
private noncomputable def selAlphaPairs : List (SelAlpha × SelAlpha) :=
  (exists_nodup_univ_list (SelAlpha × SelAlpha)).choose

private theorem mem_selAlphaPairs (p : SelAlpha × SelAlpha) : p ∈ selAlphaPairs :=
  (exists_nodup_univ_list (SelAlpha × SelAlpha)).choose_spec.2.1 p

private theorem length_selAlphaPairs : selAlphaPairs.length = 128 ^ 2 := by
  unfold selAlphaPairs
  rw [(exists_nodup_univ_list (SelAlpha × SelAlpha)).choose_spec.2.2]
  have h1 : Nat.card SelAlpha = 128 := by
    rw [Nat.card_congr selAlphaBits, Nat.card_fun]
    norm_num
  rw [Nat.card_prod, h1, sq]

/-- Fixed non-degenerate YES instance `(K₂, 1)` used only for the degenerate empty-clause fallback.
-/
private def trivialYesVC : VertexCoverInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, 1⟩

/-- Constant maximum degree produced by `satToBoundedDegreeVC`. -/
noncomputable def boundedDegreeVC_deg : ℕ :=
  2 + 3 * (128 ^ 2 * degRedEdgeIncidenceBound)

/-- Constant approximation gap `δ > 0` produced by `satToBoundedDegreeVC`. -/
@[irreducible] noncomputable def boundedDegreeVC_gap : ℝ :=
  degRedGap / (2 * (128 ^ 2 * 12 : ℕ))

theorem one_le_boundedDegreeVC_deg : 1 ≤ boundedDegreeVC_deg := by
  unfold boundedDegreeVC_deg; omega

theorem boundedDegreeVC_gap_pos : 0 < boundedDegreeVC_gap := by
  unfold boundedDegreeVC_gap
  have := degRedGap_pos
  positivity

/-- The intermediate bounded-occurrence Exact-3SAT formula for a CNF formula `φ`. -/
noncomputable def satToBoundedE3SAT (φ : CNF ℕ) : CNF ℕ :=
  GapExactThreeSAT.reduce
    (toThreeSAT (Cslib.PCP.Encoded.Graph.toCNF selAlphaBits selAlphaPairs (degRedGapGraph φ)))

/-- Complete polynomial-time reduction from `SAT` to `BoundedDegreeGapVertexCover`. -/
noncomputable def satToBoundedDegreeVC (φ : CNF ℕ) : VertexCoverInstance :=
  let ψ := satToBoundedE3SAT φ
  if ψ.isEmpty then trivialYesVC
  else IndependentSet.toVertexCover (SAT.toIndependentSet ψ)

/-- `satToBoundedDegreeVC` is computable in polynomial time. -/
theorem computableInPolyTime_satToBoundedDegreeVC :
    ComputableInPolyTime satToBoundedDegreeVC encCNF encVertexCoverInstance := by
  have h1 : ComputableInPolyTime satToBoundedE3SAT encCNF encCNF := by
    unfold satToBoundedE3SAT
    exact GapExactThreeSAT.computableInPolyTime_reduce.comp
      (computableInPolyTime_toThreeSAT.comp
        ((Cslib.PCP.Encoded.Graph.isPolyTime_toCNF selAlphaBits selAlphaPairs).comp
          isPolyTime_degRedGapGraph))
  have hcond : ComputableInPolyTime (fun φ => (satToBoundedE3SAT φ).isEmpty) encCNF encBool := by
    fun_prop
  have hmain : ComputableInPolyTime
      (fun φ => IndependentSet.toVertexCover (SAT.toIndependentSet (satToBoundedE3SAT φ)))
      encCNF encVertexCoverInstance :=
    IndependentSet.computableInPolyTime_toVertexCover.comp
      (SAT.computableInPolyTime_toIndependentSet.comp h1)
  unfold satToBoundedDegreeVC
  exact hcond.ite (const trivialYesVC) hmain

private theorem trivialYesVC_mem_yes (r : ℝ) :
    trivialYesVC ∈ (BoundedDegreeGapVertexCover boundedDegreeVC_deg r).yes := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `vertexCoverNum K₂ ≤ 1`
    simp only [GapVertexCover, PromiseProblem.mem_yes_gapMin, trivialYesVC, Nat.cast_one]
    have hcov : trivialYesVC.graph.induced.IsVertexCover
        ({⟨0, by simp [trivialYesVC]⟩} : Finset {v // v ∈ trivialYesVC.graph.vertices}) := by
      intro u v huv
      have hadj : trivialYesVC.graph.toSimpleGraph.Adj u.1 v.1 := huv
      simp only [Graph.toSimpleGraph_adj, trivialYesVC, List.mem_singleton, Prod.mk.injEq] at hadj
      rcases hadj.2 with ⟨hu0, _⟩ | ⟨hv0, _⟩
      · exact Or.inl (by
          simp only [Finset.coe_singleton, Set.mem_singleton_iff]
          exact Subtype.ext hu0)
      · exact Or.inr (by
          simp only [Finset.coe_singleton, Set.mem_singleton_iff]
          exact Subtype.ext hv0)
    have hle : trivialYesVC.graph.vertexCoverNum ≤ 1 :=
      Graph.vertexCoverNum_le_of_mem_VertexCover
        ⟨{⟨0, by simp [trivialYesVC]⟩}, hcov, Finset.card_singleton _⟩
    exact_mod_cast hle
  · simp [trivialYesVC]
  · simp [trivialYesVC]
  · refine ⟨s(⟨0, by simp [trivialYesVC]⟩, ⟨1, by simp [trivialYesVC]⟩), ?_⟩
    rw [SimpleGraph.mem_edgeFinset]
    change trivialYesVC.graph.toSimpleGraph.Adj 0 1
    simp [Graph.toSimpleGraph_adj, trivialYesVC]
  · intro v
    have hle : trivialYesVC.graph.induced.degree v ≤ 2 := by
      have hc : Fintype.card {u // u ∈ trivialYesVC.graph.vertices} ≤ 2 := by
        have hsub : (Finset.univ : Finset {u // u ∈ trivialYesVC.graph.vertices}).card =
            trivialYesVC.graph.vertices.toFinset.card := by
          simp
        rw [← Finset.card_univ, hsub]
        simp [trivialYesVC]
      exact (trivialYesVC.graph.induced.degree_lt_card_verts (v := v)).le.trans hc
    unfold boundedDegreeVC_deg
    omega

private theorem toVertexCover_toIndependentSet_eq {ψ : CNF ℕ} (h3 : ∀ c ∈ ψ, c.length = 3) :
    IndependentSet.toVertexCover (SAT.toIndependentSet ψ) =
      ⟨(SAT.toIndependentSet ψ).graph, 2 * ψ.length⟩ := by
  rw [IndependentSet.toVertexCover, SAT.card_toFinset_vertices_toIndependentSet h3]
  change (⟨(SAT.toIndependentSet ψ).graph,
    if ψ.length ≤ 3 * ψ.length then 3 * ψ.length - ψ.length else 3 * ψ.length + 1⟩ :
      VertexCoverInstance) = _
  simp only [show ψ.length ≤ 3 * ψ.length by omega, ↓reduceIte]
  congr 1; omega

private theorem edgeFinset_nonempty_toIndependentSet {ψ : CNF ℕ} (h3 : ∀ c ∈ ψ, c.length = 3)
    (hlen : 0 < ψ.length) :
    (SAT.toIndependentSet ψ).graph.induced.edgeFinset.Nonempty := by
  have hc0 : ψ[0].length = 3 := h3 _ (List.getElem_mem hlen)
  let o0 : Occurrence ℕ := ⟨0, 0, ψ[0][0]⟩
  let o1 : Occurrence ℕ := ⟨0, 1, ψ[0][1]⟩
  have ho0 : o0 ∈ occurrences ψ := mem_occurrences.mpr ⟨hlen, by dsimp only [o0]; omega, rfl⟩
  have ho1 : o1 ∈ occurrences ψ := mem_occurrences.mpr ⟨hlen, by dsimp only [o1]; omega, rfl⟩
  have hv0 : o0.vertex ∈ (SAT.toIndependentSet ψ).graph.vertices := List.mem_map.mpr ⟨o0, ho0, rfl⟩
  have hv1 : o1.vertex ∈ (SAT.toIndependentSet ψ).graph.vertices := List.mem_map.mpr ⟨o1, ho1, rfl⟩
  refine ⟨s(⟨o0.vertex, hv0⟩, ⟨o1.vertex, hv1⟩), ?_⟩
  rw [SimpleGraph.mem_edgeFinset]
  change (SAT.toIndependentSet ψ).graph.toSimpleGraph.Adj o0.vertex o1.vertex
  rw [SAT.adj_toIndependentSet_iff ho0 ho1]
  exact Or.inl ⟨rfl, by simp [o0, o1]⟩

private theorem toVertexCover_mem_yes_of_exactThreeSAT {ψ : CNF ℕ}
    (hψ : ψ ∈ ExactThreeSAT) (hlen : 0 < ψ.length)
    (hB : ∀ w, varCount ψ w ≤ 3 * (128 ^ 2 * degRedEdgeIncidenceBound)) :
    IndependentSet.toVertexCover (SAT.toIndependentSet ψ) ∈
      (BoundedDegreeGapVertexCover boundedDegreeVC_deg (1 + boundedDegreeVC_gap)).yes := by
  rw [toVertexCover_toIndependentSet_eq hψ.1]
  refine ⟨?_, nodup_vertices_toIndependentSet ψ, by dsimp only; omega,
    edgeFinset_nonempty_toIndependentSet hψ.1 hlen,
    fun v => degree_toIndependentSet_le hψ.1 hB v⟩
  have hα : (ψ.length : ℝ) ≤ (SAT.toIndependentSet ψ).graph.indepNum := by
    exact_mod_cast Graph.le_indepNum_iff.mpr ((SAT.toIndependentSet_mem_iff ψ).mpr hψ.2)
  have hle := Graph.indepNum_le_card (SAT.toIndependentSet ψ).graph
  rw [SAT.card_toFinset_vertices_toIndependentSet hψ.1] at hle
  simp only [GapVertexCover, PromiseProblem.mem_yes_gapMin,
    Graph.vertexCoverNum_eq_card_sub_indepNum, SAT.card_toFinset_vertices_toIndependentSet hψ.1]
  rw [Nat.cast_sub hle]
  push_cast; linarith

private theorem toVertexCover_mem_no_of_exactThreeSAT {ψ : CNF ℕ}
    (h3 : ∀ c ∈ ψ, c.length = 3) (hunsat : degRedGap / (128 ^ 2 * 12 : ℕ) ≤ ψ.unsatVal)
    (hlen : 0 < ψ.length)
    (hB : ∀ w, varCount ψ w ≤ 3 * (128 ^ 2 * degRedEdgeIncidenceBound)) :
    IndependentSet.toVertexCover (SAT.toIndependentSet ψ) ∈
      (BoundedDegreeGapVertexCover boundedDegreeVC_deg (1 + boundedDegreeVC_gap)).no := by
  rw [toVertexCover_toIndependentSet_eq h3]
  refine ⟨?_, nodup_vertices_toIndependentSet ψ, by dsimp only; omega,
    edgeFinset_nonempty_toIndependentSet h3 hlen,
    fun v => degree_toIndependentSet_le h3 hB v⟩
  have hα := SAT.indepNum_toIndependentSet_le ψ
  have hle := Graph.indepNum_le_card (SAT.toIndependentSet ψ).graph
  rw [SAT.card_toFinset_vertices_toIndependentSet h3] at hle
  have hmR : (0 : ℝ) < ψ.length := Nat.cast_pos.mpr hlen
  simp only [GapVertexCover, PromiseProblem.mem_no_gapMin,
    Graph.vertexCoverNum_eq_card_sub_indepNum, SAT.card_toFinset_vertices_toIndependentSet h3,
    boundedDegreeVC_gap]
  rw [Nat.cast_sub hle]
  push_cast
  constructor
  · have h1 : degRedGap / (2 * (128 ^ 2 * 12 : ℕ) : ℝ) * (2 * (ψ.length : ℝ)) =
        degRedGap / ((128 ^ 2 * 12 : ℕ) : ℝ) * (ψ.length : ℝ) := by ring
    nlinarith
  · have hpos := degRedGap_pos
    nlinarith [div_pos hpos (by positivity : (0 : ℝ) < 2 * (128 ^ 2 * 12 : ℕ))]

/-- **Main reduction**: `SAT` reduces in polynomial time to
`BoundedDegreeGapVertexCover boundedDegreeVC_deg (1 + boundedDegreeVC_gap)`. -/
theorem polyTimeReducible_SAT_boundedDegreeGapVertexCover :
    PromiseProblem.PolyTimeReducible encCNF encVertexCoverInstance
      (PromiseProblem.ofSet SAT)
      (BoundedDegreeGapVertexCover boundedDegreeVC_deg (1 + boundedDegreeVC_gap)) := by
  refine ⟨satToBoundedDegreeVC, computableInPolyTime_satToBoundedDegreeVC, ?_, ?_⟩
  · -- Completeness (`φ ∈ SAT`)
    intro φ hφ
    have hφ_sat : φ.Satisfiable := hφ
    let g2 := degRedGapGraph φ
    let φ_cnf := Cslib.PCP.Encoded.Graph.toCNF selAlphaBits selAlphaPairs g2
    let φ_3 := toThreeSAT φ_cnf
    have hψ_yes : satToBoundedE3SAT φ ∈ ExactThreeSAT := by
      have h3_sat : φ_3 ∈ ThreeSAT := by
        rw [mem_ThreeSAT_toThreeSAT_iff]
        exact Cslib.PCP.Encoded.Graph.satisfiable_toCNF selAlphaBits selAlphaPairs
          ((satisfiable_degRedGapGraph_iff φ).mpr hφ_sat)
      have hne_empty : φ_3.any List.isEmpty = false := by
        rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
        rintro ⟨c, hc, hce⟩
        obtain ⟨σ, hσ⟩ := h3_sat.2
        simpa [List.isEmpty_iff.mp hce] using (CNF.eval_eq_true_iff σ φ_3).mp hσ c hc
      change GapExactThreeSAT.reduce φ_3 ∈ ExactThreeSAT
      rw [GapExactThreeSAT.reduce, hne_empty]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (mem_ExactThreeSAT_toExactThreeSAT_iff φ_3).mpr h3_sat
    have hB_var :
        ∀ w, varCount (satToBoundedE3SAT φ) w ≤ 3 * (128 ^ 2 * degRedEdgeIncidenceBound) := by
      have hB2 : 2 ≤ 128 ^ 2 * degRedEdgeIncidenceBound := by
        unfold degRedEdgeIncidenceBound
        omega
      exact varCount_gapExactThreeSAT_reduce_le φ_3 hB2
        (varCount_toThreeSAT_le φ_cnf hB2 fun v => by
          rw [← length_selAlphaPairs]
          exact (varCount_toCNF_le selAlphaBits selAlphaPairs g2 v).trans
            (Nat.mul_le_mul_left _ (incidence_degRedGapGraph_le φ v.unpair.1)))
    unfold satToBoundedDegreeVC
    dsimp only
    split_ifs with hemp
    · exact trivialYesVC_mem_yes _
    · have hlen_pos : 0 < (satToBoundedE3SAT φ).length :=
        List.length_pos_iff_ne_nil.mpr (fun hnil => hemp (by simp [hnil]))
      exact toVertexCover_mem_yes_of_exactThreeSAT hψ_yes hlen_pos hB_var
  · -- Soundness (`φ ∉ SAT`)
    intro φ hφ
    have hφ_unsat : ¬ φ.Satisfiable := hφ
    let g2 := degRedGapGraph φ
    let φ_cnf := Cslib.PCP.Encoded.Graph.toCNF selAlphaBits selAlphaPairs g2
    let φ_3 := toThreeSAT φ_cnf
    have hunsat_g2 : degRedGap ≤ (g2.toGraph id).unsatVal :=
      degRedGap_le_unsatVal_degRedGapGraph φ hφ_unsat
    have hunsat_3 : degRedGap / (128 ^ 2 * 12 : ℕ) ≤ φ_3.unsatVal := by
      have hdiv := Cslib.PCP.Encoded.Graph.div_le_unsatVal_toThreeSAT_toCNF
        selAlphaBits selAlphaPairs mem_selAlphaPairs g2
      have hK : selAlphaPairs.length * max 1 (2 * 7 - 2) = 128 ^ 2 * 12 := by
        rw [length_selAlphaPairs]; norm_num
      rw [hK] at hdiv
      exact (div_le_div_of_nonneg_right hunsat_g2 (by positivity)).trans hdiv
    have hψ_3 : ∀ c ∈ satToBoundedE3SAT φ, c.length = 3 := by
      change ∀ c ∈ GapExactThreeSAT.reduce φ_3, c.length = 3
      unfold GapExactThreeSAT.reduce
      split_ifs with he
      · simp [GapExactThreeSAT.contradiction]
      · intro c hc
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        have hd_ne : d ≠ [] := fun hnil => by
          have : φ_3.any List.isEmpty = true := List.any_eq_true.mpr ⟨d, hd, by simp [hnil]⟩
          simp [this] at he
        have hd3 : d.length ≤ 3 := by
          obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
          simpa using CNF.length_le_three_of_mem_to3CNF hd'
        exact ExactThreeSAT.length_padClause hd_ne hd3
    have hunsat_ψ : degRedGap / (128 ^ 2 * 12 : ℕ) ≤ (satToBoundedE3SAT φ).unsatVal := by
      change degRedGap / (128 ^ 2 * 12 : ℕ) ≤ (GapExactThreeSAT.reduce φ_3).unsatVal
      unfold GapExactThreeSAT.reduce
      split_ifs
      · rw [GapExactThreeSAT.unsatVal_contradiction]
        have hlt := degRedGap_lt_one
        have hpos := degRedGap_pos
        have hden : (2 : ℝ) ≤ (128 ^ 2 * 12 : ℕ) := by norm_num
        calc degRedGap / ((128 ^ 2 * 12 : ℕ) : ℝ)
            ≤ 1 / ((128 ^ 2 * 12 : ℕ) : ℝ) := div_le_div_of_nonneg_right hlt.le (by positivity)
          _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hden
      · rw [GapExactThreeSAT.unsatVal_toExactThreeSAT]
        exact hunsat_3
    have hunsat_pos : 0 < (satToBoundedE3SAT φ).unsatVal :=
      lt_of_lt_of_le (div_pos degRedGap_pos (by positivity)) hunsat_ψ
    have hlen_pos : 0 < (satToBoundedE3SAT φ).length := CNF.length_pos_of_unsatVal_pos hunsat_pos
    have hne_empty : (satToBoundedE3SAT φ).isEmpty = false := by
      cases h : satToBoundedE3SAT φ with
      | nil => simp [h] at hlen_pos
      | cons _ _ => rfl
    have hB_var :
        ∀ w, varCount (satToBoundedE3SAT φ) w ≤ 3 * (128 ^ 2 * degRedEdgeIncidenceBound) := by
      have hB2 : 2 ≤ 128 ^ 2 * degRedEdgeIncidenceBound := by
        unfold degRedEdgeIncidenceBound
        omega
      exact varCount_gapExactThreeSAT_reduce_le φ_3 hB2
        (varCount_toThreeSAT_le φ_cnf hB2 fun v => by
          rw [← length_selAlphaPairs]
          exact (varCount_toCNF_le selAlphaBits selAlphaPairs g2 v).trans
            (Nat.mul_le_mul_left _ (incidence_degRedGapGraph_le φ v.unpair.1)))
    unfold satToBoundedDegreeVC
    dsimp only
    rw [hne_empty]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact toVertexCover_mem_no_of_exactThreeSAT hψ_3 hunsat_ψ hlen_pos hB_var

/-- Approximating Minimum Vertex Cover on bounded-degree graphs within factor
`1 + boundedDegreeVC_gap` is `NP`-hard. -/
theorem boundedDegreeGapVertexCover_npHard :
    PromiseProblem.NPHard encVertexCoverInstance
      (BoundedDegreeGapVertexCover boundedDegreeVC_deg (1 + boundedDegreeVC_gap)) :=
  PromiseProblem.npHard_of_polyTimeReducible_SAT polyTimeReducible_SAT_boundedDegreeGapVertexCover

/-- Existential summary of constant-degree Vertex Cover `NP`-hardness. -/
theorem exists_boundedDegree_gapVertexCover_npHard :
    ∃ (d : ℕ) (δ : ℝ), 1 ≤ d ∧ 0 < δ ∧
      PromiseProblem.NPHard encVertexCoverInstance (BoundedDegreeGapVertexCover d (1 + δ)) :=
  ⟨boundedDegreeVC_deg, boundedDegreeVC_gap, one_le_boundedDegreeVC_deg,
    boundedDegreeVC_gap_pos, boundedDegreeGapVertexCover_npHard⟩

end DegreeReducedGapGraph

end CslibFrontier.Computability.PCP.Approximation
