/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Unweighted maximum `k`-cut and maximum `k`-colorable subgraph

For `k : ℕ`, `SimpleMaxKCut k` is the set of `SimpleMaxCutInstance` values `(G, K)` whose induced
simple graph `G.induced` admits a `k`-partition `c : {v // v ∈ G.vertices} → Fin k` cutting at
least `K` undirected edges, or equivalently a `k`-colorable spanning subgraph with at least `K`
edges
[Garey and Johnson, ].

At `k = 2`, `SimpleMaxKCut 2` coincides with `SimpleMaxCut` (`SimpleMaxKCut_two_eq_SimpleMaxCut`).
For every `k : ℕ`, `SimpleMaxKCut k` belongs to `NP` (`SimpleMaxKCut.mem_NP`). For `k ≥ 1`, joining
`G` completely to an independent set of `|E(G)| + 1` fresh vertices shifts the maximum
`(k + 1)`-cut by `|V(G)| * (|E(G)| + 1)` (`liftSimpleMaxKCut_mem_iff`), yielding a polynomial-time
many-one reduction from `SimpleMaxKCut k` to `SimpleMaxKCut (k + 1)` and `NP`-completeness of
`SimpleMaxKCut k` for all `k ≥ 2` (`SimpleMaxKCut_npComplete`).

## Main definitions

* `Cslib.Complexity.SimpleMaxKCut.cutEdges`: bichromatic edges of a finite simple graph under a
  vertex coloring map.
* `Cslib.Complexity.SimpleMaxKCut`: instances `(G, K)` admitting a `k`-cut of size at least `K`.
* `Cslib.Complexity.joinIndepGraph`, `Cslib.Complexity.liftSimpleMaxKCut`: complete join with
  `|G.edges| + 1` fresh independent vertices lifting `SimpleMaxKCut k` to `SimpleMaxKCut (k + 1)`.

## Main results

* `Cslib.Complexity.mem_SimpleMaxKCut_iff_exists_colorable_subgraph`: equivalence with the
  existence of a `k`-colorable spanning subgraph with at least `K` edges.
* `Cslib.Complexity.SimpleMaxKCut_two_eq_SimpleMaxCut`: `SimpleMaxKCut 2 = SimpleMaxCut`.
* `Cslib.Complexity.SimpleMaxKCut.mem_NP`: `SimpleMaxKCut k ∈ NP encSimpleMaxCut` for all `k : ℕ`.
* `Cslib.Complexity.liftSimpleMaxKCut_mem_iff`,
  `Cslib.Complexity.polyTimeReducible_SimpleMaxKCut_succ`: correctness and polynomial-time
  reducibility of color lifting `k → k + 1` for `k ≥ 1`.
* `Cslib.Complexity.SimpleMaxKCut_npHard`, `Cslib.Complexity.SimpleMaxKCut_npComplete`:
  `SimpleMaxKCut k` is `NP`-complete for all `k ≥ 2`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

namespace SimpleMaxKCut

/-- The undirected edges of `G` whose endpoints receive distinct labels under `c`. -/
def cutEdges {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e =>
    Sym2.lift (β := Bool) ⟨fun u v => decide (c u ≠ c v), fun _ _ => decide_eq_decide.2 ne_comm⟩ e

@[simp]
theorem mem_cutEdges {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] {c : V → α} {u v : V} :
    s(u, v) ∈ cutEdges G c ↔ G.Adj u v ∧ c u ≠ c v := by
  simp [cutEdges, SimpleGraph.mem_edgeFinset]

end SimpleMaxKCut

/-- **Unweighted maximum `k`-cut** (equivalently, **maximum `k`-colorable subgraph**): instances
`(G, K)` whose induced simple graph admits a `k`-partition cutting at least `K` edges. -/
@[expose] def SimpleMaxKCut (k : ℕ) : Set SimpleMaxCutInstance :=
  {x | ∃ c : {v // v ∈ x.graph.vertices} → Fin k,
    x.bound ≤ (SimpleMaxKCut.cutEdges x.graph.induced c).card}

/-- Membership in `SimpleMaxKCut k` is equivalent to the existence of a `k`-colorable spanning
subgraph of `x.graph.induced` with at least `x.bound` edges. -/
theorem mem_SimpleMaxKCut_iff_exists_colorable_subgraph {k : ℕ} {x : SimpleMaxCutInstance} :
    x ∈ SimpleMaxKCut k ↔
      ∃ (H : SimpleGraph {v // v ∈ x.graph.vertices}) (_ : Fintype H.edgeSet),
        H ≤ x.graph.induced ∧ H.Colorable k ∧ x.bound ≤ H.edgeFinset.card := by
  constructor
  · rintro ⟨c, hc⟩
    let H : SimpleGraph {v // v ∈ x.graph.vertices} :=
      { Adj := fun u v => x.graph.induced.Adj u v ∧ c u ≠ c v
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun u h => x.graph.induced.loopless.irrefl u h.1⟩ }
    let _ : DecidableRel H.Adj :=
      fun u v => inferInstanceAs (Decidable (x.graph.induced.Adj u v ∧ c u ≠ c v))
    refine ⟨H, inferInstance, fun _ _ h => h.1,
      ⟨SimpleGraph.Coloring.mk c fun h => h.2⟩, hc.trans ?_⟩
    have heq : H.edgeFinset = SimpleMaxKCut.cutEdges x.graph.induced c := by
      ext e
      induction e using Sym2.ind with
      | _ u v => simp [H, SimpleGraph.mem_edgeFinset]
    rw [heq]
  · rintro ⟨H, _, hle, ⟨C⟩, hbound⟩
    refine ⟨C, hbound.trans (Finset.card_le_card fun e he => ?_)⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      exact SimpleMaxKCut.mem_cutEdges.2 ⟨hle he, C.valid he⟩

/-! ### Equivalence with `SimpleMaxCut` at `k = 2` -/

private theorem card_interedges_eq_card_cutEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.interedges S Sᶜ).card =
      (SimpleMaxKCut.cutEdges G (fun u => if u ∈ S then (0 : Fin 2) else 1)).card := by
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_)
    (fun e he => ?_)
  · obtain ⟨hp1, hp2, hadj⟩ := (G.mem_interedges_iff).1 hp
    rw [SimpleMaxKCut.mem_cutEdges]
    exact ⟨hadj, by simp [hp1, Finset.mem_compl.1 hp2]⟩
  · obtain ⟨h1S, h1C, _⟩ := (G.mem_interedges_iff).1 hp₁
    obtain ⟨_, h2C, _⟩ := (G.mem_interedges_iff).1 hp₂
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact False.elim ((Finset.mem_compl.1 h2C) (h1 ▸ h1S))
  · induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hadj, hne⟩ := SimpleMaxKCut.mem_cutEdges.1 he
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · simp [ha, hb] at hne
      · exact ⟨(a, b), (G.mem_interedges_iff).2 ⟨ha, Finset.mem_compl.2 hb, hadj⟩, rfl⟩
      · exact ⟨(b, a),
          (G.mem_interedges_iff).2 ⟨hb, Finset.mem_compl.2 ha, hadj.symm⟩, Sym2.eq_swap⟩
      · simp [ha, hb] at hne

/-- At `k = 2`, `SimpleMaxKCut 2` is identical to `SimpleMaxCut`. -/
theorem SimpleMaxKCut_two_eq_SimpleMaxCut : SimpleMaxKCut 2 = SimpleMaxCut := by
  ext x
  simp only [SimpleMaxKCut, SimpleMaxCut, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc⟩
    let S : Finset {v // v ∈ x.graph.vertices} := Finset.univ.filter fun u => c u = 0
    have hc_eq : (fun u : {v // v ∈ x.graph.vertices} => if u ∈ S then (0 : Fin 2) else 1) = c := by
      funext u
      have hu : (c u).1 < 2 := (c u).2
      by_cases h0 : c u = 0
      · simp [S, h0]
      · have h1 : c u = 1 := Fin.ext (by
          have : (c u).1 ≠ 0 := fun h => h0 (Fin.ext h)
          omega)
        simp [S, h1]
    refine ⟨S, ?_⟩
    rw [card_interedges_eq_card_cutEdges, hc_eq]
    exact hc
  · rintro ⟨S, hS⟩
    refine ⟨fun u => if u ∈ S then 0 else 1, ?_⟩
    rwa [← card_interedges_eq_card_cutEdges]

/-! ### Membership in `NP` -/

namespace SimpleMaxKCut

/-- Ordered pairs `(u, v)` of distinct declared vertices with `u < v`, `G.adjBool u v`, and
`f u ≠ f v`. -/
private def cutPairs (G : Graph) (f : ℕ → ℕ) : List (ℕ × ℕ) :=
  (G.distinctVertices.flatMap fun u => G.distinctVertices.map fun v => (u, v)).filter
    fun p => decide (p.1 < p.2) && G.adjBool p.1 p.2 && decide (f p.1 ≠ f p.2)

private theorem length_cutPairs_eq_card_cutEdges (G : Graph) (f : ℕ → ℕ) :
    (cutPairs G f).length =
      (cutEdges G.induced (fun u : {v // v ∈ G.vertices} => f u.1)).card := by
  have hnd : (cutPairs G f).Nodup :=
    (G.nodup_distinctVertices.product G.nodup_distinctVertices).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij
    (fun p hp =>
      have hp' := List.mem_filter.1 (List.mem_toFinset.1 hp)
      have hprod := List.mem_flatMap.1 hp'.1
      s(⟨p.1, Graph.mem_distinctVertices.1
          (by obtain ⟨u, hu, hv⟩ := hprod
              obtain ⟨v, _, hEq⟩ := List.mem_map.1 hv
              exact (Prod.mk.inj hEq).1 ▸ hu)⟩,
        ⟨p.2, Graph.mem_distinctVertices.1
          (by obtain ⟨u, _, hv⟩ := hprod
              obtain ⟨v, hv', hEq⟩ := List.mem_map.1 hv
              exact (Prod.mk.inj hEq).2 ▸ hv')⟩))
    (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun e he => ?_)
  · have hp' := List.mem_filter.1 (List.mem_toFinset.1 hp)
    simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hp'
    rcases hp'.2 with ⟨⟨_, hadj⟩, hne⟩
    exact mem_cutEdges.2 ⟨Graph.induced_adj.2 hadj, hne⟩
  · have h1 := (List.mem_filter.1 (List.mem_toFinset.1 hp₁)).2
    have h2 := (List.mem_filter.1 (List.mem_toFinset.1 hp₂)).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    rcases Sym2.eq_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)
    · have ha' : p₁.1 = p₂.2 := congrArg Subtype.val ha
      have hb' : p₁.2 = p₂.1 := congrArg Subtype.val hb
      omega
  · induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hadj, hne⟩ := mem_cutEdges.1 he
      have huv_ne : u.1 ≠ v.1 := fun h => G.induced.ne_of_adj hadj (Subtype.ext h)
      rcases lt_or_gt_of_ne huv_ne with hlt | hgt
      · refine ⟨(u.1, v.1), List.mem_toFinset.2 (List.mem_filter.2 ⟨?_, ?_⟩), rfl⟩
        · exact List.mem_flatMap.2 ⟨u.1, Graph.mem_distinctVertices.2 u.2,
            List.mem_map.2 ⟨v.1, Graph.mem_distinctVertices.2 v.2, rfl⟩⟩
        · simp [hlt, Graph.induced_adj.1 hadj, hne]
      · refine ⟨(v.1, u.1), List.mem_toFinset.2 (List.mem_filter.2 ⟨?_, ?_⟩), Sym2.eq_swap⟩
        · exact List.mem_flatMap.2 ⟨v.1, Graph.mem_distinctVertices.2 v.2,
            List.mem_map.2 ⟨u.1, Graph.mem_distinctVertices.2 u.2, rfl⟩⟩
        · simp [hgt, (Graph.induced_adj.1 hadj).symm, hne.symm]

private def check (k : ℕ) (x : SimpleMaxCutInstance × List ℕ) : Bool :=
  (x.1.graph.vertices.all fun u => decide (colorOf x.1.graph x.2 u < k)) &&
    decide (x.1.bound ≤ (cutPairs x.1.graph (colorOf x.1.graph x.2)).length)

private theorem computableInPolyTime_check (k : ℕ) :
    ComputableInPolyTime (check k) (encPair encSimpleMaxCut (encList encNat)) encBool := by
  unfold check cutPairs
  fun_prop

/-- For every `k : ℕ`, `SimpleMaxKCut k` belongs to `NP`. -/
theorem mem_NP (k : ℕ) : SimpleMaxKCut k ∈ NP encSimpleMaxCut := by
  refine mem_NP_of_colorOf SimpleMaxCutInstance.graph (computableInPolyTime_check k)
    (fun ⟨G, b⟩ => (encSimpleMaxCut_apply ⟨G, b⟩).symm ▸
      G.length_vertices_le_encGraph.trans (length_le_encPair_left _ _ (G, b)))
    (fun ⟨G, b⟩ cs h => ?_) (fun ⟨G, b⟩ h => ?_)
  · simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      length_cutPairs_eq_card_cutEdges] at h
    refine ⟨fun u => ⟨colorOf G cs u.1, h.1 u.1 u.2⟩, h.2.trans ?_⟩
    exact Finset.card_le_card fun e he => by
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨hadj, hne⟩ := mem_cutEdges.1 he
        exact mem_cutEdges.2 ⟨hadj, fun hEq => hne (congrArg Fin.val hEq)⟩
  · obtain ⟨c, hc⟩ := h
    let g : ℕ → ℕ := fun v =>
      if k ≤ G.vertices.length then
        if hv : v ∈ G.vertices then (c ⟨v, hv⟩).1 else 0
      else G.vertices.idxOf v
    refine ⟨g, fun v hv => ?_, ?_⟩
    · dsimp only [g]
      split_ifs with hkle
      · exact (c ⟨v, hv⟩).2.le.trans hkle
      · exact (List.idxOf_lt_length_iff.2 hv).le
    · simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        length_cutPairs_eq_card_cutEdges]
      refine ⟨fun u hu => ?_, hc.trans (Finset.card_le_card fun e he => ?_)⟩
      · rw [colorOf_map hu]
        dsimp only [g]
        split_ifs with hkle
        · exact (c ⟨u, hu⟩).2
        · exact (List.idxOf_lt_length_iff.2 hu).trans (Nat.lt_of_not_le hkle)
      · induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨hadj, hne⟩ := mem_cutEdges.1 he
          rw [mem_cutEdges, colorOf_map u.2, colorOf_map v.2]
          refine ⟨hadj, ?_⟩
          dsimp only [g]
          by_cases hkle : k ≤ G.vertices.length
          · simp only [hkle, ↓reduceIte, u.2, v.2, ↓reduceDIte]
            exact fun hEq => hne (Fin.ext hEq)
          · simp only [hkle, ↓reduceIte]
            intro hidx
            exact G.induced.ne_of_adj hadj (Subtype.ext ((List.idxOf_inj u.2).1 hidx))

end SimpleMaxKCut

/-! ### Inductive color lifting (`k → k + 1`) via independent-set joins -/

/-- Complete join of `G` (rescaled to even vertex labels `2 * u`) with an independent set of
`G.edges.length + 1` odd vertices `2 * j + 1`. -/
def joinIndepGraph (G : Graph) : Graph where
  vertices := G.distinctVertices.map (2 * ·) ++
    (List.range (G.edges.length + 1)).map (fun j => 2 * j + 1)
  edges := G.edges.map (fun e => (2 * e.1, 2 * e.2)) ++
    G.distinctVertices.flatMap fun u =>
      (List.range (G.edges.length + 1)).map fun j => (2 * u, 2 * j + 1)

/-- Reduction from `SimpleMaxKCut k` to `SimpleMaxKCut (k + 1)` adding `|V(G)| * (|G.edges| + 1)`
to the cut threshold. -/
def liftSimpleMaxKCut (x : SimpleMaxCutInstance) : SimpleMaxCutInstance where
  graph := joinIndepGraph x.graph
  bound := x.bound + x.graph.distinctVertices.length * (x.graph.edges.length + 1)

@[fun_prop]
theorem computableInPolyTime_joinIndepGraph :
    ComputableInPolyTime joinIndepGraph encGraph encGraph := by
  unfold joinIndepGraph
  fun_prop

@[fun_prop]
theorem computableInPolyTime_liftSimpleMaxKCut :
    ComputableInPolyTime liftSimpleMaxKCut encSimpleMaxCut encSimpleMaxCut := by
  unfold liftSimpleMaxKCut
  fun_prop

namespace SimpleMaxKCut

private theorem card_edgeFinset_induced_le (G : Graph) :
    G.induced.edgeFinset.card ≤ G.edges.length := by
  let f : Sym2 {v // v ∈ G.vertices} → Sym2 ℕ := Sym2.map Subtype.val
  have hinj : Function.Injective f := Sym2.map.injective Subtype.val_injective
  have hsub : G.induced.edgeFinset.image f ⊆
      G.edges.toFinset.image (fun p : ℕ × ℕ => s(p.1, p.2)) := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he
    induction e₀ using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Graph.induced_adj,
        Graph.toSimpleGraph_adj] at he₀
      rcases he₀.2 with huv | hvu
      · exact Finset.mem_image.2 ⟨(u.1, v.1), List.mem_toFinset.2 huv, rfl⟩
      · exact Finset.mem_image.2 ⟨(v.1, u.1), List.mem_toFinset.2 hvu, Sym2.eq_swap⟩
  calc G.induced.edgeFinset.card
      = (G.induced.edgeFinset.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (G.edges.toFinset.image (fun p : ℕ × ℕ => s(p.1, p.2))).card := Finset.card_le_card hsub
    _ ≤ G.edges.toFinset.card := Finset.card_image_le
    _ ≤ G.edges.length := G.edges.toFinset_card_le

private theorem mem_joinIndepGraph_vertices {G : Graph} {w : ℕ} :
    w ∈ (joinIndepGraph G).vertices ↔
      (w % 2 = 0 ∧ w / 2 ∈ G.vertices) ∨ (w % 2 = 1 ∧ w / 2 < G.edges.length + 1) := by
  simp only [joinIndepGraph, List.mem_append, List.mem_map, Graph.mem_distinctVertices,
    List.mem_range]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl ⟨by omega, by simpa using hu⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨heven, hu⟩ | ⟨hodd, hj⟩)
    · exact Or.inl ⟨w / 2, hu, by omega⟩
    · exact Or.inr ⟨w / 2, hj, by omega⟩

private def joinVertexEquiv (G : Graph) :
    {v // v ∈ G.vertices} ⊕ Fin (G.edges.length + 1) ≃
      {w // w ∈ (joinIndepGraph G).vertices} where
  toFun
    | Sum.inl u => ⟨2 * u.1, mem_joinIndepGraph_vertices.2 (Or.inl ⟨by omega, by simpa using u.2⟩)⟩
    | Sum.inr j => ⟨2 * j.1 + 1, mem_joinIndepGraph_vertices.2 (Or.inr ⟨by omega, by omega⟩)⟩
  invFun w :=
    if h : w.1 % 2 = 0 then
      Sum.inl ⟨w.1 / 2, by
        rcases mem_joinIndepGraph_vertices.1 w.2 with ⟨_, hu⟩ | ⟨ho, _⟩
        · exact hu
        · omega⟩
    else
      Sum.inr ⟨w.1 / 2, by
        rcases mem_joinIndepGraph_vertices.1 w.2 with ⟨he, _⟩ | ⟨_, hj⟩
        · exact absurd he h
        · exact hj⟩
  left_inv
    | Sum.inl u => by
      have h0 : 2 * u.1 % 2 = 0 := by omega
      simp only [h0, ↓reduceDIte]
      exact congrArg Sum.inl (Subtype.ext (by dsimp; omega))
    | Sum.inr j => by
      have h1 : ¬ ((2 * j.1 + 1) % 2 = 0) := by omega
      simp only [h1, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv w := by
    by_cases h : w.1 % 2 = 0
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext (by dsimp; omega)
    · rcases mem_joinIndepGraph_vertices.1 w.2 with ⟨he, _⟩ | ⟨ho, _⟩
      · exact absurd he h
      · simp only [h, ↓reduceDIte]
        exact Subtype.ext (by dsimp; omega)

private theorem joinIndepGraph_adj_iff (G : Graph)
    (a b : {v // v ∈ G.vertices} ⊕ Fin (G.edges.length + 1)) :
    (joinIndepGraph G).induced.Adj (joinVertexEquiv G a) (joinVertexEquiv G b) ↔
      match a, b with
      | Sum.inl u, Sum.inl v => G.induced.Adj u v
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True
      | Sum.inr _, Sum.inr _ => False := by
  rcases a with u | i <;> rcases b with v | j
  · change (joinIndepGraph G).toSimpleGraph.Adj (2 * u.1) (2 * v.1) ↔ G.induced.Adj u v
    rw [Graph.toSimpleGraph_adj, Graph.induced_adj, Graph.toSimpleGraph_adj]
    simp only [joinIndepGraph, List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_flatMap,
      Graph.mem_distinctVertices, List.mem_range]
    constructor
    · rintro ⟨hne, (⟨e, he, he1, he2⟩ | ⟨w, _, k, _, _, hk⟩) |
        (⟨e, he, he1, he2⟩ | ⟨w, _, k, _, _, hk⟩)⟩
      · exact ⟨by omega, Or.inl (by
          have h1 : e.1 = u.1 := by omega
          have h2 : e.2 = v.1 := by omega
          rwa [← Prod.eta e, h1, h2] at he)⟩
      · omega
      · exact ⟨by omega, Or.inr (by
          have h1 : e.1 = v.1 := by omega
          have h2 : e.2 = u.1 := by omega
          rwa [← Prod.eta e, h1, h2] at he)⟩
      · omega
    · rintro ⟨hne, huv | hvu⟩
      · exact ⟨by omega, Or.inl (Or.inl ⟨(u.1, v.1), huv, rfl, rfl⟩)⟩
      · exact ⟨by omega, Or.inr (Or.inl ⟨(v.1, u.1), hvu, rfl, rfl⟩)⟩
  · change (joinIndepGraph G).toSimpleGraph.Adj (2 * u.1) (2 * j.1 + 1) ↔ True
    rw [Graph.toSimpleGraph_adj]
    simp only [joinIndepGraph, List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_flatMap,
      Graph.mem_distinctVertices, List.mem_range, iff_true]
    exact ⟨by omega, Or.inl (Or.inr ⟨u.1, u.2, j.1, j.2, rfl, rfl⟩)⟩
  · change (joinIndepGraph G).toSimpleGraph.Adj (2 * i.1 + 1) (2 * v.1) ↔ True
    rw [Graph.toSimpleGraph_adj]
    simp only [joinIndepGraph, List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_flatMap,
      Graph.mem_distinctVertices, List.mem_range, iff_true]
    exact ⟨by omega, Or.inr (Or.inr ⟨v.1, v.2, i.1, i.2, rfl, rfl⟩)⟩
  · change (joinIndepGraph G).toSimpleGraph.Adj (2 * i.1 + 1) (2 * j.1 + 1) ↔ False
    rw [Graph.toSimpleGraph_adj]
    simp only [joinIndepGraph, List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_flatMap,
      Graph.mem_distinctVertices, List.mem_range, iff_false, not_and]
    intro _ h
    rcases h with (⟨e, _, he1, _⟩ | ⟨w, _, _, _, hw, _⟩) |
      (⟨e, _, he1, _⟩ | ⟨w, _, _, _, hw, _⟩) <;> omega

private theorem card_cutEdges_joinIndepGraph (G : Graph) {r : ℕ}
    (c : {w // w ∈ (joinIndepGraph G).vertices} → Fin r) :
    (cutEdges (joinIndepGraph G).induced c).card =
      (cutEdges G.induced (fun u => c (joinVertexEquiv G (Sum.inl u)))).card +
        ((Finset.univ : Finset ({v // v ∈ G.vertices} × Fin (G.edges.length + 1))).filter
          fun p => c (joinVertexEquiv G (Sum.inl p.1)) ≠
            c (joinVertexEquiv G (Sum.inr p.2))).card := by
  let eV := joinVertexEquiv G
  let cL := fun u : {v // v ∈ G.vertices} => c (eV (Sum.inl u))
  let cR := fun j : Fin (G.edges.length + 1) => c (eV (Sum.inr j))
  let E₁ : Finset (Sym2 {w // w ∈ (joinIndepGraph G).vertices}) :=
    (cutEdges G.induced cL).map ⟨Sym2.map (fun u => eV (Sum.inl u)),
      Sym2.map.injective (eV.injective.comp Sum.inl_injective)⟩
  let E₂ : Finset (Sym2 {w // w ∈ (joinIndepGraph G).vertices}) :=
    ((Finset.univ : Finset ({v // v ∈ G.vertices} × Fin (G.edges.length + 1))).filter
      fun p => cL p.1 ≠ cR p.2).map
      ⟨fun p => s(eV (Sum.inl p.1), eV (Sum.inr p.2)), fun p₁ p₂ h => by
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl_injective (eV.injective h1))
            (Sum.inr_injective (eV.injective h2))
        · exact False.elim (Sum.inl_ne_inr (eV.injective h1))⟩
  have hdisj : Disjoint E₁ E₂ := by
    refine Finset.disjoint_left.2 fun e he₁ he₂ => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 he₁
    obtain ⟨p, _, hp⟩ := Finset.mem_map.1 he₂
    induction a using Sym2.ind with
    | _ u v =>
      rcases Sym2.eq_iff.1 hp with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        exact Sum.inl_ne_inr (eV.injective h2).symm
  have hunion : cutEdges (joinIndepGraph G).induced c = E₁ ∪ E₂ := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨a, rfl⟩ := eV.surjective x
      obtain ⟨b, rfl⟩ := eV.surjective y
      rw [mem_cutEdges, joinIndepGraph_adj_iff, Finset.mem_union]
      rcases a with u | i <;> rcases b with v | j
      · constructor
        · intro h
          refine Or.inl (Finset.mem_map.2 ⟨s(u, v), mem_cutEdges.2 h, rfl⟩)
        · rintro (h₁ | h₂)
          · obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_map.1 h₁
            induction e₀ using Sym2.ind with
            | _ u' v' =>
              rcases Sym2.eq_iff.1 hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · obtain rfl := Sum.inl_injective (eV.injective h1)
                obtain rfl := Sum.inl_injective (eV.injective h2)
                exact mem_cutEdges.1 he₀
              · obtain rfl := Sum.inl_injective (eV.injective h1)
                obtain rfl := Sum.inl_injective (eV.injective h2)
                obtain ⟨ha, hc⟩ := mem_cutEdges.1 he₀
                exact ⟨ha.symm, hc.symm⟩
          · obtain ⟨p, _, hEq⟩ := Finset.mem_map.1 h₂
            rcases Sym2.eq_iff.1 hEq with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
              exact False.elim (Sum.inl_ne_inr (eV.injective h2).symm)
      · constructor
        · rintro ⟨-, hne⟩
          exact Or.inr (Finset.mem_map.2
            ⟨(u, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, rfl⟩)
        · rintro (h₁ | h₂)
          · obtain ⟨e₀, _, hEq⟩ := Finset.mem_map.1 h₁
            induction e₀ using Sym2.ind with
            | _ u' v' =>
              rcases Sym2.eq_iff.1 hEq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact False.elim (Sum.inl_ne_inr (eV.injective h2))
              · exact False.elim (Sum.inl_ne_inr (eV.injective h1))
          · obtain ⟨p, hp, hEq⟩ := Finset.mem_map.1 h₂
            rcases Sym2.eq_iff.1 hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · obtain rfl := Sum.inl_injective (eV.injective h1)
              obtain rfl := Sum.inr_injective (eV.injective h2)
              exact ⟨trivial, (Finset.mem_filter.1 hp).2⟩
            · exact False.elim (Sum.inl_ne_inr (eV.injective h1))
      · constructor
        · rintro ⟨-, hne⟩
          exact Or.inr (Finset.mem_map.2
            ⟨(v, i), Finset.mem_filter.2 ⟨Finset.mem_univ _, hne.symm⟩, Sym2.eq_swap⟩)
        · rintro (h₁ | h₂)
          · obtain ⟨e₀, _, hEq⟩ := Finset.mem_map.1 h₁
            induction e₀ using Sym2.ind with
            | _ u' v' =>
              rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact False.elim (Sum.inl_ne_inr (eV.injective h1))
              · exact False.elim (Sum.inl_ne_inr (eV.injective h2))
          · obtain ⟨p, hp, hEq⟩ := Finset.mem_map.1 h₂
            rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact False.elim (Sum.inl_ne_inr (eV.injective h1))
            · obtain rfl := Sum.inl_injective (eV.injective h1)
              obtain rfl := Sum.inr_injective (eV.injective h2)
              exact ⟨trivial, (Finset.mem_filter.1 hp).2.symm⟩
      · simp only [false_and, false_iff, not_or]
        refine ⟨fun h₁ => ?_, fun h₂ => ?_⟩
        · obtain ⟨e₀, _, hEq⟩ := Finset.mem_map.1 h₁
          induction e₀ using Sym2.ind with
          | _ u' v' =>
            rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              exact Sum.inl_ne_inr (eV.injective h1)
        · obtain ⟨p, _, hEq⟩ := Finset.mem_map.1 h₂
          rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            exact Sum.inl_ne_inr (eV.injective h1)
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

end SimpleMaxKCut

/-- **Correctness of independent-set join color lifting**: for every `k ≥ 1`,
`liftSimpleMaxKCut x ∈ SimpleMaxKCut (k + 1)` if and only if `x ∈ SimpleMaxKCut k`. -/
theorem liftSimpleMaxKCut_mem_iff {k : ℕ} (hk : 1 ≤ k) (x : SimpleMaxCutInstance) :
    liftSimpleMaxKCut x ∈ SimpleMaxKCut (k + 1) ↔ x ∈ SimpleMaxKCut k := by
  rcases x with ⟨G, bound⟩
  let M := G.edges.length + 1
  let eV := SimpleMaxKCut.joinVertexEquiv G
  have hVcard : Fintype.card {v // v ∈ G.vertices} = G.distinctVertices.length := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
  change (∃ c : {w // w ∈ (joinIndepGraph G).vertices} → Fin (k + 1),
    bound + G.distinctVertices.length * M ≤
      (SimpleMaxKCut.cutEdges (joinIndepGraph G).induced c).card) ↔
    (∃ c : {v // v ∈ G.vertices} → Fin k,
      bound ≤ (SimpleMaxKCut.cutEdges G.induced c).card)
  constructor
  · rintro ⟨c, hc⟩
    rw [SimpleMaxKCut.card_cutEdges_joinIndepGraph] at hc
    let cL : {v // v ∈ G.vertices} → Fin (k + 1) := fun u => c (eV (Sum.inl u))
    let cR : Fin M → Fin (k + 1) := fun j => c (eV (Sum.inr j))
    by_cases hsurj : ∀ p : Fin (k + 1), ∃ u : {v // v ∈ G.vertices}, cL u = p
    · exfalso
      choose witness hwitness using hsurj
      let monoPairs :=
        (Finset.univ : Finset ({v // v ∈ G.vertices} × Fin M)).filter fun p => cL p.1 = cR p.2
      let biPairs :=
        (Finset.univ : Finset ({v // v ∈ G.vertices} × Fin M)).filter fun p => cL p.1 ≠ cR p.2
      have hM_le : M ≤ monoPairs.card := by
        have hinj : Function.Injective (fun j : Fin M => (witness (cR j), j)) :=
          fun j₁ j₂ h => (Prod.mk.inj h).2
        have hsub : Finset.univ.image (fun j : Fin M => (witness (cR j), j)) ⊆ monoPairs := by
          intro p hp
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hp
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hwitness (cR j)⟩
        calc M = Fintype.card (Fin M) := (Fintype.card_fin M).symm
          _ = (Finset.univ.image (fun j : Fin M => (witness (cR j), j))).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ monoPairs.card := Finset.card_le_card hsub
      have hpart : biPairs.card + monoPairs.card = G.distinctVertices.length * M := by
        have hu := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset ({v // v ∈ G.vertices} × Fin M)))
          (p := fun p => cL p.1 ≠ cR p.2)
        simpa only [biPairs, monoPairs, not_ne_iff, Finset.card_univ, Fintype.card_prod,
          hVcard, Fintype.card_fin] using hu
      have hedges_le : (SimpleMaxKCut.cutEdges G.induced cL).card ≤ G.edges.length :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans
          (SimpleMaxKCut.card_edgeFinset_induced_le G)
      change bound + G.distinctVertices.length * M ≤
        (SimpleMaxKCut.cutEdges G.induced cL).card + biPairs.card at hc
      omega
    · push Not at hsurj
      obtain ⟨p, hp⟩ := hsurj
      let compress (q : Fin (k + 1)) : Fin k :=
        if hq : q.1 < p.1 then ⟨q.1, by have := p.2; omega⟩
        else ⟨q.1 - 1, by have := q.2; omega⟩
      refine ⟨fun u => compress (cL u), ?_⟩
      have hcut_le : (SimpleMaxKCut.cutEdges G.induced cL).card ≤
          (SimpleMaxKCut.cutEdges G.induced (fun u => compress (cL u))).card := by
        refine Finset.card_le_card fun e he => ?_
        induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨hadj, hne⟩ := SimpleMaxKCut.mem_cutEdges.1 he
          refine SimpleMaxKCut.mem_cutEdges.2 ⟨hadj, fun hEq => ?_⟩
          have hu_ne : (cL u).1 ≠ p.1 := fun h => hp u (Fin.ext h)
          have hv_ne : (cL v).1 ≠ p.1 := fun h => hp v (Fin.ext h)
          have hne' : (cL u).1 ≠ (cL v).1 := fun h => hne (Fin.ext h)
          have hval := congrArg Fin.val hEq
          dsimp only [compress] at hval
          split_ifs at hval <;> dsimp at hval <;> omega
      have hcross_le :
          ((Finset.univ : Finset ({v // v ∈ G.vertices} × Fin M)).filter
            fun q => cL q.1 ≠ cR q.2).card ≤ G.distinctVertices.length * M := by
        calc ((Finset.univ : Finset ({v // v ∈ G.vertices} × Fin M)).filter
              fun q => cL q.1 ≠ cR q.2).card
            ≤ (Finset.univ : Finset ({v // v ∈ G.vertices} × Fin M)).card :=
              Finset.card_filter_le _ _
          _ = G.distinctVertices.length * M := by
              simp [Fintype.card_prod, hVcard, Fintype.card_fin]
      change bound + G.distinctVertices.length * M ≤
        (SimpleMaxKCut.cutEdges G.induced cL).card +
          ((Finset.univ : Finset ({v // v ∈ G.vertices} × Fin M)).filter
            fun q => cL q.1 ≠ cR q.2).card at hc
      omega
  · rintro ⟨c, hc⟩
    let c' : {w // w ∈ (joinIndepGraph G).vertices} → Fin (k + 1) := fun w =>
      match eV.symm w with
      | Sum.inl u => (c u).castSucc
      | Sum.inr _ => Fin.last k
    refine ⟨c', ?_⟩
    rw [SimpleMaxKCut.card_cutEdges_joinIndepGraph]
    have hL : (fun u => c' (eV (Sum.inl u))) = fun u => (c u).castSucc := by
      funext u
      simp [c']
    have hR : ∀ j : Fin M, c' (eV (Sum.inr j)) = Fin.last k := fun j => by
      simp [c']
    have hcut_eq :
        SimpleMaxKCut.cutEdges G.induced (fun u => c' (eV (Sum.inl u))) =
          SimpleMaxKCut.cutEdges G.induced c := by
      ext e
      induction e using Sym2.ind with
      | _ u v => simp [hL]
    have hcross_eq :
        ((Finset.univ : Finset ({v // v ∈ G.vertices} × Fin M)).filter
          fun p => c' (eV (Sum.inl p.1)) ≠ c' (eV (Sum.inr p.2))).card =
          G.distinctVertices.length * M := by
      have hfilt : ((Finset.univ : Finset ({v // v ∈ G.vertices} × Fin M)).filter
          fun p => c' (eV (Sum.inl p.1)) ≠ c' (eV (Sum.inr p.2))) = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro p _
        rw [congrFun hL p.1, hR p.2]
        exact Fin.castSucc_ne_last (c p.1)
      rw [hfilt, Finset.card_univ, Fintype.card_prod, hVcard, Fintype.card_fin]
    rw [hcut_eq, hcross_eq]
    omega

/-- For every `k ≥ 1`, `SimpleMaxKCut k` reduces to `SimpleMaxKCut (k + 1)` in polynomial time. -/
theorem polyTimeReducible_SimpleMaxKCut_succ {k : ℕ} (hk : 1 ≤ k) :
    PolyTimeReducible encSimpleMaxCut encSimpleMaxCut
      (SimpleMaxKCut k) (SimpleMaxKCut (k + 1)) :=
  ⟨liftSimpleMaxKCut, computableInPolyTime_liftSimpleMaxKCut,
    fun x => (liftSimpleMaxKCut_mem_iff hk x).symm⟩

/-- For every `k ≥ 2`, `SimpleMaxCut` reduces to `SimpleMaxKCut k` in polynomial time. -/
theorem polyTimeReducible_SimpleMaxCut_SimpleMaxKCut {k : ℕ} (hk : 2 ≤ k) :
    PolyTimeReducible encSimpleMaxCut encSimpleMaxCut SimpleMaxCut (SimpleMaxKCut k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    rw [Nat.add_zero, ← SimpleMaxKCut_two_eq_SimpleMaxCut]
  | succ d ih =>
    exact (ih (by omega)).trans (polyTimeReducible_SimpleMaxKCut_succ (by omega))

/-- For every `k ≥ 2`, `SimpleMaxKCut k` is `NP`-hard. -/
theorem SimpleMaxKCut_npHard {k : ℕ} (hk : 2 ≤ k) :
    NPHard encSimpleMaxCut (SimpleMaxKCut k) :=
  SimpleMaxCut_npHard.trans (polyTimeReducible_SimpleMaxCut_SimpleMaxKCut hk)

/-- **Unweighted maximum `k`-cut is `NP`-complete for all `k ≥ 2`**
.
-/
theorem SimpleMaxKCut_npComplete {k : ℕ} (hk : 2 ≤ k) :
    NPComplete encSimpleMaxCut (SimpleMaxKCut k) :=
  ⟨SimpleMaxKCut.mem_NP k, SimpleMaxKCut_npHard hk⟩

end Cslib.Complexity
