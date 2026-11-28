module

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Graph Cutwidth and NP-Hardness via Gavril's Reduction

This module defines linear arrangements, cut sizes, cutwidth (`cutwidth`), the decision problem
`CutWidth` (and its bounded-degree restriction `CutWidth3`), and proves unconditionally that
`CutWidth` is `NP`-hard via Gavril's polynomial-time reduction from `SimpleMaxCut`.

## Main definitions

* `CslibFrontier.Complexity.layoutPrefix`, `cutSize`, `cutwidthOfOrder`, `cutwidth`:
  linear arrangement prefixes, cut size, ordered cutwidth, and minimum graph cutwidth.
* `CslibFrontier.Complexity.CutWidthInstance`, `encCutWidth`, `CutWidth`, `CutWidth3`:
  decision problem instances, binary encoding, and decision languages.
* `CslibFrontier.Complexity.GavrilReduction.toCutWidth`: Gavril's polynomial-time
  reduction from `SimpleMaxCut` to `CutWidth`.

## Main results

* `CslibFrontier.Complexity.Iso.cutwidth_eq`: isomorphism invariance of graph cutwidth.
* `CslibFrontier.Complexity.GavrilReduction.polyTimeReducible_SimpleMaxCut_CutWidth`:
  polynomial-time many-one reduction from `SimpleMaxCut` to `CutWidth`.
* `CslibFrontier.Complexity.GavrilReduction.CutWidth_npHard`: unconditional
  `NP`-hardness of `CutWidth`.
-/

public section

namespace CslibFrontier.Complexity

open Finset Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section GraphInvariants

variable {V W : Type*}

/-- The prefix of length `k` under a linear arrangement `π : Fin (Fintype.card V) ≃ V`. -/
def layoutPrefix [Fintype V] (π : Fin (Fintype.card V) ≃ V) (k : ℕ) : Finset V :=
  Finset.univ.filter fun v => (π.symm v).val < k

@[simp]
theorem mem_layoutPrefix [Fintype V] {π : Fin (Fintype.card V) ≃ V} {k : ℕ} {v : V} :
    v ∈ layoutPrefix π k ↔ (π.symm v).val < k := by
  simp [layoutPrefix]

@[simp]
theorem layoutPrefix_zero [Fintype V] (π : Fin (Fintype.card V) ≃ V) :
    layoutPrefix π 0 = ∅ := by
  ext v; simp

@[simp]
theorem layoutPrefix_card [Fintype V] (π : Fin (Fintype.card V) ≃ V) :
    layoutPrefix π (Fintype.card V) = Finset.univ := by
  ext v; simp [(π.symm v).isLt]

theorem card_layoutPrefix [Fintype V] (π : Fin (Fintype.card V) ≃ V) {k : ℕ}
    (hk : k ≤ Fintype.card V) : (layoutPrefix π k).card = k := by
  have hbij : layoutPrefix π k =
      (Finset.univ.filter fun i : Fin (Fintype.card V) => i.val < k).map π.toEmbedding := by
    ext v
    simp only [mem_layoutPrefix, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    exact ⟨fun h => ⟨π.symm v, h, π.apply_symm_apply v⟩, fun ⟨i, hi, hiv⟩ => by subst hiv; simpa⟩
  rw [hbij, Finset.card_map]
  have hcard : (Finset.univ.filter fun i : Fin (Fintype.card V) => i.val < k).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun i _ => i.val)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
  rw [hcard, Finset.card_range]

/-- Number of edges in `G` crossing the cut `(S, Sᶜ)`. -/
@[expose] def cutSize [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  (G.interedges S Sᶜ).card

@[simp]
theorem cutSize_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    cutSize G ∅ = 0 := by
  simp [cutSize, SimpleGraph.interedges]

@[simp]
theorem cutSize_univ [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    cutSize G Finset.univ = 0 := by
  rw [cutSize, Finset.compl_univ]
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
    rw [SimpleGraph.mem_interedges_iff] at hp
    exact Finset.notMem_empty p.2 hp.2.1)

theorem cutSize_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : cutSize G Sᶜ = cutSize G S := by
  unfold cutSize
  rw [compl_compl]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_)
    (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun p hp => ⟨(p.2, p.1), ?_, rfl⟩)
  · simp only [SimpleGraph.mem_interedges_iff] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · simp only [SimpleGraph.mem_interedges_iff] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩

theorem cutSize_le_mul [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : cutSize G S ≤ S.card * Sᶜ.card := by
  unfold cutSize
  calc (G.interedges S Sᶜ).card ≤ (S ×ˢ Sᶜ).card := by
        refine Finset.card_le_card fun p hp => ?_
        simp only [SimpleGraph.mem_interedges_iff, Finset.mem_product] at hp ⊢
        exact ⟨hp.1, hp.2.1⟩
    _ = S.card * Sᶜ.card := Finset.card_product S Sᶜ

theorem cutSize_le_card_edgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : cutSize G S ≤ G.edgeFinset.card := by
  unfold cutSize
  refine Finset.card_le_card_of_injOn (fun p : V × V => s(p.1, p.2)) (fun p hp => ?_)
    (fun p hp q hq heq => ?_)
  · simp only [Finset.mem_coe, SimpleGraph.mem_interedges_iff, SimpleGraph.mem_edgeFinset] at hp ⊢
    exact hp.2.2
  · simp only [Finset.mem_coe, SimpleGraph.mem_interedges_iff, Finset.mem_compl] at hp hq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp.1) hq.2.1

/-- Cutwidth of `G` with respect to a linear arrangement `π`. -/
@[expose] def cutwidthOfOrder [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) : ℕ :=
  (Finset.univ : Finset (Fin (Fintype.card V + 1))).sup fun k => cutSize G (layoutPrefix π k.val)

theorem cutSize_layoutPrefix_le_cutwidthOfOrder [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : Fin (Fintype.card V) ≃ V)
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    cutSize G (layoutPrefix π k) ≤ cutwidthOfOrder G π := by
  unfold cutwidthOfOrder
  exact Finset.le_sup (f := fun i : Fin (Fintype.card V + 1) => cutSize G (layoutPrefix π i.val))
    (b := (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (Fintype.card V + 1))) (Finset.mem_univ _)

theorem cutwidthOfOrder_le_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Fin (Fintype.card V) ≃ V) {w : ℕ} :
    cutwidthOfOrder G π ≤ w ↔
      ∀ k : ℕ, k ≤ Fintype.card V → cutSize G (layoutPrefix π k) ≤ w := by
  simp only [cutwidthOfOrder, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  exact ⟨fun h k hk => h ⟨k, Nat.lt_succ_of_le hk⟩, fun h ⟨k, hk⟩ => h k (Nat.le_of_lt_succ hk)⟩

/-- The **Cutwidth** of a finite simple graph `G`: the minimum cutwidth over all linear
arrangements. -/
noncomputable def cutwidth [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ :=
  sInf { w : ℕ | ∃ π : Fin (Fintype.card V) ≃ V, cutwidthOfOrder G π ≤ w }

theorem cutwidth_le_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : ℕ} :
    cutwidth G ≤ w ↔ ∃ π : Fin (Fintype.card V) ≃ V, cutwidthOfOrder G π ≤ w := by
  have hne : { w' : ℕ | ∃ π : Fin (Fintype.card V) ≃ V, cutwidthOfOrder G π ≤ w' }.Nonempty := by
    obtain ⟨π⟩ := Fintype.truncEquivFin V
    exact ⟨cutwidthOfOrder G π.symm, π.symm, le_rfl⟩
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := Nat.sInf_mem hne
    exact ⟨π, hπ.trans h⟩
  · intro h
    exact Nat.sInf_le h

theorem cutwidth_le_card_edgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : cutwidth G ≤ G.edgeFinset.card := by
  rw [cutwidth_le_iff]
  obtain ⟨π⟩ := Fintype.truncEquivFin V
  exact ⟨π.symm, (cutwidthOfOrder_le_iff G π.symm).mpr fun k _ => cutSize_le_card_edgeFinset G _⟩

theorem Iso.cutSize_map [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (S : Finset V) :
    cutSize H (S.map e.toEquiv.toEmbedding) = cutSize G S := by
  unfold cutSize
  refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2)) (fun p hp => ?_)
    (fun p₁ _ p₂ _ h => Prod.ext (e.symm.injective (congrArg Prod.fst h))
      (e.symm.injective (congrArg Prod.snd h)))
    (fun q hq => ⟨(e q.1, e q.2), ?_, by simp⟩)
  · simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl, Finset.mem_map,
      Equiv.toEmbedding_apply] at hp ⊢
    obtain ⟨⟨u, hu, h1⟩, hnot, hadj⟩ := hp
    have hu' : e.symm p.1 = u := by rw [← h1]; simp
    refine ⟨hu' ▸ hu, fun h2 => hnot ⟨e.symm p.2, h2, e.apply_symm_apply _⟩, ?_⟩
    exact e.symm.map_adj_iff.mpr hadj
  · simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl, Finset.mem_map,
      Equiv.toEmbedding_apply] at hq ⊢
    exact ⟨⟨q.1, hq.1, rfl⟩, fun ⟨u, hu, huq⟩ => hq.2.1 (e.injective huq ▸ hu),
      e.map_adj_iff.mpr hq.2.2⟩

private theorem cutwidth_le_of_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (iso : G ≃g H) : cutwidth H ≤ cutwidth G := by
  rw [cutwidth_le_iff]
  obtain ⟨π, hπ⟩ := (cutwidth_le_iff G).mp le_rfl
  let ecard : Fin (Fintype.card W) ≃ Fin (Fintype.card V) :=
    finCongr (Fintype.card_congr iso.toEquiv.symm)
  let π' : Fin (Fintype.card W) ≃ W := (ecard.trans π).trans iso.toEquiv
  refine ⟨π', (cutwidthOfOrder_le_iff H π').mpr fun k hk => ?_⟩
  have hpref : layoutPrefix π' k = (layoutPrefix π k).map iso.toEquiv.toEmbedding := by
    ext y
    simp only [mem_layoutPrefix, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hy
      refine ⟨iso.toEquiv.symm y, ?_, iso.toEquiv.apply_symm_apply y⟩
      simpa only [π', ecard, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
        using hy
    · rintro ⟨x, hx, rfl⟩
      simpa only [π', ecard, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.val_cast,
        Equiv.symm_apply_apply] using hx
  rw [hpref, Iso.cutSize_map iso]
  have hk' : k ≤ Fintype.card V := by rwa [Fintype.card_congr iso.toEquiv.symm] at hk
  exact (cutSize_layoutPrefix_le_cutwidthOfOrder G π hk').trans hπ

theorem Iso.cutwidth_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : cutwidth G = cutwidth H :=
  le_antisymm (cutwidth_le_of_iso e.symm) (cutwidth_le_of_iso e)

end GraphInvariants

/-- An instance of the graph `CutWidth` decision problem: a finite simple graph encoded as
`Cslib.Complexity.Graph` and a binary cutwidth threshold `bound`. -/
structure CutWidthInstance where
  /-- The input graph, read as the simple graph `graph.induced` on its declared vertices. -/
  graph : Cslib.Complexity.Graph
  /-- The binary cutwidth upper bound `w`. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `CutWidthInstance`: the graph followed by the binary bound. -/
enc_structure encCutWidth : CutWidthInstance where
  graph : encGraph, bound : encNat

attribute [fun_prop] encCutWidth_graph_polyTime encCutWidth_bound_polyTime encCutWidth_mk_polyTime

/-- The general **`CutWidth`** decision problem on simple graphs: decide whether
`cutwidth x.graph.induced ≤ x.bound`. -/
def CutWidth : Set CutWidthInstance :=
  { x | cutwidth x.graph.induced ≤ x.bound }

/-- Maximum-degree condition `Δ(G) ≤ d` on `G.induced`. -/
def HasMaxDegreeLe (d : ℕ) (G : Cslib.Complexity.Graph) : Prop :=
  ∀ v : { v // v ∈ G.vertices }, G.induced.degree v ≤ d

/-- Problem **`CutWidth` for graphs of maximum degree at most `3`**. -/
def CutWidth3 : Set CutWidthInstance :=
  { x | HasMaxDegreeLe 3 x.graph ∧ cutwidth x.graph.induced ≤ x.bound }


theorem mem_CutWidth {x : CutWidthInstance} :
    x ∈ CutWidth ↔ cutwidth x.graph.induced ≤ x.bound :=
  Iff.rfl

theorem hasMaxDegreeLe_iff {d : ℕ} {G : Cslib.Complexity.Graph} :
    HasMaxDegreeLe d G ↔ ∀ v : { v // v ∈ G.vertices }, G.induced.degree v ≤ d :=
  Iff.rfl

theorem mem_CutWidth3 {x : CutWidthInstance} :
    x ∈ CutWidth3 ↔ HasMaxDegreeLe 3 x.graph ∧ cutwidth x.graph.induced ≤ x.bound :=
  Iff.rfl


namespace GavrilReduction

/-- The Gavril graph built from a `SimpleMaxCutInstance` `(G, k)` with
`n = G.distinctVertices.length`: vertices are `0, …, 2n - 1` (the `n` distinct vertices of `G` plus
`n` isolated padding vertices) and `2n, …, 2n + 4n² - 1` (an independent set `C` of size
`M = 4n²`), with complement edges of the padded graph on `{0, …, 2n - 1}` and all bipartite edges
between `{0, …, 2n - 1}` and `C`. -/
def gavrilGraph (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let vs := G.distinctVertices
  let n := vs.length
  let M := 4 * n * n
  let complEdges : List (ℕ × ℕ) :=
    (List.range (2 * n)).flatMap fun i =>
      (List.range (2 * n)).flatMap fun j =>
        if i < j && !(decide (i < n) && decide (j < n) &&
            G.adjBool (vs.getD i 0) (vs.getD j 0)) then
          [(i, j)]
        else []
  let bipEdges : List (ℕ × ℕ) :=
    (List.range (2 * n)).flatMap fun i =>
      (List.range M).map fun c => (i, 2 * n + c)
  ⟨List.range (2 * n + M), complEdges ++ bipEdges⟩

/-- The polynomial-time reduction from `SimpleMaxCut` to `CutWidth`. -/
def toCutWidth (x : SimpleMaxCutInstance) : CutWidthInstance :=
  let n := x.graph.distinctVertices.length
  if x.bound = 0 then
    ⟨⟨[], []⟩, 0⟩
  else if n * n < x.bound then
    ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩
  else
    ⟨gavrilGraph x.graph, n * (4 * n * n) + n * n - x.bound⟩

private theorem range_binary : ComputableInPolyTime List.range encUnary (encList encNat) :=
  ((map unary_to_binary).comp range).of_enc_eq fun x => congrArg (encList encNat) (by simp)

private theorem computableInPolyTime_gavrilGraph :
    ComputableInPolyTime gavrilGraph encGraph encGraph := by
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    by fun_prop
  have h2n : ComputableInPolyTime (fun G : Graph => 2 * G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hM : ComputableInPolyTime
      (fun G : Graph => 4 * G.distinctVertices.length * G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hverts : ComputableInPolyTime
      (fun G : Graph => List.range (2 * G.distinctVertices.length +
        4 * G.distinctVertices.length * G.distinctVertices.length))
      encGraph (encList encNat) := range_binary.comp (unary_add' h2n hM)
  have hcomplInner : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        if q.1.2 < q.2 && !(decide (q.1.2 < q.1.1.distinctVertices.length) &&
            decide (q.2 < q.1.1.distinctVertices.length) &&
            q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
              (q.1.1.distinctVertices.getD q.2 0)) then
          [(q.1.2, q.2)]
        else [])
      (encPair (encPair encGraph encUnary) encUnary) (encList (encPair encNat encNat)) := by
    have hq1 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
    have hq2 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
    have hqn : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.length)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
    have hc1 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => decide (q.1.2 < q.2))
        (encPair (encPair encGraph encUnary) encUnary) encBool := unary_lt' hq1 hq2
    have hc2 : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => decide (q.1.2 < q.1.1.distinctVertices.length))
        (encPair (encPair encGraph encUnary) encUnary) encBool := unary_lt' hq1 hqn
    have hc3 : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => decide (q.2 < q.1.1.distinctVertices.length))
        (encPair (encPair encGraph encUnary) encUnary) encBool := unary_lt' hq2 hqn
    have hget1 : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.1.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      (listGetD (encA := encNat) 0).comp ((by fun_prop : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices) _ _).prod hq1)
    have hget2 : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      (listGetD (encA := encNat) 0).comp ((by fun_prop : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices) _ _).prod hq2)
    have hadj : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ =>
          q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
            (q.1.1.distinctVertices.getD q.2 0))
        (encPair (encPair encGraph encUnary) encUnary) encBool := by fun_prop
    have hcond : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ =>
          decide (q.1.2 < q.2) && !(decide (q.1.2 < q.1.1.distinctVertices.length) &&
            decide (q.2 < q.1.1.distinctVertices.length) &&
            q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
              (q.1.1.distinctVertices.getD q.2 0)))
        (encPair (encPair encGraph encUnary) encUnary) encBool :=
      bool_and.comp (hc1.prod (bool_not.comp
        (bool_and.comp ((bool_and.comp (hc2.prod hc3)).prod hadj))))
    have hpair : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => [(q.1.2, q.2)])
        (encPair (encPair encGraph encUnary) encUnary) (encList (encPair encNat encNat)) := by
      have hp : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => (q.1.2, q.2))
          (encPair (encPair encGraph encUnary) encUnary) (encPair encNat encNat) :=
        (unary_to_binary.comp hq1).prod (unary_to_binary.comp hq2)
      have hnil : ComputableInPolyTime (fun _ : (Graph × ℕ) × ℕ => ([] : List (ℕ × ℕ)))
          (encPair (encPair encGraph encUnary) encUnary) (encList (encPair encNat encNat)) :=
        const []
      exact hp.cons' hnil
    exact (hcond.ite hpair (const (encOut := encList (encPair encNat encNat)) [])).of_enc_eq
      fun _ => rfl
  have hcompl : ComputableInPolyTime
      (fun G : Graph =>
        (List.range (2 * G.distinctVertices.length)).flatMap fun i =>
          (List.range (2 * G.distinctVertices.length)).flatMap fun j =>
            if i < j && !(decide (i < G.distinctVertices.length) &&
                decide (j < G.distinctVertices.length) &&
                G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)) then
              [(i, j)]
            else [])
      encGraph (encList (encPair encNat encNat)) :=
    flatMapWithInput (encA := encUnary) (range.comp h2n)
      (flatMapWithInput (encA := encUnary)
        (range.comp (h2n.comp (fst encGraph encUnary))) hcomplInner)
  have hbipInner : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => (q.1.2, 2 * q.1.1.distinctVertices.length + q.2))
      (encPair (encPair encGraph encUnary) encUnary) (encPair encNat encNat) := by
    have hq1 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
    have hq2 : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => 2 * q.1.1.distinctVertices.length + q.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
    exact (unary_to_binary.comp hq1).prod (unary_to_binary.comp hq2)
  have hbip : ComputableInPolyTime
      (fun G : Graph =>
        (List.range (2 * G.distinctVertices.length)).flatMap fun i =>
          (List.range (4 * G.distinctVertices.length * G.distinctVertices.length)).map fun c =>
            (i, 2 * G.distinctVertices.length + c))
      encGraph (encList (encPair encNat encNat)) :=
    flatMapWithInput (encA := encUnary) (range.comp h2n)
      (mapWithInput (encA := encUnary) (range.comp (hM.comp (fst encGraph encUnary))) hbipInner)
  have hedges : ComputableInPolyTime (fun G : Graph => (gavrilGraph G).edges)
      encGraph (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp (hcompl.prod hbip)
  exact (encGraph_mk_polyTime hverts hedges).of_enc_eq fun _ => rfl

attribute [local fun_prop] computableInPolyTime_gavrilGraph

/-- `toCutWidth` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toCutWidth :
    ComputableInPolyTime toCutWidth encSimpleMaxCut encCutWidth := by
  have hn : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := by fun_prop
  have hb : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.bound)
      encSimpleMaxCut encNat := by fun_prop
  have hc0 : ComputableInPolyTime (fun x : SimpleMaxCutInstance => decide (x.bound = 0))
      encSimpleMaxCut encBool :=
    (beq hb (const (encIn := encSimpleMaxCut) (encOut := encNat) 0)).of_enc_eq fun x =>
      congrArg encBool (by by_cases h : x.bound = 0 <;> simp [h])
  have hnn : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        x.graph.distinctVertices.length * x.graph.distinctVertices.length)
      encSimpleMaxCut encNat := unary_to_binary.comp (by fun_prop)
  have hcbig : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        decide (x.graph.distinctVertices.length * x.graph.distinctVertices.length < x.bound))
      encSimpleMaxCut encBool := binary_lt' hnn hb
  have htop : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        x.graph.distinctVertices.length *
          (4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length) +
          x.graph.distinctVertices.length * x.graph.distinctVertices.length)
      encSimpleMaxCut encNat := unary_to_binary.comp (by fun_prop)
  have hmain : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        (⟨gavrilGraph x.graph, x.graph.distinctVertices.length *
          (4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length) +
          x.graph.distinctVertices.length * x.graph.distinctVertices.length -
          x.bound⟩ : CutWidthInstance))
      encSimpleMaxCut encCutWidth :=
    encCutWidth_mk_polyTime
      (computableInPolyTime_gavrilGraph.comp (encSimpleMaxCut_graph_polyTime id'))
      (binary_sub' htop hb)
  have hite := hc0.ite (const ⟨⟨[], []⟩, 0⟩) (hcbig.ite (const ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩) hmain)
  exact hite.of_enc_eq fun x => congrArg encCutWidth (by
    unfold toCutWidth
    dsimp only
    by_cases h1 : x.bound = 0 <;>
      by_cases h2 : x.graph.distinctVertices.length * x.graph.distinctVertices.length < x.bound <;>
      simp [h1, h2])

private theorem empty_mem_CutWidth : (⟨⟨[], []⟩, 0⟩ : CutWidthInstance) ∈ CutWidth := by
  rw [CutWidth, Set.mem_ofPred_eq, cutwidth_le_iff]
  have : IsEmpty { v // v ∈ ([] : List ℕ) } := ⟨fun v => List.not_mem_nil v.2⟩
  have hcard0 : Fintype.card { v // v ∈ ([] : List ℕ) } = 0 := Fintype.card_eq_zero
  have : IsEmpty (Fin (Fintype.card { v // v ∈ ([] : List ℕ) })) := by
    rw [hcard0]; infer_instance
  refine ⟨Equiv.equivOfIsEmpty _ _, (cutwidthOfOrder_le_iff _ _).mpr fun k _ => ?_⟩
  have hemp : layoutPrefix (Equiv.equivOfIsEmpty
      (Fin (Fintype.card { v // v ∈ ([] : List ℕ) })) { v // v ∈ ([] : List ℕ) }) k = ∅ := by
    ext ⟨v, hv⟩; exact absurd hv List.not_mem_nil
  rw [hemp]
  simp

private theorem k2_notMem_CutWidth :
    (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : CutWidthInstance) ∉ CutWidth := by
  let G2 : Graph := ⟨[0, 1], [(0, 1)]⟩
  change (⟨G2, 0⟩ : CutWidthInstance) ∉ CutWidth
  rw [CutWidth, Set.mem_ofPred_eq, cutwidth_le_iff]
  rintro ⟨π, hπ⟩
  dsimp only at hπ
  have hcard : Fintype.card { v // v ∈ G2.vertices } = 2 := by
    rw [Graph.card_vertexSubtype]; decide
  have h1 : cutSize G2.induced (layoutPrefix π 1) ≤ 0 :=
    (cutwidthOfOrder_le_iff G2.induced π).mp hπ 1 (by omega)
  have hc1 : (layoutPrefix π 1).card = 1 :=
    card_layoutPrefix π (by change 1 ≤ Fintype.card { v // v ∈ G2.vertices }; omega)
  have h0 : (⟨0, by simp [G2]⟩ : { v // v ∈ G2.vertices }) ≠ ⟨1, by simp [G2]⟩ := by decide
  have hadj : G2.induced.Adj ⟨0, by simp [G2]⟩ ⟨1, by simp [G2]⟩ := by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    exact ⟨by decide, Or.inl (by simp [G2])⟩
  have hpos : 0 < cutSize G2.induced (layoutPrefix π 1) := by
    by_cases h0m : (⟨0, by simp [G2]⟩ : { v // v ∈ G2.vertices }) ∈ layoutPrefix π 1
    · have h1m : (⟨1, by simp [G2]⟩ : { v // v ∈ G2.vertices }) ∉ layoutPrefix π 1 := by
        intro h1m
        have hsub : ({⟨0, by simp [G2]⟩, ⟨1, by simp [G2]⟩} : Finset _) ⊆ layoutPrefix π 1 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair h0, hc1] at hle
        omega
      refine Finset.card_pos.mpr ⟨(⟨0, by simp [G2]⟩, ⟨1, by simp [G2]⟩), ?_⟩
      rw [SimpleGraph.mem_interedges_iff]
      exact ⟨h0m, Finset.mem_compl.mpr h1m, hadj⟩
    · have h1m : (⟨1, by simp [G2]⟩ : { v // v ∈ G2.vertices }) ∈ layoutPrefix π 1 := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (layoutPrefix π 1).card)
        rcases List.mem_cons.mp u.2 with h0u | h1u
        · exact absurd ((Subtype.ext h0u : u = ⟨0, by simp [G2]⟩) ▸ hu) h0m
        · rcases List.mem_singleton.mp h1u with h1u
          exact (Subtype.ext h1u : u = ⟨1, by simp [G2]⟩) ▸ hu
      refine Finset.card_pos.mpr ⟨(⟨1, by simp [G2]⟩, ⟨0, by simp [G2]⟩), ?_⟩
      rw [SimpleGraph.mem_interedges_iff]
      exact ⟨h1m, Finset.mem_compl.mpr h0m, hadj.symm⟩
  omega

/-- Concrete adjacency characterization of `gavrilGraph G` on `Fin (2 * n + 4 * n * n)`. -/
private def gavrilSimpleGraph (G : Cslib.Complexity.Graph) :
    SimpleGraph (Fin (2 * G.distinctVertices.length +
      4 * G.distinctVertices.length * G.distinctVertices.length)) :=
  let vs := G.distinctVertices
  let n := vs.length
  { Adj := fun a b =>
      a ≠ b ∧
      ((a.val < 2 * n ∧ b.val < 2 * n ∧
          ¬(a.val < n ∧ b.val < n ∧
            G.toSimpleGraph.Adj (vs.getD a.val 0) (vs.getD b.val 0))) ∨
       (a.val < 2 * n ∧ 2 * n ≤ b.val) ∨
       (2 * n ≤ a.val ∧ b.val < 2 * n))
    symm := ⟨fun a b ⟨hne, h⟩ => by
      refine ⟨hne.symm, ?_⟩
      rcases h with ⟨ha, hb, hnadj⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨hb, ha, fun ⟨hb', ha', hadj⟩ => hnadj ⟨ha', hb', hadj.symm⟩⟩
      · exact Or.inr (Or.inr ⟨hb, ha⟩)
      · exact Or.inr (Or.inl ⟨hb, ha⟩)⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

private instance instDecidableRelGavrilSimpleGraph (G : Cslib.Complexity.Graph) :
    DecidableRel (gavrilSimpleGraph G).Adj := by
  intro a b
  unfold gavrilSimpleGraph
  dsimp only
  have : Decidable (G.toSimpleGraph.Adj (G.distinctVertices.getD a.val 0)
      (G.distinctVertices.getD b.val 0)) :=
    decidable_of_iff (G.adjBool _ _ = true) (Graph.adjBool_eq_true_iff _ _ _)
  infer_instance

private def gavrilGraph_iso (G : Cslib.Complexity.Graph) :
    (gavrilGraph G).induced ≃g gavrilSimpleGraph G := by
  set n := G.distinctVertices.length
  set M := 4 * n * n
  let e : { v // v ∈ (gavrilGraph G).vertices } ≃ Fin (2 * n + M) :=
    { toFun := fun v => ⟨v.1, List.mem_range.mp v.2⟩
      invFun := fun i => ⟨i.val, List.mem_range.mpr i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨e, ?_⟩
  intro a b
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp only [gavrilSimpleGraph, e, Equiv.coe_fn_mk]
  rw [show ((⟨a.1, List.mem_range.mp a.2⟩ : Fin (2 * n + M)) ≠ ⟨b.1, List.mem_range.mp b.2⟩) ↔
    a.1 ≠ b.1 from ⟨fun h heq => h (Fin.ext heq), fun h heq => h (congrArg Fin.val heq)⟩]
  refine and_congr_right fun hne => ?_
  have ha : a.1 < 2 * n + M := List.mem_range.mp a.2
  have hb : b.1 < 2 * n + M := List.mem_range.mp b.2
  have hmem : ∀ p q : ℕ, p < 2 * n + M → q < 2 * n + M →
      ((p, q) ∈ (gavrilGraph G).edges ↔
        (p < q ∧ p < 2 * n ∧ q < 2 * n ∧
          ¬(p < n ∧ q < n ∧
            G.toSimpleGraph.Adj (G.distinctVertices.getD p 0) (G.distinctVertices.getD q 0))) ∨
        (p < 2 * n ∧ 2 * n ≤ q)) := by
    intro p q hp hq
    simp only [gavrilGraph, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro (⟨i, hi, j, hj, hij⟩ | ⟨i, hi, c, hc, hpair⟩)
      · split_ifs at hij with hcnd
        · simp only [List.mem_singleton, Prod.mk.injEq] at hij
          obtain ⟨rfl, rfl⟩ := hij
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not, Graph.adjBool_eq_false_iff] at hcnd
          left
          refine ⟨hcnd.1, hi, hj, fun ⟨h1, h2, h3⟩ => ?_⟩
          rcases hcnd.2 with (h | h) | h
          · exact h h1
          · exact h h2
          · exact h h3
        · exact absurd hij List.not_mem_nil
      · simp only [Prod.mk.injEq] at hpair
        obtain ⟨rfl, rfl⟩ := hpair
        exact Or.inr ⟨hi, by omega⟩
    · rintro (⟨hpq, hp2, hq2, hnadj⟩ | ⟨hp2, hq2⟩)
      · left
        refine ⟨p, hp2, q, hq2, ?_⟩
        have hcnd : (decide (p < q) && !(decide (p < n) && decide (q < n) &&
            G.adjBool (G.distinctVertices.getD p 0) (G.distinctVertices.getD q 0))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not, Graph.adjBool_eq_false_iff]
          refine ⟨hpq, ?_⟩
          by_cases h1 : p < n
          · by_cases h2 : q < n
            · exact Or.inr fun hadj => hnadj ⟨h1, h2, hadj⟩
            · exact Or.inl (Or.inr h2)
          · exact Or.inl (Or.inl h1)
        split_ifs with h'
        · exact List.mem_singleton_self _
        · exact absurd hcnd h'
      · right
        exact ⟨p, hp2, q - 2 * n, by dsimp only [n, M] at *; omega, Prod.ext rfl (by omega)⟩
  rw [hmem a.1 b.1 ha hb, hmem b.1 a.1 hb ha]
  constructor
  · rintro (⟨ha2, hb2, hn⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩)
    · rcases Nat.lt_or_gt_of_ne hne with hab | hba
      · exact Or.inl (Or.inl ⟨hab, ha2, hb2, hn⟩)
      · exact Or.inr (Or.inl ⟨hba, hb2, ha2, fun ⟨h1, h2, h3⟩ => hn ⟨h2, h1, h3.symm⟩⟩)
    · exact Or.inl (Or.inr ⟨ha2, hb2⟩)
    · exact Or.inr (Or.inr ⟨hb2, ha2⟩)
  · rintro ((⟨_, ha2, hb2, hn⟩ | ⟨ha2, hb2⟩) | (⟨_, hb2, ha2, hn⟩ | ⟨hb2, ha2⟩))
    · exact Or.inl ⟨ha2, hb2, hn⟩
    · exact Or.inr (Or.inl ⟨ha2, hb2⟩)
    · exact Or.inl ⟨ha2, hb2, fun ⟨h1, h2, h3⟩ => hn ⟨h2, h1, h3.symm⟩⟩
    · exact Or.inr (Or.inr ⟨ha2, hb2⟩)

/-- Exact cut-size decomposition of `gavrilSimpleGraph G` for any vertex subset `P`. -/
private theorem cutSize_gavrilSimpleGraph (G : Cslib.Complexity.Graph)
    (P : Finset (Fin (2 * G.distinctVertices.length +
      4 * G.distinctVertices.length * G.distinctVertices.length))) :
    let n := G.distinctVertices.length
    let M := 4 * n * n
    let V' : Finset (Fin (2 * n + M)) := Finset.univ.filter fun i => i.val < 2 * n
    let C : Finset (Fin (2 * n + M)) := Finset.univ.filter fun i => 2 * n ≤ i.val
    let A := P ∩ V'
    let B := Pᶜ ∩ V'
    let CL := P ∩ C
    let CR := Pᶜ ∩ C
    let crossG := (A ×ˢ B).filter fun p =>
      p.1.val < n ∧ p.2.val < n ∧
        G.adjBool (G.distinctVertices.getD p.1.val 0)
          (G.distinctVertices.getD p.2.val 0) = true
    cutSize (gavrilSimpleGraph G) P =
      A.card * CR.card + CL.card * B.card + (A.card * B.card - crossG.card) := by
  intro n M V' C A B CL CR crossG
  unfold cutSize
  let E_AB := (A ×ˢ B).filter fun p =>
    ¬(p.1.val < n ∧ p.2.val < n ∧
      G.adjBool (G.distinctVertices.getD p.1.val 0)
        (G.distinctVertices.getD p.2.val 0) = true)
  have hpart : (gavrilSimpleGraph G).interedges P Pᶜ =
      ((A ×ˢ CR) ∪ (CL ×ˢ B)) ∪ E_AB := by
    ext ⟨a, b⟩
    rw [SimpleGraph.mem_interedges_iff]
    simp only [gavrilSimpleGraph, Finset.mem_union,
      Finset.mem_product, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl, Graph.adjBool_eq_true_iff, A, B, CL, CR, V', C, E_AB]
    constructor
    · rintro ⟨haP, hbP, hne, h⟩
      rcases h with ⟨ha2, hb2, hnadj⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · exact Or.inr ⟨⟨⟨haP, ha2⟩, ⟨hbP, hb2⟩⟩, hnadj⟩
      · exact Or.inl (Or.inl ⟨⟨haP, ha2⟩, ⟨hbP, hb2⟩⟩)
      · exact Or.inl (Or.inr ⟨⟨haP, ha2⟩, ⟨hbP, hb2⟩⟩)
    · rintro ((⟨⟨haP, ha2⟩, ⟨hbP, hb2⟩⟩ | ⟨⟨haP, ha2⟩, ⟨hbP, hb2⟩⟩) |
        ⟨⟨⟨haP, ha2⟩, ⟨hbP, hb2⟩⟩, hn⟩)
      · exact ⟨haP, hbP, fun h => hbP (h ▸ haP), Or.inr (Or.inl ⟨ha2, hb2⟩)⟩
      · exact ⟨haP, hbP, fun h => hbP (h ▸ haP), Or.inr (Or.inr ⟨ha2, hb2⟩)⟩
      · exact ⟨haP, hbP, fun h => hbP (h ▸ haP), Or.inl ⟨ha2, hb2, hn⟩⟩
  have hd1 : Disjoint (A ×ˢ CR) (CL ×ˢ B) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_inter, Finset.mem_filter, A, CL, V', C] at h1 h2
    omega
  have hd2 : Disjoint ((A ×ˢ CR) ∪ (CL ×ˢ B)) E_AB := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_inter, Finset.mem_filter,
      A, B, CL, CR, V', C, E_AB] at h1 h2
    rcases h1 with ⟨_, ⟨_, hb2⟩⟩ | ⟨⟨_, ha2⟩, _⟩ <;> omega
  rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_product, Finset.card_product]
  congr 1
  have hcompl := Finset.card_filter_add_card_filter_not (s := A ×ˢ B)
    (fun p => p.1.val < n ∧ p.2.val < n ∧
      G.adjBool (G.distinctVertices.getD p.1.val 0)
        (G.distinctVertices.getD p.2.val 0) = true)
  rw [Finset.card_product] at hcompl
  change E_AB.card = A.card * B.card - crossG.card
  have hle_AB : crossG.card + E_AB.card = A.card * B.card := hcompl
  omega

/-- Correctness of Gavril's reduction from `SimpleMaxCut` to `CutWidth`. -/
theorem toCutWidth_mem_iff (x : SimpleMaxCutInstance) :
    toCutWidth x ∈ CutWidth ↔ x ∈ SimpleMaxCut := by
  set G := x.graph
  set n := G.distinctVertices.length
  set M := 4 * n * n
  unfold toCutWidth
  dsimp only
  split_ifs with hb0 hbig
  · simp only [empty_mem_CutWidth, true_iff]
    exact ⟨∅, by simp [hb0]⟩
  · simp only [k2_notMem_CutWidth, false_iff]
    rintro ⟨S, hS⟩
    change x.bound ≤ (G.induced.interedges S Sᶜ).card at hS
    have hcard : Fintype.card { v // v ∈ G.vertices } = n := by
      rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
    have hle : (G.induced.interedges S Sᶜ).card ≤ n * n := by
      have hmul := cutSize_le_mul G.induced S
      have h1 : S.card ≤ n := by have := Finset.card_le_univ S; rw [hcard] at this; exact this
      have h2 : Sᶜ.card ≤ n := by have := Finset.card_le_univ Sᶜ; rw [hcard] at this; exact this
      exact hmul.trans (Nat.mul_le_mul h1 h2)
    have hbig' : n * n < x.bound := hbig
    omega
  · push Not at hb0 hbig
    have hbig' : x.bound ≤ n * n := hbig
    have hn_pos : 0 < n := by
      by_contra h0; push Not at h0
      have hn0 : n = 0 := by omega
      rw [hn0] at hbig'; omega
    have hcard_iso : cutwidth (gavrilGraph G).induced = cutwidth (gavrilSimpleGraph G) :=
      Iso.cutwidth_eq (gavrilGraph_iso G)
    rw [CutWidth, Set.mem_ofPred_eq]
    dsimp only
    rw [hcard_iso, cutwidth_le_iff]
    change (∃ π, cutwidthOfOrder (gavrilSimpleGraph G) π ≤ n * M + n * n - x.bound) ↔ _
    let V' : Finset (Fin (2 * n + M)) := Finset.univ.filter fun i => i.val < 2 * n
    let C : Finset (Fin (2 * n + M)) := Finset.univ.filter fun i => 2 * n ≤ i.val
    have hV'_card : V'.card = 2 * n := by
      refine (Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun j hj => ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)).trans
        (Finset.card_range (2 * n))
    have hC_card : C.card = M := by
      refine (Finset.card_bij (fun i _ => i.val - 2 * n)
        (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
        (fun i hi j hj h => Fin.ext (by
          have h1 := (Finset.mem_filter.mp hi).2
          have h2 := (Finset.mem_filter.mp hj).2
          omega))
        (fun j hj => ⟨⟨2 * n + j, by have := Finset.mem_range.mp hj; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩)).trans
        (Finset.card_range M)
    have hcard_disj : ∀ P : Finset (Fin (2 * n + M)),
        (P ∩ V').card + (Pᶜ ∩ V').card = 2 * n ∧ (P ∩ C).card + (Pᶜ ∩ C).card = M := by
      intro P
      have hdisj : ∀ T : Finset (Fin (2 * n + M)), Disjoint (P ∩ T) (Pᶜ ∩ T) := fun T =>
        Finset.disjoint_left.mpr fun i h1 h2 =>
          Finset.mem_compl.mp (Finset.mem_inter.mp h2).1 (Finset.mem_inter.mp h1).1
      constructor
      · rw [← Finset.card_union_of_disjoint (hdisj V'), ← Finset.union_inter_distrib_right,
          Finset.union_compl, Finset.univ_inter, hV'_card]
      · rw [← Finset.card_union_of_disjoint (hdisj C), ← Finset.union_inter_distrib_right,
          Finset.union_compl, Finset.univ_inter, hC_card]
    constructor
    · -- Soundness: `cutwidth (gavrilSimpleGraph G) ≤ n * M + n * n - x.bound → x ∈ SimpleMaxCut`
      rintro ⟨π, hπ⟩
      have hstep : ∀ k : ℕ, k < 2 * n + M →
          ((layoutPrefix π (k + 1)) ∩ V').card ≤ ((layoutPrefix π k) ∩ V').card + 1 := by
        intro k hk
        have hsub : layoutPrefix π (k + 1) ∩ V' ⊆ insert (π ⟨k, by simpa using hk⟩)
            (layoutPrefix π k ∩ V') := by
          intro v hv
          simp only [Finset.mem_inter, mem_layoutPrefix, Finset.mem_insert] at hv ⊢
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv.1 with hlt | heq
          · exact Or.inr ⟨hlt, hv.2⟩
          · left
            have : π.symm v = ⟨k, by simpa using hk⟩ := Fin.ext heq
            simpa using congrArg π this
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hreach : ∃ k ≤ 2 * n + M, ((layoutPrefix π k) ∩ V').card = n := by
        have h0 : ((layoutPrefix π 0) ∩ V').card = 0 := by simp
        have hend : ((layoutPrefix π (2 * n + M)) ∩ V').card = 2 * n := by
          have hpref : layoutPrefix π (2 * n + M) = Finset.univ := by
            simpa using layoutPrefix_card π
          rw [hpref, Finset.univ_inter, hV'_card]
        have haux : ∀ m ≤ 2 * n + M, n ≤ ((layoutPrefix π m) ∩ V').card →
            ∃ k ≤ m, ((layoutPrefix π k) ∩ V').card = n := by
          intro m hm
          induction m with
          | zero => intro h; omega
          | succ m ih =>
            intro hge
            by_cases hprev : n ≤ ((layoutPrefix π m) ∩ V').card
            · obtain ⟨k, hkm, hk⟩ := ih (by omega) hprev
              exact ⟨k, by omega, hk⟩
            · have hs := hstep m (by omega)
              exact ⟨m + 1, le_rfl, by omega⟩
        exact haux (2 * n + M) le_rfl (by omega)
      obtain ⟨k, hk, hkA⟩ := hreach
      set P := layoutPrefix π k
      have hcut_le : cutSize (gavrilSimpleGraph G) P ≤ n * M + n * n - x.bound :=
        (cutSize_layoutPrefix_le_cutwidthOfOrder (gavrilSimpleGraph G) π (by simpa using hk)).trans
          hπ
      rw [cutSize_gavrilSimpleGraph G P] at hcut_le
      obtain ⟨hAB_sum, hC_sum⟩ := hcard_disj P
      have hkB : (Pᶜ ∩ V').card = n := by omega
      set crossG := ((P ∩ V') ×ˢ (Pᶜ ∩ V')).filter fun p =>
        p.1.val < n ∧ p.2.val < n ∧
          G.adjBool (G.distinctVertices.getD p.1.val 0)
            (G.distinctVertices.getD p.2.val 0) = true
      have hcross_le : crossG.card ≤ n * n := by
        have h1 : crossG.card ≤ ((P ∩ V') ×ˢ (Pᶜ ∩ V')).card := Finset.card_filter_le _ _
        rw [Finset.card_product, hkA, hkB] at h1
        exact h1
      have hbound : x.bound ≤ crossG.card := by
        rw [hkA, hkB] at hcut_le
        have hmid : n * (Pᶜ ∩ C).card + (P ∩ C).card * n = n * M := by
          have h1 : n * (Pᶜ ∩ C).card + (P ∩ C).card * n =
              n * ((P ∩ C).card + (Pᶜ ∩ C).card) := by ring
          rw [h1, hC_sum]
        rw [hmid] at hcut_le
        omega
      let S : Finset { v // v ∈ G.vertices } :=
        Finset.univ.filter fun u => (⟨(G.vertexEquiv.symm u).val, by omega⟩ : Fin (2 * n + M)) ∈ P
      refine ⟨S, hbound.trans ?_⟩
      refine Finset.card_le_card_of_injOn
        (fun p : Fin (2 * n + M) × Fin (2 * n + M) =>
          (G.vertexEquiv ⟨p.1.val % n, Nat.mod_lt _ hn_pos⟩,
           G.vertexEquiv ⟨p.2.val % n, Nat.mod_lt _ hn_pos⟩))
        ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, crossG, Finset.mem_filter, Finset.mem_product, Finset.mem_inter,
          Finset.mem_compl, Graph.adjBool_eq_true_iff] at hp
        obtain ⟨⟨⟨hp1P, _⟩, ⟨hp2Pc, _⟩⟩, h1lt, h2lt, hadj⟩ := hp
        simp only [Finset.mem_coe, SimpleGraph.mem_interedges_iff, Finset.mem_compl, S,
          Finset.mem_filter, Finset.mem_univ, true_and, Graph.induced_adj]
        have hm1 : p.1.val % n = p.1.val := Nat.mod_eq_of_lt h1lt
        have hm2 : p.2.val % n = p.2.val := Nat.mod_eq_of_lt h2lt
        refine ⟨?_, ?_, ?_⟩
        · simp only [Equiv.symm_apply_apply, hm1]
          exact hp1P
        · simp only [Equiv.symm_apply_apply, hm2]
          exact hp2Pc
        · rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
          simpa [hm1, hm2] using hadj
      · intro p hp q hq heq
        simp only [Finset.mem_coe, crossG, Finset.mem_filter] at hp hq
        simp only [Prod.mk.injEq] at heq
        have h1 := congrArg Fin.val (G.vertexEquiv.injective heq.1)
        have h2 := congrArg Fin.val (G.vertexEquiv.injective heq.2)
        dsimp only at h1 h2
        rw [Nat.mod_eq_of_lt hp.2.1, Nat.mod_eq_of_lt hq.2.1] at h1
        rw [Nat.mod_eq_of_lt hp.2.2.1, Nat.mod_eq_of_lt hq.2.2.1] at h2
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · -- Completeness: `x ∈ SimpleMaxCut → cutwidth (gavrilSimpleGraph G) ≤ n * M + n * n - x.bound`
      rintro ⟨S, hS⟩
      let S_idx : Finset (Fin (2 * n + M)) :=
        S.map ⟨fun u => ⟨(G.vertexEquiv.symm u).val, by have := (G.vertexEquiv.symm u).isLt; omega⟩,
          fun u₁ u₂ h => G.vertexEquiv.symm.injective (Fin.ext (Fin.mk.inj h))⟩
      have hS_sub : S_idx ⊆ V' := by
        intro i hi
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le (G.vertexEquiv.symm u).isLt (by omega)⟩
      have hS_le : S_idx.card ≤ n := by
        rw [Finset.card_map]
        have hcard : Fintype.card { v // v ∈ G.vertices } = n := by
          rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
        have hle := Finset.card_le_univ S
        rwa [hcard] at hle
      let pad : Finset (Fin (2 * n + M)) :=
        (Finset.univ : Finset (Fin (n - S_idx.card))).map
          ⟨fun j : Fin (n - S_idx.card) =>
              (⟨n + j.val, by have := j.isLt; omega⟩ : Fin (2 * n + M)),
            fun a b h => Fin.ext (by have := congrArg Fin.val h; exact Nat.add_left_cancel this)⟩
      have hpad_sub : pad ⊆ V' := by
        intro i hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : n + j.val < 2 * n := by have := j.isLt; omega
          exact this⟩
      have hpad_disj : Disjoint S_idx pad := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hi1
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi2
        have hlt := (G.vertexEquiv.symm u).isLt
        have := Fin.mk.inj hj
        omega
      let A0 : Finset (Fin (2 * n + M)) := S_idx ∪ pad
      have hA0_sub : A0 ⊆ V' := Finset.union_subset hS_sub hpad_sub
      have hA0_card : A0.card = n := by
        have hpad_card : pad.card = n - S_idx.card := by
          rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_union_of_disjoint hpad_disj, hpad_card]
        omega
      let B0 : Finset (Fin (2 * n + M)) := V' \ A0
      have hB0_card : B0.card = n := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA0_sub, hV'_card, hA0_card]; omega
      -- Order: `A0` (size `n`), then `C` (size `M`), then `B0` (size `n`)
      let eA : Fin n ≃ A0 := (Fintype.equivFinOfCardEq (by simpa using hA0_card)).symm
      let eC : Fin M ≃ C := (Fintype.equivFinOfCardEq (by simpa using hC_card)).symm
      let eB : Fin n ≃ B0 := (Fintype.equivFinOfCardEq (by simpa using hB0_card)).symm
      have hAC : Disjoint A0 C := Finset.disjoint_left.mpr fun i hi1 hi2 => by
        have h1 := (Finset.mem_filter.mp (hA0_sub hi1)).2
        have h2 := (Finset.mem_filter.mp hi2).2
        omega
      have hAB : Disjoint A0 B0 := Finset.disjoint_sdiff
      have hCB : Disjoint C B0 := Finset.disjoint_left.mpr fun i hi1 hi2 => by
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp (Finset.sdiff_subset hi2)).2
        omega
      let f : Fin (2 * n + M) → Fin (2 * n + M) := fun i =>
        if h1 : i.val < n then (eA ⟨i.val, h1⟩).1
        else if h2 : i.val < n + M then (eC ⟨i.val - n, by omega⟩).1
        else (eB ⟨i.val - (n + M), by omega⟩).1
      have hfinj : Function.Injective f := by
        intro i j hij
        dsimp only [f] at hij
        split_ifs at hij with hi1 hj1 hj2 hi2 hj1' hj2'
        · have := eA.injective (Subtype.ext hij); exact Fin.ext (Fin.mk.inj this)
        · exact absurd (hij ▸ (eA _).2) (Finset.disjoint_right.mp hAC (eC _).2)
        · exact absurd (hij ▸ (eA _).2) (Finset.disjoint_right.mp hAB (eB _).2)
        · exact absurd (hij ▸ (eC _).2) (Finset.disjoint_left.mp hAC (eA _).2)
        · have := eC.injective (Subtype.ext hij)
          have := Fin.mk.inj this
          exact Fin.ext (by omega)
        · exact absurd (hij ▸ (eC _).2) (Finset.disjoint_right.mp hCB (eB _).2)
        · exact absurd (hij ▸ (eB _).2) (Finset.disjoint_left.mp hAB (eA _).2)
        · exact absurd (hij ▸ (eB _).2) (Finset.disjoint_left.mp hCB (eC _).2)
        · have := eB.injective (Subtype.ext hij)
          have := Fin.mk.inj this
          exact Fin.ext (by omega)
      let π : Fin (Fintype.card (Fin (2 * n + M))) ≃ Fin (2 * n + M) :=
        (finCongr (Fintype.card_fin _)).trans
          (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj))
      have hfv_all : ∀ v : Fin (2 * n + M),
          f ⟨(π.symm v).val, (π.symm v).isLt.trans_eq (Fintype.card_fin _)⟩ = v := by
        intro v
        have h1 := π.apply_symm_apply v
        simp only [π, Equiv.trans_apply, finCongr_apply, Equiv.ofBijective_apply] at h1
        exact h1
      have hxbM : x.bound ≤ M := by
        have : n * n ≤ M := by dsimp only [M]; nlinarith
        omega
      refine ⟨π, (cutwidthOfOrder_le_iff (gavrilSimpleGraph G) π).mpr fun k hk => ?_⟩
      rw [Fintype.card_fin] at hk
      change k ≤ 2 * n + M at hk
      rw [cutSize_gavrilSimpleGraph G (layoutPrefix π k)]
      set P := layoutPrefix π k
      obtain ⟨hAB_sum, hC_sum⟩ := hcard_disj P
      have hP_card : P.card = k := card_layoutPrefix π (by simpa using hk)
      by_cases hk1 : k < n
      · have hPV : P ⊆ A0 := by
          intro v hv
          have hlt : (π.symm v).val < k := mem_layoutPrefix.mp hv
          rw [← hfv_all v]
          simp [f, show (π.symm v).val < n by omega]
        have hPC : P ∩ C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
          Finset.disjoint_left.mp hAC (hPV (Finset.mem_inter.mp hv).1) (Finset.mem_inter.mp hv).2
        have hPA : (P ∩ V').card = k := by
          rw [Finset.inter_eq_left.mpr (hPV.trans hA0_sub), hP_card]
        have hCR : (Pᶜ ∩ C).card = M := by
          rw [hPC, Finset.card_empty, zero_add] at hC_sum; exact hC_sum
        have hPB : (Pᶜ ∩ V').card = 2 * n - k := by omega
        have hprod : (P ∩ V').card * (Pᶜ ∩ V').card ≤ n * n := by
          rw [hPA, hPB]
          set b := 2 * n - k
          have hab : k + b = 2 * n := by omega
          zify at hab ⊢
          nlinarith [sq_nonneg ((k : ℤ) - (b : ℤ))]
        rw [hPC, Finset.card_empty, zero_mul, add_zero, hCR]
        have hkm : (P ∩ V').card * M ≤ (n - 1) * M := by
          rw [hPA]; exact Nat.mul_le_mul_right M (by omega)
        have hsub : (n - 1) * M + n * n ≤ n * M + n * n - x.bound := by
          have : (n - 1) * M + M = n * M := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hn_pos]
          omega
        calc (P ∩ V').card * M + ((P ∩ V').card * (Pᶜ ∩ V').card - _)
            ≤ (n - 1) * M + (P ∩ V').card * (Pᶜ ∩ V').card :=
              Nat.add_le_add hkm (Nat.sub_le _ _)
          _ ≤ (n - 1) * M + n * n := Nat.add_le_add_left hprod _
          _ ≤ n * M + n * n - x.bound := hsub
      · by_cases hk2 : k ≤ n + M
        · have hA0_eq : P ∩ V' = A0 := by
            ext v
            simp only [Finset.mem_inter, P, mem_layoutPrefix]
            constructor
            · rintro ⟨hlt, hvV⟩
              rw [← hfv_all v] at hvV ⊢
              dsimp only [f] at hvV ⊢
              split_ifs at hvV ⊢ with h1 h2
              · exact (eA _).2
              · exfalso
                have hCmem := (eC ⟨(π.symm v).val - n, by omega⟩).2
                have hltV := (Finset.mem_filter.mp hvV).2
                have hgeC := (Finset.mem_filter.mp hCmem).2
                omega
              · omega
            · intro hvA
              refine ⟨?_, hA0_sub hvA⟩
              let idx0 : Fin (2 * n + M) := ⟨(eA.symm ⟨v, hvA⟩).val, by omega⟩
              have hfidx : f idx0 = v := by
                simp [f, idx0, (eA.symm ⟨v, hvA⟩).isLt]
              have hsymm : (π.symm v).val = idx0.val := by
                have : π ⟨idx0.val, by simp⟩ = v := by
                  simp only [π, Equiv.trans_apply, finCongr_apply, Equiv.ofBijective_apply]
                  exact hfidx
                have h2 := congrArg (fun x => (π.symm x).val) this
                simpa using h2.symm
              rw [hsymm]
              have := (eA.symm ⟨v, hvA⟩).isLt
              dsimp only [idx0]
              omega
          have hPV_card : (P ∩ V').card = n := by rw [hA0_eq, hA0_card]
          have hPB_card : (Pᶜ ∩ V').card = n := by omega
          have hcross_ge : x.bound ≤ (((P ∩ V') ×ˢ (Pᶜ ∩ V')).filter fun p =>
              p.1.val < n ∧ p.2.val < n ∧
                G.adjBool (G.distinctVertices.getD p.1.val 0)
                  (G.distinctVertices.getD p.2.val 0) = true).card := by
            refine hS.trans ?_
            refine Finset.card_le_card_of_injOn
              (fun p : { v // v ∈ G.vertices } × { v // v ∈ G.vertices } =>
                (⟨(G.vertexEquiv.symm p.1).val, by have := (G.vertexEquiv.symm p.1).isLt; omega⟩,
                 ⟨(G.vertexEquiv.symm p.2).val, by have := (G.vertexEquiv.symm p.2).isLt; omega⟩))
              ?_ ?_
            · intro p hp
              simp only [Finset.mem_coe, SimpleGraph.mem_interedges_iff, Finset.mem_compl,
                Finset.mem_filter, Finset.mem_product, Graph.adjBool_eq_true_iff, hA0_eq] at hp ⊢
              have h1 : (⟨(G.vertexEquiv.symm p.1).val,
                  by have := (G.vertexEquiv.symm p.1).isLt; omega⟩ : Fin (2 * n + M)) ∈ A0 :=
                Finset.mem_union_left pad (Finset.mem_map.mpr ⟨p.1, hp.1, rfl⟩)
              have h2 : (⟨(G.vertexEquiv.symm p.2).val,
                  by have := (G.vertexEquiv.symm p.2).isLt; omega⟩ : Fin (2 * n + M)) ∈
                  Pᶜ ∩ V' := by
                refine Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr fun hP2 => ?_,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have := (G.vertexEquiv.symm p.2).isLt; dsimp only; omega⟩⟩
                have hA2 : (⟨(G.vertexEquiv.symm p.2).val,
                    by have := (G.vertexEquiv.symm p.2).isLt; omega⟩ : Fin (2 * n + M)) ∈ A0 := by
                  rw [← hA0_eq]; exact Finset.mem_inter.mpr ⟨hP2,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      have := (G.vertexEquiv.symm p.2).isLt; dsimp only; omega⟩⟩
                rcases Finset.mem_union.mp hA2 with hS2 | hpad2
                · obtain ⟨u, hu, hu2⟩ := Finset.mem_map.mp hS2
                  have : u = p.2 := G.vertexEquiv.symm.injective (Fin.ext (Fin.mk.inj hu2))
                  exact hp.2.1 (this ▸ hu)
                · obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hpad2
                  have hlt2 := (G.vertexEquiv.symm p.2).isLt
                  have := Fin.mk.inj hj; omega
              refine ⟨⟨h1, h2⟩, (G.vertexEquiv.symm p.1).isLt, (G.vertexEquiv.symm p.2).isLt, ?_⟩
              rw [← Graph.vertexEquiv_apply G (G.vertexEquiv.symm p.1),
                ← Graph.vertexEquiv_apply G (G.vertexEquiv.symm p.2),
                Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              exact hp.2.2
            · intro p₁ _ p₂ _ h
              simp only [Prod.mk.injEq, Fin.mk.injEq] at h
              exact Prod.ext (G.vertexEquiv.symm.injective (Fin.ext h.1))
                (G.vertexEquiv.symm.injective (Fin.ext h.2))
          have hmid : n * (Pᶜ ∩ C).card + (P ∩ C).card * n = n * M := by
            have h1 : n * (Pᶜ ∩ C).card + (P ∩ C).card * n =
                n * ((P ∩ C).card + (Pᶜ ∩ C).card) := by ring
            rw [h1, hC_sum]
          change (P ∩ V').card * (Pᶜ ∩ C).card + (P ∩ C).card * (Pᶜ ∩ V').card +
            ((P ∩ V').card * (Pᶜ ∩ V').card -
              (((P ∩ V') ×ˢ (Pᶜ ∩ V')).filter fun p =>
                p.1.val < n ∧ p.2.val < n ∧
                  G.adjBool (G.distinctVertices.getD p.1.val 0)
                    (G.distinctVertices.getD p.2.val 0) = true).card) ≤
            n * M + n * n - x.bound
          rw [hPV_card, hPB_card, hmid]
          omega
        · -- `n + M < k ≤ 2 * n + M`: all of `A0` and `C` are in `P`, so `Pᶜ ⊆ B0`
          have hPc_sub : Pᶜ ⊆ B0 := by
            intro v hv
            have hge : k ≤ (π.symm v).val := by
              have := Finset.mem_compl.mp hv
              rw [mem_layoutPrefix] at this
              omega
            rw [← hfv_all v]
            dsimp only [f]
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            exact (eB _).2
          have hCR : Pᶜ ∩ C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
            Finset.disjoint_right.mp hCB (hPc_sub (Finset.mem_inter.mp hv).1)
              (Finset.mem_inter.mp hv).2
          have hCL : (P ∩ C).card = M := by
            rw [hCR, Finset.card_empty, add_zero] at hC_sum; exact hC_sum
          have hPB : (Pᶜ ∩ V').card = 2 * n + M - k := by
            rw [Finset.inter_eq_left.mpr (hPc_sub.trans Finset.sdiff_subset), Finset.card_compl,
              Fintype.card_fin, hP_card]
          have hPA : (P ∩ V').card = k - M := by omega
          have hprod : (P ∩ V').card * (Pᶜ ∩ V').card ≤ n * n := by
            rw [hPA, hPB]
            set a := k - M
            set b := 2 * n + M - k
            have hab : a + b = 2 * n := by omega
            zify at hab ⊢
            nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
          rw [hCR, Finset.card_empty, mul_zero, zero_add, hCL]
          have hkm : M * (Pᶜ ∩ V').card ≤ (n - 1) * M := by
            rw [hPB, Nat.mul_comm]
            exact Nat.mul_le_mul_right M (by omega)
          have hsub : (n - 1) * M + n * n ≤ n * M + n * n - x.bound := by
            have : (n - 1) * M + M = n * M := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hn_pos]
            omega
          calc M * (Pᶜ ∩ V').card + ((P ∩ V').card * (Pᶜ ∩ V').card - _)
              ≤ (n - 1) * M + (P ∩ V').card * (Pᶜ ∩ V').card :=
                Nat.add_le_add hkm (Nat.sub_le _ _)
            _ ≤ (n - 1) * M + n * n := Nat.add_le_add_left hprod _
            _ ≤ n * M + n * n - x.bound := hsub

/-- `SimpleMaxCut` reduces in polynomial time to `CutWidth`. -/
theorem polyTimeReducible_SimpleMaxCut_CutWidth :
    PolyTimeReducible encSimpleMaxCut encCutWidth SimpleMaxCut CutWidth :=
  ⟨toCutWidth, computableInPolyTime_toCutWidth, fun x => (toCutWidth_mem_iff x).symm⟩

/-- **Unconditional NP-hardness of `CutWidth` on simple graphs** under standard Lean axioms. -/
theorem CutWidth_npHard : NPHard encCutWidth CutWidth :=
  SimpleMaxCut_npHard.trans polyTimeReducible_SimpleMaxCut_CutWidth

end GavrilReduction

end CslibFrontier.Complexity
