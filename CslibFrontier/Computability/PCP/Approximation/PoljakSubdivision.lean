/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Mathlib.Combinatorics.SimpleGraph.Clique

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith

/-!
# Poljak `2`-subdivision and linear-edge padding for triangle-free vertex cover

Given a base vertex bound `N₀`, an edge-budget parameter `E_max`, and a duplicate-free list `U₀` of
ordered pairs `(u, v)` (`u < v < N₀`) of length `e₀ = U₀.length ≤ E_max`, the padded graph
`Cslib.Complexity.poljakPaddedGraph N₀ E_max U₀` subdivides every edge of `U₀` twice
and appends `e₀` disjoint copies of `K₂` together with `2 * (E_max - e₀)` disjoint copies of `P₃`,
yielding a triangle-free graph without isolated vertices whose edge count is `4 * E_max` and whose
minimum vertex cover shifts by `2 * E_max`.

## Main definitions

* `Cslib.Complexity.poljakPaddedGraph`: Poljak `2`-subdivision with `K₂` and `P₃` padding.

## Main results

* `Cslib.Complexity.isPolyTime_poljakPaddedGraph`: polynomial-time computability.
* `Cslib.Complexity.card_edgeFinset_poljakPaddedGraph`: exact edge count `4 * E_max`.
* `Cslib.Complexity.cliqueFree_poljakPaddedGraph`: triangle-freeness (`CliqueFree 3`).
* `Cslib.Complexity.no_isolated_poljakPaddedGraph`: absence of isolated vertices.
* `Cslib.Complexity.vertexCoverNum_poljakPaddedGraph_le`,
  `Cslib.Complexity.exists_cover_le_vertexCoverNum_poljakPaddedGraph`: vertex-cover completeness and
  soundness bounds.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

private def subEdges (N₀ : ℕ) (U₀ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  U₀.zipIdx.flatMap fun p =>
    [(p.1.1, N₀ + 2 * p.2), (p.1.2, N₀ + 2 * p.2 + 1), (N₀ + 2 * p.2, N₀ + 2 * p.2 + 1)]

private def k2Edges (baseK2 a : ℕ) : List (ℕ × ℕ) :=
  (List.range a).map fun i => (baseK2 + 2 * i, baseK2 + 2 * i + 1)

private def p3Edges (baseP3 b : ℕ) : List (ℕ × ℕ) :=
  (List.range b).flatMap fun j =>
    [(baseP3 + 3 * j, baseP3 + 3 * j + 1), (baseP3 + 3 * j + 1, baseP3 + 3 * j + 2)]

/-- Poljak `2`-subdivision of an ordered edge list `U₀` on `[0, N₀)`, padded with `|U₀|` copies of
`K₂` and `2 * (E_max - |U₀|)` copies of `P₃` to produce a triangle-free graph with `4 * E_max`
edges. -/
def poljakPaddedGraph (N₀ E_max : ℕ) (U₀ : List (ℕ × ℕ)) : Cslib.Complexity.Graph :=
  let e₀ := U₀.length
  let a := e₀
  let b := 2 * (E_max - e₀)
  let baseK2 := N₀ + 2 * e₀
  let baseP3 := baseK2 + 2 * a
  let V_tot := baseP3 + 3 * b
  ⟨(List.range V_tot).map fun v => v,
    (subEdges N₀ U₀ ++ k2Edges baseK2 a) ++ p3Edges baseP3 b⟩

/-- Polynomial-time computability of `poljakPaddedGraph` under unary size bounds `fN, fE` and
binary-encoded edge list `fU`. -/
theorem isPolyTime_poljakPaddedGraph {α : Type} {encIn : α ↪ List Bool}
    {fN fE : α → ℕ} {fU : α → List (ℕ × ℕ)}
    (hfN : ComputableInPolyTime fN encIn encUnary)
    (hfE : ComputableInPolyTime fE encIn encUnary)
    (hfU : ComputableInPolyTime fU encIn (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x => poljakPaddedGraph (fN x) (fE x) (fU x)) encIn encGraph := by
  have he₀ : ComputableInPolyTime (fun x => (fU x).length) encIn encUnary :=
    (length_list (encPair encNat encNat)).comp hfU
  have hb : ComputableInPolyTime (fun x => 2 * (fE x - (fU x).length)) encIn encUnary := by
    fun_prop
  have hbaseK2 : ComputableInPolyTime (fun x => fN x + 2 * (fU x).length) encIn encUnary := by
    fun_prop
  have hbaseP3 : ComputableInPolyTime
      (fun x => (fN x + 2 * (fU x).length) + 2 * (fU x).length) encIn encUnary := by
    fun_prop
  have hVtot : ComputableInPolyTime
      (fun x => ((fN x + 2 * (fU x).length) + 2 * (fU x).length) +
        3 * (2 * (fE x - (fU x).length))) encIn encUnary := by
    fun_prop
  have hverts : ComputableInPolyTime
      (fun x => (poljakPaddedGraph (fN x) (fE x) (fU x)).vertices) encIn (encList encNat) := by
    change ComputableInPolyTime (fun x => (List.range _).map fun v => v) encIn (encList encNat)
    refine mapWithInput (range.comp hVtot) ?_
    exact unary_to_binary.comp (snd encIn encUnary)
  have hsub : ComputableInPolyTime (fun x => subEdges (fN x) (fU x))
      encIn (encList (encPair encNat encNat)) := by
    unfold subEdges
    refine flatMapWithInput ((zipIdx (encPair encNat encNat)).comp hfU) ?_
    let encQ := encPair encIn (encPair (encPair encNat encNat) encUnary)
    have hN : ComputableInPolyTime (fun q : α × ((ℕ × ℕ) × ℕ) => fN q.1) encQ encUnary :=
      hfN.comp (fst _ _)
    have hu : ComputableInPolyTime (fun q : α × ((ℕ × ℕ) × ℕ) => q.2.1.1) encQ encNat :=
      (snd _ _).fst'.fst'
    have hv : ComputableInPolyTime (fun q : α × ((ℕ × ℕ) × ℕ) => q.2.1.2) encQ encNat :=
      (snd _ _).fst'.snd'
    have hk : ComputableInPolyTime (fun q : α × ((ℕ × ℕ) × ℕ) => q.2.2) encQ encUnary :=
      (snd _ _).snd'
    have hsL : ComputableInPolyTime (fun q : α × ((ℕ × ℕ) × ℕ) => fN q.1 + 2 * q.2.2)
        encQ encNat := unary_to_binary.comp (by fun_prop)
    have hsR : ComputableInPolyTime (fun q : α × ((ℕ × ℕ) × ℕ) => fN q.1 + 2 * q.2.2 + 1)
        encQ encNat := unary_to_binary.comp (by fun_prop)
    exact (hu.prod hsL).cons' ((hv.prod hsR).cons' ((hsL.prod hsR).cons' (const [])))
  have hk2 : ComputableInPolyTime
      (fun x => k2Edges (fN x + 2 * (fU x).length) (fU x).length)
      encIn (encList (encPair encNat encNat)) := by
    unfold k2Edges
    refine mapWithInput (range.comp he₀) ?_
    let encQ := encPair encIn encUnary
    have hbK : ComputableInPolyTime (fun q : α × ℕ => fN q.1 + 2 * (fU q.1).length)
        encQ encUnary := hbaseK2.comp (fst _ _)
    have hi : ComputableInPolyTime (fun q : α × ℕ => q.2) encQ encUnary := snd _ _
    have hL : ComputableInPolyTime (fun q : α × ℕ => (fN q.1 + 2 * (fU q.1).length) + 2 * q.2)
        encQ encNat := unary_to_binary.comp (by fun_prop)
    have hR : ComputableInPolyTime (fun q : α × ℕ => (fN q.1 + 2 * (fU q.1).length) + 2 * q.2 + 1)
        encQ encNat := unary_to_binary.comp (by fun_prop)
    exact hL.prod hR
  have hp3 : ComputableInPolyTime
      (fun x => p3Edges ((fN x + 2 * (fU x).length) + 2 * (fU x).length)
        (2 * (fE x - (fU x).length)))
      encIn (encList (encPair encNat encNat)) := by
    unfold p3Edges
    refine flatMapWithInput (range.comp hb) ?_
    let encQ := encPair encIn encUnary
    have hbP : ComputableInPolyTime
        (fun q : α × ℕ => (fN q.1 + 2 * (fU q.1).length) + 2 * (fU q.1).length)
        encQ encUnary := hbaseP3.comp (fst _ _)
    have hj : ComputableInPolyTime (fun q : α × ℕ => q.2) encQ encUnary := snd _ _
    have h0 : ComputableInPolyTime
        (fun q : α × ℕ => ((fN q.1 + 2 * (fU q.1).length) + 2 * (fU q.1).length) + 3 * q.2)
        encQ encNat := unary_to_binary.comp (by fun_prop)
    have h1 : ComputableInPolyTime
        (fun q : α × ℕ => ((fN q.1 + 2 * (fU q.1).length) + 2 * (fU q.1).length) + 3 * q.2 + 1)
        encQ encNat := unary_to_binary.comp (by fun_prop)
    have h2 : ComputableInPolyTime
        (fun q : α × ℕ => ((fN q.1 + 2 * (fU q.1).length) + 2 * (fU q.1).length) + 3 * q.2 + 2)
        encQ encNat := unary_to_binary.comp (by fun_prop)
    exact (h0.prod h1).cons' ((h1.prod h2).cons' (const []))
  have hedges : ComputableInPolyTime
      (fun x => (poljakPaddedGraph (fN x) (fE x) (fU x)).edges)
      encIn (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp
      (((listAppend (encPair encNat encNat)).comp (hsub.prod hk2)).prod hp3)
  convert encGraph_mk_polyTime hverts hedges using 1

private lemma mem_subEdges_iff {N₀ : ℕ} {U₀ : List (ℕ × ℕ)} {q : ℕ × ℕ} :
    q ∈ subEdges N₀ U₀ ↔
      ∃ (k : ℕ) (hk : k < U₀.length),
        q = (U₀[k].1, N₀ + 2 * k) ∨
        q = (U₀[k].2, N₀ + 2 * k + 1) ∨
        q = (N₀ + 2 * k, N₀ + 2 * k + 1) := by
  simp only [subEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨uv, k⟩, hmem, hq⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hmem
    obtain ⟨hk, huv⟩ := hmem
    simp only at hk huv
    subst huv
    exact ⟨k, hk, hq⟩
  · rintro ⟨k, hk, hq⟩
    refine ⟨(U₀[k], k), ?_, hq⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
    exact ⟨hk, rfl⟩

private lemma mem_k2Edges_iff {baseK2 a : ℕ} {q : ℕ × ℕ} :
    q ∈ k2Edges baseK2 a ↔ ∃ i < a, q = (baseK2 + 2 * i, baseK2 + 2 * i + 1) := by
  simp only [k2Edges, List.mem_map, List.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩

private lemma mem_p3Edges_iff {baseP3 b : ℕ} {q : ℕ × ℕ} :
    q ∈ p3Edges baseP3 b ↔
      ∃ j < b, q = (baseP3 + 3 * j, baseP3 + 3 * j + 1) ∨
        q = (baseP3 + 3 * j + 1, baseP3 + 3 * j + 2) := by
  simp only [p3Edges, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]

private lemma length_subEdges (N₀ : ℕ) (U₀ : List (ℕ × ℕ)) :
    (subEdges N₀ U₀).length = 3 * U₀.length := by
  simp [subEdges, List.length_flatMap, List.map_const', Nat.mul_comm]

private lemma length_k2Edges (baseK2 a : ℕ) : (k2Edges baseK2 a).length = a := by
  simp [k2Edges]

private lemma length_p3Edges (baseP3 b : ℕ) : (p3Edges baseP3 b).length = 2 * b := by
  simp [p3Edges, List.length_flatMap, List.map_const', Nat.mul_comm]

private lemma nodup_subEdges {N₀ : ℕ} {U₀ : List (ℕ × ℕ)}
    (hU : ∀ e ∈ U₀, e.1 < e.2 ∧ e.2 < N₀) :
    (subEdges N₀ U₀).Nodup := by
  rw [subEdges, List.nodup_flatMap]
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
    obtain ⟨hk, huv⟩ := hp
    have hlt := hU U₀[p.2] (List.getElem_mem hk)
    rw [huv] at hlt
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq,
      List.nodup_nil, and_true, not_false_eq_true]
    omega
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro q hqi hqj
    simp only [List.getElem_zipIdx, Nat.zero_add, List.mem_cons, List.not_mem_nil,
      or_false] at hqi hqj
    rcases hqi with rfl | rfl | rfl <;> rcases hqj with h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> omega

private lemma nodup_k2Edges (baseK2 a : ℕ) : (k2Edges baseK2 a).Nodup := by
  rw [k2Edges]
  refine List.nodup_range.map fun i j h => ?_
  simp only [Prod.mk.injEq] at h
  omega

private lemma nodup_p3Edges (baseP3 b : ℕ) : (p3Edges baseP3 b).Nodup := by
  rw [p3Edges, List.nodup_flatMap]
  refine ⟨fun j _ => by simp [Prod.mk.injEq], ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  dsimp only [Function.onFun]
  rw [List.disjoint_left]
  intro q hqi hqj
  simp only [List.getElem_range, List.mem_cons, List.not_mem_nil, or_false] at hqi hqj
  rcases hqi with rfl | rfl <;> rcases hqj with h | h <;>
    simp only [Prod.mk.injEq] at h <;> omega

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
    · have h1' : p.1 = q.2 := congrArg Subtype.val h1
      have h2' : p.2 = q.1 := congrArg Subtype.val h2
      omega
  · refine Sym2.ind (fun u w he' => ?_) e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Graph.induced_adj,
      Graph.toSimpleGraph_adj] at he'
    rcases he'.2 with h | h
    · exact ⟨(u.1, w.1), List.mem_toFinset.2 h, rfl⟩
    · exact ⟨(w.1, u.1), List.mem_toFinset.2 h, Sym2.eq_swap⟩

private lemma vertices_poljakPaddedGraph (N₀ E_max : ℕ) (U₀ : List (ℕ × ℕ)) :
    (poljakPaddedGraph N₀ E_max U₀).vertices =
      List.range (N₀ + 2 * U₀.length + 2 * U₀.length + 3 * (2 * (E_max - U₀.length))) := by
  simp [poljakPaddedGraph]

private lemma edges_ordered_poljakPaddedGraph {N₀ E_max : ℕ} {U₀ : List (ℕ × ℕ)}
    (hU : ∀ e ∈ U₀, e.1 < e.2 ∧ e.2 < N₀) :
    ∀ p ∈ (poljakPaddedGraph N₀ E_max U₀).edges,
      p.1 < p.2 ∧
        p.2 < N₀ + 2 * U₀.length + 2 * U₀.length + 3 * (2 * (E_max - U₀.length)) := by
  intro p hp
  simp only [poljakPaddedGraph, List.mem_append] at hp
  rcases hp with (hsub | hk2) | hp3
  · obtain ⟨k, hk, hq⟩ := mem_subEdges_iff.1 hsub
    have hlt := hU U₀[k] (List.getElem_mem hk)
    rcases hq with rfl | rfl | rfl <;> omega
  · obtain ⟨i, hi, rfl⟩ := mem_k2Edges_iff.1 hk2; omega
  · obtain ⟨j, hj, rfl | rfl⟩ := mem_p3Edges_iff.1 hp3 <;> omega

private lemma edges_nodup_poljakPaddedGraph {N₀ E_max : ℕ} {U₀ : List (ℕ × ℕ)}
    (hU : ∀ e ∈ U₀, e.1 < e.2 ∧ e.2 < N₀) :
    (poljakPaddedGraph N₀ E_max U₀).edges.Nodup := by
  dsimp only [poljakPaddedGraph]
  have hdisj1 : List.Disjoint (subEdges N₀ U₀) (k2Edges (N₀ + 2 * U₀.length) U₀.length) := by
    intro q h1 h2
    obtain ⟨k, hk, rfl | rfl | rfl⟩ := mem_subEdges_iff.1 h1 <;>
      obtain ⟨i, hi, h⟩ := mem_k2Edges_iff.1 h2 <;>
      simp only [Prod.mk.injEq] at h <;> omega
  have hnd12 : (subEdges N₀ U₀ ++ k2Edges (N₀ + 2 * U₀.length) U₀.length).Nodup :=
    List.nodup_append.2 ⟨nodup_subEdges hU, nodup_k2Edges _ _,
      fun a ha b hb hab => hdisj1 ha (hab ▸ hb)⟩
  refine List.nodup_append.2 ⟨hnd12, nodup_p3Edges _ _, ?_⟩
  intro q h12 r h3 hqr
  subst hqr
  obtain ⟨j, hj, h3' | h3'⟩ := mem_p3Edges_iff.1 h3
  · rw [List.mem_append] at h12
    rcases h12 with h1 | h2
    · obtain ⟨k, hk, rfl | rfl | rfl⟩ := mem_subEdges_iff.1 h1 <;>
        simp only [Prod.mk.injEq] at h3' <;> omega
    · obtain ⟨i, hi, rfl⟩ := mem_k2Edges_iff.1 h2
      simp only [Prod.mk.injEq] at h3'; omega
  · rw [List.mem_append] at h12
    rcases h12 with h1 | h2
    · obtain ⟨k, hk, rfl | rfl | rfl⟩ := mem_subEdges_iff.1 h1 <;>
        simp only [Prod.mk.injEq] at h3' <;> omega
    · obtain ⟨i, hi, rfl⟩ := mem_k2Edges_iff.1 h2
      simp only [Prod.mk.injEq] at h3'; omega

/-- Exact edge count of `poljakPaddedGraph N₀ E_max U₀`: when `U₀` consists of ordered pairs in
`[0, N₀)` with `U₀.length ≤ E_max`, the induced simple graph has `4 * E_max` edges. -/
theorem card_edgeFinset_poljakPaddedGraph {N₀ E_max : ℕ} {U₀ : List (ℕ × ℕ)}
    (hU : ∀ e ∈ U₀, e.1 < e.2 ∧ e.2 < N₀) (hlen : U₀.length ≤ E_max) :
    (poljakPaddedGraph N₀ E_max U₀).induced.edgeFinset.card = 4 * E_max := by
  rw [card_edgeFinset_of_ordered_nodup (vertices_poljakPaddedGraph N₀ E_max U₀)
    (edges_ordered_poljakPaddedGraph hU) (edges_nodup_poljakPaddedGraph hU)]
  simp only [poljakPaddedGraph, List.length_append, length_subEdges, length_k2Edges,
    length_p3Edges]
  omega

private lemma adj_poljakPaddedGraph_cases {N₀ E_max : ℕ} {U₀ : List (ℕ × ℕ)}
    (hU : ∀ e ∈ U₀, e.1 < e.2 ∧ e.2 < N₀) {x y : ℕ}
    (hadj : (poljakPaddedGraph N₀ E_max U₀).toSimpleGraph.Adj x y) :
    let e₀ := U₀.length
    let baseK2 := N₀ + 2 * e₀
    let baseP3 := baseK2 + 2 * e₀
    (min x y, max x y) ∈ subEdges N₀ U₀ ∨
    (min x y, max x y) ∈ k2Edges baseK2 e₀ ∨
    (min x y, max x y) ∈ p3Edges baseP3 (2 * (E_max - e₀)) := by
  rw [Graph.toSimpleGraph_adj] at hadj
  have hmem : (min x y, max x y) ∈ (poljakPaddedGraph N₀ E_max U₀).edges := by
    rcases hadj.2 with h | h
    · have hlt := (edges_ordered_poljakPaddedGraph hU (x, y) h).1
      rwa [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    · have hlt := (edges_ordered_poljakPaddedGraph hU (y, x) h).1
      rwa [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
  simpa only [poljakPaddedGraph, List.mem_append, or_assoc] using hmem

/-- Every `poljakPaddedGraph N₀ E_max U₀` on ordered edges `< N₀` is triangle-free
(`CliqueFree 3`). -/
theorem cliqueFree_poljakPaddedGraph {N₀ E_max : ℕ} {U₀ : List (ℕ × ℕ)}
    (hU : ∀ e ∈ U₀, e.1 < e.2 ∧ e.2 < N₀) :
    (poljakPaddedGraph N₀ E_max U₀).induced.CliqueFree 3 := by
  intro t ht
  rw [SimpleGraph.isNClique_iff] at ht
  obtain ⟨hclq, hcard⟩ := ht
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 hcard
  have hadj_uv : (poljakPaddedGraph N₀ E_max U₀).toSimpleGraph.Adj u.1 v.1 :=
    hclq (by simp) (by simp) huv
  have hadj_uw : (poljakPaddedGraph N₀ E_max U₀).toSimpleGraph.Adj u.1 w.1 :=
    hclq (by simp) (by simp) huw
  have hadj_vw : (poljakPaddedGraph N₀ E_max U₀).toSimpleGraph.Adj v.1 w.1 :=
    hclq (by simp) (by simp) hvw
  set e₀ := U₀.length
  set baseK2 := N₀ + 2 * e₀
  set baseP3 := baseK2 + 2 * e₀
  have hblock (a b : ℕ) (h : (poljakPaddedGraph N₀ E_max U₀).toSimpleGraph.Adj a b) :
      (a < baseK2 ∧ b < baseK2 ∧ ¬ (a < N₀ ∧ b < N₀)) ∨
      (baseK2 ≤ a ∧ a < baseP3 ∧ baseK2 ≤ b ∧ b < baseP3 ∧
        (a - baseK2) % 2 ≠ (b - baseK2) % 2) ∨
      (baseP3 ≤ a ∧ baseP3 ≤ b ∧
        ((a - baseP3) % 3 = 1 ↔ (b - baseP3) % 3 ≠ 1)) := by
    rcases adj_poljakPaddedGraph_cases hU h with hs | hk | hp
    · obtain ⟨k, hk, hq⟩ := mem_subEdges_iff.1 hs
      have hlt := hU U₀[k] (List.getElem_mem hk)
      refine Or.inl ?_
      rcases hq with hq | hq | hq <;> simp only [Prod.mk.injEq] at hq <;> omega
    · obtain ⟨i, hi, hq⟩ := mem_k2Edges_iff.1 hk
      simp only [Prod.mk.injEq] at hq
      exact Or.inr (Or.inl (by omega))
    · obtain ⟨j, hj, hq | hq⟩ := mem_p3Edges_iff.1 hp <;>
        simp only [Prod.mk.injEq] at hq <;> refine Or.inr (Or.inr ?_) <;> omega
  rcases hblock u.1 v.1 hadj_uv with huv1 | huv2 | huv3
  · rcases hblock u.1 w.1 hadj_uw with huw1 | huw2 | huw3
    · rcases hblock v.1 w.1 hadj_vw with hvw1 | hvw2 | hvw3
      · have hsub_pair (a b : ℕ) (ha : a < baseK2) (hb : b < baseK2)
            (h : (poljakPaddedGraph N₀ E_max U₀).toSimpleGraph.Adj a b) :
            (min a b, max a b) ∈ subEdges N₀ U₀ := by
          rcases adj_poljakPaddedGraph_cases hU h with hs | hk | hp
          · exact hs
          · obtain ⟨i, hi, hq⟩ := mem_k2Edges_iff.1 hk
            simp only [Prod.mk.injEq] at hq; omega
          · obtain ⟨j, hj, hq | hq⟩ := mem_p3Edges_iff.1 hp <;>
              simp only [Prod.mk.injEq] at hq <;> omega
        obtain ⟨k1, hk1, hq1⟩ := mem_subEdges_iff.1 (hsub_pair u.1 v.1 huv1.1 huv1.2.1 hadj_uv)
        obtain ⟨k2, hk2, hq2⟩ := mem_subEdges_iff.1 (hsub_pair u.1 w.1 huw1.1 huw1.2.1 hadj_uw)
        obtain ⟨k3, hk3, hq3⟩ := mem_subEdges_iff.1 (hsub_pair v.1 w.1 hvw1.1 hvw1.2.1 hadj_vw)
        have hlt1 := hU U₀[k1] (List.getElem_mem hk1)
        have hlt2 := hU U₀[k2] (List.getElem_mem hk2)
        have hlt3 := hU U₀[k3] (List.getElem_mem hk3)
        rcases hq1 with hq1 | hq1 | hq1 <;>
          rcases hq2 with hq2 | hq2 | hq2 <;>
          rcases hq3 with hq3 | hq3 | hq3 <;>
          simp only [Prod.mk.injEq] at hq1 hq2 hq3 <;>
          (try omega) <;>
          (have hk_eq : k1 = k2 ∧ k2 = k3 := by omega
           rcases hk_eq with ⟨rfl, rfl⟩
           omega)
      · omega
      · omega
    · omega
    · omega
  · rcases hblock u.1 w.1 hadj_uw with huw1 | huw2 | huw3
    · omega
    · rcases hblock v.1 w.1 hadj_vw with hvw1 | hvw2 | hvw3
      · omega
      · omega
      · omega
    · omega
  · rcases hblock u.1 w.1 hadj_uw with huw1 | huw2 | huw3
    · omega
    · omega
    · rcases hblock v.1 w.1 hadj_vw with hvw1 | hvw2 | hvw3
      · omega
      · omega
      · tauto

/-- If every vertex `x < N₀` is incident to at least one pair in `U₀`, then
`poljakPaddedGraph N₀ E_max U₀` has no isolated declared vertices. -/
theorem no_isolated_poljakPaddedGraph {N₀ E_max : ℕ} {U₀ : List (ℕ × ℕ)}
    (hU : ∀ e ∈ U₀, e.1 < e.2 ∧ e.2 < N₀)
    (hcov0 : ∀ x < N₀, ∃ e ∈ U₀, e.1 = x ∨ e.2 = x) :
    ∀ v : {v // v ∈ (poljakPaddedGraph N₀ E_max U₀).vertices},
      ∃ w : {v // v ∈ (poljakPaddedGraph N₀ E_max U₀).vertices},
        (poljakPaddedGraph N₀ E_max U₀).induced.Adj v w := by
  intro ⟨x, hx⟩
  rw [vertices_poljakPaddedGraph, List.mem_range] at hx
  set e₀ := U₀.length
  set baseK2 := N₀ + 2 * e₀
  set baseP3 := baseK2 + 2 * e₀
  set V_tot := baseP3 + 3 * (2 * (E_max - e₀))
  have hmem_v (y : ℕ) (hy : y < V_tot) : y ∈ (poljakPaddedGraph N₀ E_max U₀).vertices := by
    rw [vertices_poljakPaddedGraph, List.mem_range]; exact hy
  by_cases h0 : x < N₀
  · obtain ⟨e, he, hex⟩ := hcov0 x h0
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have hk_e0 : k < e₀ := hk
    have hlt := hU U₀[k] (List.getElem_mem hk)
    rcases hex with rfl | rfl
    · refine ⟨⟨N₀ + 2 * k, hmem_v _ (by omega)⟩, ?_⟩
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
      dsimp only
      refine ⟨by omega, Or.inl ?_⟩
      simp only [poljakPaddedGraph, List.mem_append]
      exact Or.inl (Or.inl (mem_subEdges_iff.2 ⟨k, hk, Or.inl rfl⟩))
    · refine ⟨⟨N₀ + 2 * k + 1, hmem_v _ (by omega)⟩, ?_⟩
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
      dsimp only
      refine ⟨by omega, Or.inl ?_⟩
      simp only [poljakPaddedGraph, List.mem_append]
      exact Or.inl (Or.inl (mem_subEdges_iff.2 ⟨k, hk, Or.inr (Or.inl rfl)⟩))
  · by_cases h1 : x < baseK2
    · set k := (x - N₀) / 2
      have hk : k < e₀ := by omega
      by_cases hpar : (x - N₀) % 2 = 0
      · have hx_eq : x = N₀ + 2 * k := by omega
        refine ⟨⟨N₀ + 2 * k + 1, hmem_v _ (by omega)⟩, ?_⟩
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; dsimp only; rw [hx_eq]
        refine ⟨by omega, Or.inl ?_⟩
        simp only [poljakPaddedGraph, List.mem_append]
        exact Or.inl (Or.inl (mem_subEdges_iff.2 ⟨k, hk, Or.inr (Or.inr rfl)⟩))
      · have hx_eq : x = N₀ + 2 * k + 1 := by omega
        refine ⟨⟨N₀ + 2 * k, hmem_v _ (by omega)⟩, ?_⟩
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; dsimp only; rw [hx_eq]
        refine ⟨by omega, Or.inr ?_⟩
        simp only [poljakPaddedGraph, List.mem_append]
        exact Or.inl (Or.inl (mem_subEdges_iff.2 ⟨k, hk, Or.inr (Or.inr rfl)⟩))
    · by_cases h2 : x < baseP3
      · set i := (x - baseK2) / 2
        have hi : i < e₀ := by omega
        by_cases hpar : (x - baseK2) % 2 = 0
        · have hx_eq : x = baseK2 + 2 * i := by omega
          refine ⟨⟨baseK2 + 2 * i + 1, hmem_v _ (by omega)⟩, ?_⟩
          rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; dsimp only; rw [hx_eq]
          refine ⟨by omega, Or.inl ?_⟩
          simp only [poljakPaddedGraph, List.mem_append]
          exact Or.inl (Or.inr (mem_k2Edges_iff.2 ⟨i, hi, rfl⟩))
        · have hx_eq : x = baseK2 + 2 * i + 1 := by omega
          refine ⟨⟨baseK2 + 2 * i, hmem_v _ (by omega)⟩, ?_⟩
          rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; dsimp only; rw [hx_eq]
          refine ⟨by omega, Or.inr ?_⟩
          simp only [poljakPaddedGraph, List.mem_append]
          exact Or.inl (Or.inr (mem_k2Edges_iff.2 ⟨i, hi, rfl⟩))
      · set j := (x - baseP3) / 3
        have hj : j < 2 * (E_max - e₀) := by omega
        by_cases hrem0 : (x - baseP3) % 3 = 0
        · have hx_eq : x = baseP3 + 3 * j := by omega
          refine ⟨⟨baseP3 + 3 * j + 1, hmem_v _ (by omega)⟩, ?_⟩
          rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; dsimp only; rw [hx_eq]
          refine ⟨by omega, Or.inl ?_⟩
          simp only [poljakPaddedGraph, List.mem_append]
          exact Or.inr (mem_p3Edges_iff.2 ⟨j, hj, Or.inl rfl⟩)
        · by_cases hrem1 : (x - baseP3) % 3 = 1
          · have hx_eq : x = baseP3 + 3 * j + 1 := by omega
            refine ⟨⟨baseP3 + 3 * j, hmem_v _ (by omega)⟩, ?_⟩
            rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; dsimp only; rw [hx_eq]
            refine ⟨by omega, Or.inr ?_⟩
            simp only [poljakPaddedGraph, List.mem_append]
            exact Or.inr (mem_p3Edges_iff.2 ⟨j, hj, Or.inl rfl⟩)
          · have hx_eq : x = baseP3 + 3 * j + 2 := by omega
            refine ⟨⟨baseP3 + 3 * j + 1, hmem_v _ (by omega)⟩, ?_⟩
            rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; dsimp only; rw [hx_eq]
            refine ⟨by omega, Or.inr ?_⟩
            simp only [poljakPaddedGraph, List.mem_append]
            exact Or.inr (mem_p3Edges_iff.2 ⟨j, hj, Or.inr rfl⟩)

/-- **Completeness of Poljak `2`-subdivision with `K₂` / `P₃` padding**: any vertex cover
`C₀ ⊆ [0, N₀)` of `U₀` lifts to a vertex cover of `poljakPaddedGraph N₀ E_max U₀` of size at most
`C₀.card + 2 * E_max`. -/
theorem vertexCoverNum_poljakPaddedGraph_le {N₀ E_max : ℕ} {U₀ : List (ℕ × ℕ)}
    (hU : ∀ e ∈ U₀, e.1 < e.2 ∧ e.2 < N₀) (hlen : U₀.length ≤ E_max)
    {C₀ : Finset ℕ} (hC₀_sub : ∀ x ∈ C₀, x < N₀)
    (hC₀_cov : ∀ e ∈ U₀, e.1 ∈ C₀ ∨ e.2 ∈ C₀) :
    (poljakPaddedGraph N₀ E_max U₀).vertexCoverNum ≤ C₀.card + 2 * E_max := by
  classical
  set e₀ := U₀.length
  set a := e₀
  set b := 2 * (E_max - e₀)
  set baseK2 := N₀ + 2 * e₀
  set baseP3 := baseK2 + 2 * a
  let C₁ : Finset ℕ := (Finset.univ : Finset (Fin e₀)).image fun k =>
    if U₀[k.val].1 ∈ C₀ then N₀ + 2 * k.val + 1 else N₀ + 2 * k.val
  let C₂ : Finset ℕ := (Finset.range a).image fun i => baseK2 + 2 * i
  let C₃ : Finset ℕ := (Finset.range b).image fun j => baseP3 + 3 * j + 1
  let C : Finset ℕ := C₀ ∪ C₁ ∪ C₂ ∪ C₃
  have hC_sub : ∀ v ∈ C, v ∈ (poljakPaddedGraph N₀ E_max U₀).vertices := by
    intro v hv
    rw [vertices_poljakPaddedGraph, List.mem_range]
    simp only [C, C₁, C₂, C₃, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      Finset.mem_range, true_and] at hv
    rcases hv with ((hv0 | ⟨k, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩
    · have := hC₀_sub v hv0; omega
    · have hk := k.isLt; split_ifs <;> omega
    · omega
    · omega
  have hC_cov : ∀ u ∈ (poljakPaddedGraph N₀ E_max U₀).vertices,
      ∀ v ∈ (poljakPaddedGraph N₀ E_max U₀).vertices,
      (poljakPaddedGraph N₀ E_max U₀).toSimpleGraph.Adj u v → u ∈ C ∨ v ∈ C := by
    intro u _ v _ hadj
    have hpair_symm {p q : ℕ} (hpq : min u v = p ∧ max u v = q) (h : p ∈ C ∨ q ∈ C) :
        u ∈ C ∨ v ∈ C := by
      rcases le_total u v with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hpq; rwa [hpq.1, hpq.2]
      · rw [min_eq_right hle, max_eq_left hle] at hpq
        rcases h with hp | hq
        · exact Or.inr (hpq.1 ▸ hp)
        · exact Or.inl (hpq.2 ▸ hq)
    rcases adj_poljakPaddedGraph_cases hU hadj with hs | hk | hp
    · obtain ⟨k, hk, hq⟩ := mem_subEdges_iff.1 hs
      let kf : Fin e₀ := ⟨k, hk⟩
      have he_cov := hC₀_cov U₀[k] (List.getElem_mem hk)
      rcases hq with hq | hq | hq
      · refine hpair_symm (Prod.mk.inj hq) ?_
        by_cases hu0 : U₀[k].1 ∈ C₀
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ hu0)))
        · refine Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.2 ⟨kf, Finset.mem_univ kf, ?_⟩))))
          simp [kf, hu0]
      · refine hpair_symm (Prod.mk.inj hq) ?_
        by_cases hu0 : U₀[k].1 ∈ C₀
        · refine Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.2 ⟨kf, Finset.mem_univ kf, ?_⟩))))
          simp [kf, hu0]
        · have hv0 : U₀[k].2 ∈ C₀ := he_cov.resolve_left hu0
          exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ hv0)))
      · refine hpair_symm (Prod.mk.inj hq) ?_
        by_cases hu0 : U₀[k].1 ∈ C₀
        · refine Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.2 ⟨kf, Finset.mem_univ kf, ?_⟩))))
          simp [kf, hu0]
        · refine Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.2 ⟨kf, Finset.mem_univ kf, ?_⟩))))
          simp [kf, hu0]
    · obtain ⟨i, hi, hq⟩ := mem_k2Edges_iff.1 hk
      refine hpair_symm (Prod.mk.inj hq) (Or.inl ?_)
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩))
    · obtain ⟨j, hj, hq | hq⟩ := mem_p3Edges_iff.1 hp
      · refine hpair_symm (Prod.mk.inj hq) (Or.inr ?_)
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)
      · refine hpair_symm (Prod.mk.inj hq) (Or.inl ?_)
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)
  have hcard_le : C.card ≤ C₀.card + 2 * E_max := by
    have h1 : C₁.card ≤ e₀ := Finset.card_image_le.trans (by simp)
    have h2 : C₂.card ≤ a := Finset.card_image_le.trans (by simp)
    have h3 : C₃.card ≤ b := Finset.card_image_le.trans (by simp)
    have h123 : C.card ≤ C₀.card + C₁.card + C₂.card + C₃.card := by
      dsimp only [C]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    omega
  have hk_le : C.card ≤ (poljakPaddedGraph N₀ E_max U₀).vertices.toFinset.card :=
    Finset.card_le_card fun v hv => List.mem_toFinset.2 (hC_sub v hv)
  have hmem : (⟨poljakPaddedGraph N₀ E_max U₀, C.card⟩ : VertexCoverInstance) ∈ VertexCover :=
    mem_VertexCover_iff_exists_card_le.2 ⟨hk_le, C, hC_sub, hC_cov, le_rfl⟩
  exact (Graph.vertexCoverNum_le_of_mem_VertexCover hmem).trans hcard_le

/-- **Soundness of Poljak `2`-subdivision with `K₂` / `P₃` padding**: from a minimum vertex cover of
`poljakPaddedGraph N₀ E_max U₀`, one can extract a vertex cover `C₀' ⊆ Finset.range N₀` of `U₀`
satisfying `C₀'.card + 2 * E_max ≤ (poljakPaddedGraph N₀ E_max U₀).vertexCoverNum`. -/
theorem exists_cover_le_vertexCoverNum_poljakPaddedGraph {N₀ E_max : ℕ} {U₀ : List (ℕ × ℕ)}
    (hU : ∀ e ∈ U₀, e.1 < e.2 ∧ e.2 < N₀) (hlen : U₀.length ≤ E_max) :
    ∃ C₀' : Finset ℕ,
      C₀' ⊆ Finset.range N₀ ∧
      (∀ e ∈ U₀, e.1 ∈ C₀' ∨ e.2 ∈ C₀') ∧
      C₀'.card + 2 * E_max ≤ (poljakPaddedGraph N₀ E_max U₀).vertexCoverNum := by
  classical
  set e₀ := U₀.length
  set a := e₀
  set b := 2 * (E_max - e₀)
  set baseK2 := N₀ + 2 * e₀
  set baseP3 := baseK2 + 2 * a
  set H := poljakPaddedGraph N₀ E_max U₀
  obtain ⟨C, _, hC_cov, hC_card⟩ :=
    mem_VertexCover_iff_mk.1 (Graph.vertexCoverNum_mem_VertexCover H)
  have hmem_H (x : ℕ) (hx : x < baseP3 + 3 * b) : x ∈ H.vertices := by
    rw [vertices_poljakPaddedGraph, List.mem_range]; exact hx
  have hadj_subL (k : ℕ) (hk : k < e₀) : H.toSimpleGraph.Adj U₀[k].1 (N₀ + 2 * k) := by
    have hlt := hU U₀[k] (List.getElem_mem hk)
    rw [Graph.toSimpleGraph_adj]
    refine ⟨by omega, Or.inl ?_⟩
    simp only [H, poljakPaddedGraph, List.mem_append]
    exact Or.inl (Or.inl (mem_subEdges_iff.2 ⟨k, hk, Or.inl rfl⟩))
  have hadj_subR (k : ℕ) (hk : k < e₀) : H.toSimpleGraph.Adj U₀[k].2 (N₀ + 2 * k + 1) := by
    have hlt := hU U₀[k] (List.getElem_mem hk)
    rw [Graph.toSimpleGraph_adj]
    refine ⟨by omega, Or.inl ?_⟩
    simp only [H, poljakPaddedGraph, List.mem_append]
    exact Or.inl (Or.inl (mem_subEdges_iff.2 ⟨k, hk, Or.inr (Or.inl rfl)⟩))
  have hadj_subM (k : ℕ) (hk : k < e₀) : H.toSimpleGraph.Adj (N₀ + 2 * k) (N₀ + 2 * k + 1) := by
    rw [Graph.toSimpleGraph_adj]
    refine ⟨by omega, Or.inl ?_⟩
    simp only [H, poljakPaddedGraph, List.mem_append]
    exact Or.inl (Or.inl (mem_subEdges_iff.2 ⟨k, hk, Or.inr (Or.inr rfl)⟩))
  let B0_C := C.filter fun x => x < N₀
  let B1_C := C.filter fun x => N₀ ≤ x ∧ x < baseK2
  let B2_C := C.filter fun x => baseK2 ≤ x ∧ x < baseP3
  let B3_C := C.filter fun x => baseP3 ≤ x
  have hC_sum : B0_C.card + B1_C.card + B2_C.card + B3_C.card ≤ C.card := by
    have hd01 : Disjoint B0_C B1_C := Finset.disjoint_left.2 fun x h0 h1 => by
      have := (Finset.mem_filter.1 h0).2; have := (Finset.mem_filter.1 h1).2; omega
    have hd012 : Disjoint (B0_C ∪ B1_C) B2_C := Finset.disjoint_left.2 fun x h01 h2 => by
      rcases Finset.mem_union.1 h01 with h0 | h1 <;>
        (have := (Finset.mem_filter.1 ‹_›).2; have := (Finset.mem_filter.1 h2).2; omega)
    have hd0123 : Disjoint (B0_C ∪ B1_C ∪ B2_C) B3_C := Finset.disjoint_left.2 fun x h012 h3 => by
      rcases Finset.mem_union.1 h012 with (h01) | h2
      · rcases Finset.mem_union.1 h01 with h0 | h1 <;>
          (have := (Finset.mem_filter.1 ‹_›).2; have := (Finset.mem_filter.1 h3).2; omega)
      · have := (Finset.mem_filter.1 h2).2; have := (Finset.mem_filter.1 h3).2; omega
    have hsubC : B0_C ∪ B1_C ∪ B2_C ∪ B3_C ⊆ C := by
      intro x hx
      simp only [B0_C, B1_C, B2_C, B3_C, Finset.mem_union, Finset.mem_filter] at hx
      rcases hx with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
    calc B0_C.card + B1_C.card + B2_C.card + B3_C.card
        = (B0_C ∪ B1_C ∪ B2_C ∪ B3_C).card := by
            rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
              Finset.card_union_of_disjoint hd01]
      _ ≤ C.card := Finset.card_le_card hsubC
  have hB2_ge : a ≤ B2_C.card := by
    have hchoose (i : Fin a) : ∃ x ∈ B2_C, (x - baseK2) / 2 = i.val := by
      have hadj : H.toSimpleGraph.Adj (baseK2 + 2 * i.val) (baseK2 + 2 * i.val + 1) := by
        rw [Graph.toSimpleGraph_adj]
        refine ⟨by omega, Or.inl ?_⟩
        simp only [H, poljakPaddedGraph, List.mem_append]
        exact Or.inl (Or.inr (mem_k2Edges_iff.2 ⟨i.val, i.isLt, rfl⟩))
      rcases hC_cov _ (hmem_H _ (by omega)) _ (hmem_H _ (by omega)) hadj with hL | hR
      · exact ⟨baseK2 + 2 * i.val, Finset.mem_filter.2 ⟨hL, by omega⟩, by omega⟩
      · exact ⟨baseK2 + 2 * i.val + 1, Finset.mem_filter.2 ⟨hR, by omega⟩, by omega⟩
    choose f hf_mem hf_div using hchoose
    have hf_inj : Function.Injective f := fun i1 i2 h => by
      ext; rw [← hf_div i1, ← hf_div i2, h]
    calc a = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ B2_C.card := Finset.card_le_card fun x hx => by
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hf_mem i
  have hB3_ge : b ≤ B3_C.card := by
    have hchoose (j : Fin b) : ∃ x ∈ B3_C, (x - baseP3) / 3 = j.val := by
      have hadj : H.toSimpleGraph.Adj (baseP3 + 3 * j.val) (baseP3 + 3 * j.val + 1) := by
        rw [Graph.toSimpleGraph_adj]
        refine ⟨by omega, Or.inl ?_⟩
        simp only [H, poljakPaddedGraph, List.mem_append]
        exact Or.inr (mem_p3Edges_iff.2 ⟨j.val, j.isLt, Or.inl rfl⟩)
      rcases hC_cov _ (hmem_H _ (by omega)) _ (hmem_H _ (by omega)) hadj with hL | hR
      · exact ⟨baseP3 + 3 * j.val, Finset.mem_filter.2 ⟨hL, by omega⟩, by omega⟩
      · exact ⟨baseP3 + 3 * j.val + 1, Finset.mem_filter.2 ⟨hR, by omega⟩, by omega⟩
    choose f hf_mem hf_div using hchoose
    have hf_inj : Function.Injective f := fun j1 j2 h => by
      ext; rw [← hf_div j1, ← hf_div j2, h]
    calc b = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ B3_C.card := Finset.card_le_card fun x hx => by
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact hf_mem j
  let Both : Finset ℕ :=
    (Finset.range e₀).filter fun k => (N₀ + 2 * k) ∈ C ∧ (N₀ + 2 * k + 1) ∈ C
  let C₀' : Finset ℕ := B0_C ∪ Both.image fun k => (U₀[k]?.map Prod.fst).getD 0
  have hC₀'_sub : C₀' ⊆ Finset.range N₀ := by
    intro x hx
    rw [Finset.mem_range]
    rcases Finset.mem_union.1 hx with h0 | hboth
    · exact (Finset.mem_filter.1 h0).2
    · obtain ⟨k, hk_both, rfl⟩ := Finset.mem_image.1 hboth
      have hk : k < U₀.length := Finset.mem_range.1 (Finset.mem_filter.1 hk_both).1
      rw [List.getElem?_eq_getElem hk]
      dsimp only [Option.map_some, Option.getD_some]
      have hlt := hU U₀[k] (List.getElem_mem hk)
      exact lt_trans hlt.1 hlt.2
  have hC₀'_cov : ∀ e ∈ U₀, e.1 ∈ C₀' ∨ e.2 ∈ C₀' := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have hlt := hU U₀[k] (List.getElem_mem hk)
    by_cases hL : (N₀ + 2 * k) ∈ C
    · by_cases hR : (N₀ + 2 * k + 1) ∈ C
      · refine Or.inl (Finset.mem_union_right _ ?_)
        refine Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hL, hR⟩, ?_⟩
        rw [List.getElem?_eq_getElem hk]
        rfl
      · have hcov := hC_cov _ (hmem_H _ (by omega)) _ (hmem_H _ (by omega)) (hadj_subR k hk)
        exact Or.inr (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hcov.resolve_right hR, hlt.2⟩))
    · have hcov := hC_cov _ (hmem_H _ (by omega)) _ (hmem_H _ (by omega)) (hadj_subL k hk)
      exact Or.inl (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨hcov.resolve_right hL, lt_trans hlt.1 hlt.2⟩))
  have hB1_ge : e₀ + Both.card ≤ B1_C.card := by
    have hpart : B1_C.card =
        ∑ k ∈ Finset.range e₀, (B1_C.filter fun x => (x - N₀) / 2 = k).card :=
      Finset.card_eq_sum_card_fiberwise fun x hx => by
        have h1 := (Finset.mem_filter.1 hx).2
        rw [Finset.mem_coe, Finset.mem_range]
        omega
    have hboth_sum : e₀ + Both.card =
        ∑ k ∈ Finset.range e₀,
          (1 + if (N₀ + 2 * k) ∈ C ∧ (N₀ + 2 * k + 1) ∈ C then 1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one, ← Finset.card_filter]
    rw [hpart, hboth_sum]
    refine Finset.sum_le_sum fun k hk_r => ?_
    have hk : k < e₀ := Finset.mem_range.1 hk_r
    have hcovM := hC_cov _ (hmem_H _ (by omega)) _ (hmem_H _ (by omega)) (hadj_subM k hk)
    by_cases hboth : (N₀ + 2 * k) ∈ C ∧ (N₀ + 2 * k + 1) ∈ C
    · simp only [hboth, and_self, ite_true]
      have hpair : ({N₀ + 2 * k, N₀ + 2 * k + 1} : Finset ℕ) ⊆
          B1_C.filter fun x => (x - N₀) / 2 = k := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hboth.1, by omega⟩, by omega⟩
        · rw [Finset.mem_singleton.1 hx']
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hboth.2, by omega⟩, by omega⟩
      have h2 : ({N₀ + 2 * k, N₀ + 2 * k + 1} : Finset ℕ).card = 2 :=
        Finset.card_pair (by omega)
      linarith [Finset.card_le_card hpair]
    · simp only [hboth, ite_false, Nat.add_zero]
      rcases hcovM with hL | hR
      · exact Finset.one_le_card.2
          ⟨N₀ + 2 * k, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hL, by omega⟩, by omega⟩⟩
      · exact Finset.one_le_card.2
          ⟨N₀ + 2 * k + 1,
            Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hR, by omega⟩, by omega⟩⟩
  have hC₀'_le : C₀'.card + e₀ ≤ B0_C.card + B1_C.card := by
    have h1 : C₀'.card ≤ B0_C.card + Both.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  refine ⟨C₀', hC₀'_sub, hC₀'_cov, ?_⟩
  rw [← hC_card]
  omega

private example :
    (poljakPaddedGraph 2 1 [(0, 1)]).induced.CliqueFree 3 ∧
      (poljakPaddedGraph 2 1 [(0, 1)]).induced.edgeFinset.card = 4 :=
  ⟨cliqueFree_poljakPaddedGraph
      (fun e he => by rw [List.mem_singleton] at he; subst he; omega),
    card_edgeFinset_poljakPaddedGraph
      (fun e he => by rw [List.mem_singleton] at he; subst he; omega) (by decide)⟩

end Cslib.Complexity
