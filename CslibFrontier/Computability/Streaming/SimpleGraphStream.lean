module
-- upstream: candidate

public import CslibFrontier.Computability.Streaming.MultiPass
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simple-Graph Edge Streams, Weighted $s$-$t$ Cut Streams, LFMIS, and Yao Averaging

This module provides reusable graph-streaming primitives on `SimpleGraph V` and `Sym2 V` for
multi-pass streaming lower bounds, together with a countable-support Yao averaging principle for
arbitrary-carrier probability mass functions (`PMF`) over finite input distributions.

## Main definitions

* `Cslib.Streaming.IsValidGraphStream`: duplicate-free, loop-free edge stream representing an
  undirected simple graph `G : SimpleGraph V`.
* `Cslib.Streaming.edgeStreamOfGraph`: canonical valid edge stream of a finite simple graph.
* `Cslib.Streaming.embedGraph`: isolated-vertex embedding of `SimpleGraph V` along `V ↪ W`.
* `Cslib.Streaming.lfmisMem`, `Cslib.Streaming.lfmis`: canonical greedy lexicographically-first
  maximal independent set of `SimpleGraph (Fin n)`.
* `Cslib.Streaming.stCutWeight`, `Cslib.Streaming.stMinCutValue`: exact capacity of an undirected
  cut and minimum $s$-$t$ cut value for a capacity function `Sym2 V → ℕ`.
* `Cslib.Streaming.IsValidWeightedGraphStream`, `Cslib.Streaming.weightedStreamOfCap`,
  `Cslib.Streaming.embedCap`: duplicate-free, loop-free weighted edge streams and isolated-vertex
  capacity embeddings.

## Main results

* `Cslib.Streaming.edgeStreamOfGraph_valid`,
  `Cslib.Streaming.isValidGraphStream_length_le_choose_two`,
  `Cslib.Streaming.isValidGraphStream_append`, `Cslib.Streaming.isValidGraphStream_map_embed`:
  validity, $\binom{|V|}{2}$ length bound, edge-disjoint concatenation, and embedding closure of
  simple-graph streams.
* `Cslib.Streaming.lfmis_isMaximalIndependentSet`,
  `Cslib.Streaming.mem_lfmis_embedGraph_castLE`: maximality, independence, and padding invariance
  of `lfmis`.
* `Cslib.Streaming.stMinCutValue_le`, `Cslib.Streaming.exists_stMinCut`,
  `Cslib.Streaming.stMinCutValue_embedCap`, `Cslib.Streaming.weightedStreamOfCap_valid`,
  `Cslib.Streaming.isValidWeightedGraphStream_length_le`,
  `Cslib.Streaming.isValidWeightedGraphStream_append`,
  `Cslib.Streaming.isValidWeightedGraphStream_map_embed`: basic API for undirected weighted
  $s$-$t$ min-cut and weighted graph streams.
* `Cslib.Streaming.exists_det_of_pmf_error_le`: countable-support Yao averaging principle for
  arbitrary-carrier `PMF`s over finite input distributions.
* `Cslib.Streaming.semistreaming_pass_lb_of_space_lb`: converts an
  $\Omega(n^2 / p^3 - (n \log_2 n) / p)$ multi-pass space lower bound into an
  $\Omega(n^{1/3} / (\log_2 n)^{d/3})$ semi-streaming pass lower bound.
-/

public section

open scoped BigOperators ENNReal Finset

namespace Cslib.Streaming

/-! ## Unweighted Simple-Graph Edge Streams -/

/-- A duplicate-free, loop-free list of unordered pairs representing the simple graph `G`. -/
@[expose] def IsValidGraphStream {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (s : List (Sym2 V)) : Prop :=
  s.Nodup ∧ (∀ e ∈ s, ¬ e.IsDiag) ∧
    SimpleGraph.fromEdgeSet (s.toFinset : Set (Sym2 V)) = G

/-- Canonical valid edge stream of a finite simple graph `G`, obtained from `G.edgeFinset`. -/
noncomputable def edgeStreamOfGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) : List (Sym2 V) :=
  let _ := Classical.decRel G.Adj
  G.edgeFinset.toList

theorem edgeStreamOfGraph_valid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : IsValidGraphStream G (edgeStreamOfGraph G) := by
  classical
  have hmem : ∀ e : Sym2 V, e ∈ edgeStreamOfGraph G ↔ e ∈ G.edgeSet := by
    intro e
    unfold edgeStreamOfGraph
    simp only [Finset.mem_toList, SimpleGraph.mem_edgeFinset]
  refine ⟨?_, ?_, ?_⟩
  · unfold edgeStreamOfGraph; exact Finset.nodup_toList _
  · intro e he
    exact G.not_isDiag_of_mem_edgeSet ((hmem e).mp he)
  · ext u v
    simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset, hmem,
      SimpleGraph.mem_edgeSet]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.ne_of_adj h⟩⟩

theorem mem_edgeSet_of_isValidGraphStream {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s : List (Sym2 V)} (hs : IsValidGraphStream G s)
    {e : Sym2 V} (he : e ∈ s) : e ∈ G.edgeSet := by
  rcases e with ⟨u, v⟩
  have hnd : ¬ s(u, v).IsDiag := hs.2.1 s(u, v) he
  have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
  rw [← hs.2.2, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
  exact ⟨by simpa using he, hne⟩

theorem isValidGraphStream_length_le_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : List (Sym2 V)} (hs : IsValidGraphStream G s) :
    s.length ≤ (Fintype.card V).choose 2 := by
  classical
  have hlen : s.length = s.toFinset.card := (List.toFinset_card_of_nodup hs.1).symm
  have hsub : s.toFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    have hnd : ¬ e.IsDiag := hs.2.1 e (List.mem_toFinset.mp he)
    rcases e with ⟨u, v⟩
    simpa [Sym2.mk_isDiag_iff] using hnd
  rw [hlen, ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)]
  exact Finset.card_le_card hsub

theorem isValidGraphStream_append {V : Type*} [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} {s₁ s₂ : List (Sym2 V)}
    (hdisj : Disjoint G₁ G₂)
    (hs₁ : IsValidGraphStream G₁ s₁) (hs₂ : IsValidGraphStream G₂ s₂) :
    IsValidGraphStream (G₁ ⊔ G₂) (s₁ ++ s₂) := by
  refine ⟨?_, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨hs₁.1, hs₂.1, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
    subst heq
    have h1 := mem_edgeSet_of_isValidGraphStream hs₁ he₁
    have h2 := mem_edgeSet_of_isValidGraphStream hs₂ he₂
    rcases e₁ with ⟨u, v⟩
    have hinf : (G₁ ⊓ G₂).Adj u v := ⟨h1, h2⟩
    rw [hdisj.eq_bot] at hinf
    exact hinf
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hs₁.2.1 e h1
    · exact hs₂.2.1 e h2
  · ext u v
    simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset, List.mem_append,
      SimpleGraph.sup_adj]
    have hiff₁ : s(u, v) ∈ s₁ ∧ u ≠ v ↔ G₁.Adj u v := by
      rw [← hs₁.2.2, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset]
    have hiff₂ : s(u, v) ∈ s₂ ∧ u ≠ v ↔ G₂.Adj u v := by
      rw [← hs₂.2.2, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset]
    tauto

/-- Embed a simple graph `G` on `V` into a larger vertex type `W` along an injection `f : V ↪ W`,
leaving all vertices outside `Set.range f` isolated. -/
@[expose] def embedGraph {V W : Type*} (f : V ↪ W) (G : SimpleGraph V) : SimpleGraph W where
  Adj x y := ∃ a b, G.Adj a b ∧ f a = x ∧ f b = y
  symm := ⟨fun _ _ ⟨a, b, h, ha, hb⟩ ↦ ⟨b, a, h.symm, hb, ha⟩⟩
  loopless := ⟨fun _ ⟨_, _, h, ha, hb⟩ ↦ G.ne_of_adj h (f.injective (ha.trans hb.symm))⟩

theorem embedGraph_adj_apply {V W : Type*} (f : V ↪ W) (G : SimpleGraph V) (a b : V) :
    (embedGraph f G).Adj (f a) (f b) ↔ G.Adj a b := by
  constructor
  · rintro ⟨a', b', h, ha, hb⟩
    rw [← f.injective ha, ← f.injective hb]; exact h
  · intro h; exact ⟨a, b, h, rfl, rfl⟩

theorem isValidGraphStream_map_embed {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) {G : SimpleGraph V} {s : List (Sym2 V)} (hs : IsValidGraphStream G s) :
    IsValidGraphStream (embedGraph f G) (s.map (Sym2.map f)) := by
  have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  refine ⟨hs.1.map hinj, ?_, ?_⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨u, v⟩
    have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hs.2.1 s(u, v) he'
    change ¬ (s(f u, f v)).IsDiag
    rw [Sym2.mk_isDiag_iff]
    exact fun h ↦ hne (f.injective h)
  · ext x y
    simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset, List.mem_map,
      embedGraph]
    constructor
    · rintro ⟨⟨e, he, hmap⟩, _⟩
      have hge := mem_edgeSet_of_isValidGraphStream hs he
      rcases e with ⟨a, b⟩
      rw [SimpleGraph.mem_edgeSet] at hge
      change s(f a, f b) = s(x, y) at hmap
      rw [Sym2.eq_iff] at hmap
      rcases hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨a, b, hge, ha, hb⟩
      · exact ⟨b, a, hge.symm, hb, ha⟩
    · rintro ⟨a, b, hab, rfl, rfl⟩
      have hmem : s(a, b) ∈ s := by
        have h := hab
        rw [← hs.2.2, SimpleGraph.fromEdgeSet_adj] at h
        exact List.mem_toFinset.mp h.1
      exact ⟨⟨s(a, b), hmem, rfl⟩, fun h ↦ G.ne_of_adj hab (f.injective h)⟩

/-! ## Canonical Lexicographically-First Maximal Independent Set (LFMIS) -/

private def lfmisMemAux {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (k : ℕ) → k < n → Bool
  | k, hk =>
    (List.range k).all fun j ↦
      if hj : j < k then
        if G.Adj ⟨j, by omega⟩ ⟨k, hk⟩ then !lfmisMemAux G j (by omega) else true
      else true
termination_by k => k

/-- Membership indicator of vertex `v` in the greedy lexicographically-first maximal independent
set (LFMIS) of `G : SimpleGraph (Fin n)`. -/
def lfmisMem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : Bool :=
  lfmisMemAux G v.val v.isLt

/-- The lexicographically-first maximal independent set (LFMIS) of `G : SimpleGraph (Fin n)`. -/
def lfmis {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ lfmisMem G v = true

theorem mem_lfmis_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    v ∈ lfmis G ↔ ∀ u : Fin n, u < v → G.Adj u v → u ∉ lfmis G := by
  unfold lfmis lfmisMem
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  conv_lhs => unfold lfmisMemAux
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h u huv hadj hu
    have hlt : u.val < v.val := huv
    have h1 := h u.val hlt
    simp only [hlt, ↓reduceDIte, Fin.eta, hadj, ↓reduceIte, Bool.not_eq_true'] at h1
    exact Bool.false_ne_true (h1.symm.trans hu)
  · intro h j hj
    simp only [hj, ↓reduceDIte]
    split_ifs with hadj
    · rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (h ⟨j, by omega⟩ hj hadj)
    · rfl

/-- `lfmis G` is an independent set and is maximal. -/
theorem lfmis_isMaximalIndependentSet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∀ u ∈ lfmis G, ∀ v ∈ lfmis G, ¬ G.Adj u v) ∧
    (∀ v : Fin n, v ∉ lfmis G → ∃ u ∈ lfmis G, G.Adj u v) := by
  refine ⟨fun u hu v hv hadj ↦ ?_, fun v hv ↦ ?_⟩
  · rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact (mem_lfmis_iff G v).mp hv u hlt hadj hu
    · exact G.loopless.irrefl u hadj
    · exact (mem_lfmis_iff G u).mp hu v hgt hadj.symm hv
  · rw [mem_lfmis_iff] at hv
    push Not at hv
    rcases hv with ⟨u, _, hadj, hu⟩
    exact ⟨u, hu, hadj⟩

/-- Isolated-vertex padding preserves LFMIS membership on embedded vertices. -/
theorem mem_lfmis_embedGraph_castLE {N₀ n : ℕ} (hN : N₀ ≤ n)
    (G : SimpleGraph (Fin N₀)) [DecidableRel G.Adj]
    [DecidableRel (embedGraph (Fin.castLEEmb hN) G).Adj] (v : Fin N₀) :
    Fin.castLE hN v ∈ lfmis (embedGraph (Fin.castLEEmb hN) G) ↔ v ∈ lfmis G := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rw [mem_lfmis_iff, mem_lfmis_iff]
    constructor
    · intro h u huv hadj
      have hlt : Fin.castLE hN u < Fin.castLE hN v := huv
      have hadj' : (embedGraph (Fin.castLEEmb hN) G).Adj (Fin.castLE hN u) (Fin.castLE hN v) :=
        (embedGraph_adj_apply (Fin.castLEEmb hN) G u v).mpr hadj
      have hnot := h (Fin.castLE hN u) hlt hadj'
      rwa [ih u.val (by omega) u rfl] at hnot
    · intro h w hw hadj
      rcases hadj with ⟨a, b, hab, rfl, hb⟩
      have hb_eq : b = v := (Fin.castLEEmb hN).injective hb
      rcases hb_eq with rfl
      simp only [Fin.castLEEmb_apply] at hw ⊢
      have hav : a < b := hw
      rw [ih a.val (by omega) a rfl]
      exact h a hav hab

/-! ## Weighted Simple-Graph Streams and Undirected $s$-$t$ Min-Cut -/

/-- Exact capacity of an undirected cut `(S, V \ S)` for edge-capacity function
`cap : Sym2 V → ℕ`. -/
@[expose] def stCutWeight {V : Type*} [Fintype V] [DecidableEq V]
    (cap : Sym2 V → ℕ) (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap s(u, v)

/-- Minimum $s$-$t$ cut value over all `S : Finset V` separating `s ∈ S` from `t ∉ S` (equals `0`
when `s = t`). -/
noncomputable def stMinCutValue {V : Type*} [Fintype V] [DecidableEq V]
    (cap : Sym2 V → ℕ) (s t : V) : ℕ :=
  let cuts := (Finset.univ : Finset (Finset V)).filter fun S ↦ s ∈ S ∧ t ∉ S
  if h : cuts.Nonempty then (cuts.image (stCutWeight cap)).min' (h.image _) else 0

theorem stMinCutValue_le {V : Type*} [Fintype V] [DecidableEq V]
    (cap : Sym2 V → ℕ) {s t : V} {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    stMinCutValue cap s t ≤ stCutWeight cap S := by
  have hmem : S ∈ (Finset.univ : Finset (Finset V)).filter fun S ↦ s ∈ S ∧ t ∉ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ S, hs, ht⟩
  have hne : ((Finset.univ : Finset (Finset V)).filter fun S ↦ s ∈ S ∧ t ∉ S).Nonempty :=
    ⟨S, hmem⟩
  simp only [stMinCutValue, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)

theorem exists_stMinCut {V : Type*} [Fintype V] [DecidableEq V]
    (cap : Sym2 V → ℕ) {s t : V} (hst : s ≠ t) :
    ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ stCutWeight cap S = stMinCutValue cap s t := by
  have hne : ((Finset.univ : Finset (Finset V)).filter fun S ↦ s ∈ S ∧ t ∉ S).Nonempty :=
    ⟨{s}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self s,
      by simp [hst.symm]⟩⟩
  simp only [stMinCutValue, hne, ↓reduceDIte]
  have hmin := Finset.min'_mem _ (hne.image (stCutWeight cap))
  rcases Finset.mem_image.mp hmin with ⟨S, hS, hEq⟩
  rcases Finset.mem_filter.mp hS with ⟨_, hs, ht⟩
  exact ⟨S, hs, ht, hEq⟩

theorem stCutWeight_add {V : Type*} [Fintype V] [DecidableEq V]
    (cap₁ cap₂ : Sym2 V → ℕ) (S : Finset V) :
    stCutWeight (fun e ↦ cap₁ e + cap₂ e) S = stCutWeight cap₁ S + stCutWeight cap₂ S := by
  simp only [stCutWeight, Finset.sum_add_distrib]

/-- A duplicate-free, loop-free weighted edge stream `(e, w)` representing a simple-graph
capacity function `cap : Sym2 V → ℕ` (with `cap e = 0` on absent edges). -/
@[expose] def IsValidWeightedGraphStream {V : Type*}
    (cap : Sym2 V → ℕ) (s : List (Sym2 V × ℕ)) : Prop :=
  (s.map Prod.fst).Nodup ∧
  (∀ p ∈ s, ¬ p.1.IsDiag ∧ 0 < p.2 ∧ cap p.1 = p.2) ∧
  (∀ e : Sym2 V, 0 < cap e → (e, cap e) ∈ s)

/-- Canonical valid weighted edge stream of a capacity function `cap` with zero diagonal. -/
noncomputable def weightedStreamOfCap {V : Type*} [Fintype V]
    (cap : Sym2 V → ℕ) : List (Sym2 V × ℕ) :=
  ((Finset.univ : Finset (Sym2 V)).filter fun e ↦ 0 < cap e).toList.map fun e ↦ (e, cap e)

theorem weightedStreamOfCap_valid {V : Type*} [Fintype V]
    {cap : Sym2 V → ℕ} (hdiag : ∀ e : Sym2 V, e.IsDiag → cap e = 0) :
    IsValidWeightedGraphStream cap (weightedStreamOfCap cap) := by
  unfold weightedStreamOfCap
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_map]
    have hid : (Prod.fst ∘ fun e : Sym2 V ↦ (e, cap e)) = id := rfl
    rw [hid, List.map_id]
    exact Finset.nodup_toList _
  · intro p hp
    rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
    have hpos : 0 < cap e := (Finset.mem_filter.mp (Finset.mem_toList.mp he)).2
    refine ⟨fun hd ↦ by have := hdiag e hd; omega, hpos, rfl⟩
  · intro e hpos
    exact List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ e, hpos⟩), rfl⟩

theorem isValidWeightedGraphStream_length_le {V : Type*} [Fintype V]
    {cap : Sym2 V → ℕ} {s : List (Sym2 V × ℕ)} (hs : IsValidWeightedGraphStream cap s) :
    s.length ≤ (Fintype.card V).choose 2 := by
  classical
  have h1 : s.length = (s.map Prod.fst).toFinset.card := by
    rw [List.toFinset_card_of_nodup hs.1, List.length_map]
  have hsub : (s.map Prod.fst).toFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨⟨e', w⟩, hp, rfl⟩
    have hnd : ¬ e'.IsDiag := (hs.2.1 (e', w) hp).1
    rcases e' with ⟨u, v⟩
    exact Sym2.mk_isDiag_iff.not.mp hnd
  rw [h1, ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)]
  exact Finset.card_le_card hsub

theorem isValidWeightedGraphStream_append {V : Type*}
    {cap₁ cap₂ : Sym2 V → ℕ} {s₁ s₂ : List (Sym2 V × ℕ)}
    (hdisj : ∀ e, cap₁ e = 0 ∨ cap₂ e = 0)
    (hs₁ : IsValidWeightedGraphStream cap₁ s₁) (hs₂ : IsValidWeightedGraphStream cap₂ s₂) :
    IsValidWeightedGraphStream (fun e ↦ cap₁ e + cap₂ e) (s₁ ++ s₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨hs₁.1, hs₂.1, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
    subst heq
    rcases List.mem_map.mp he₁ with ⟨p₁, hp₁, rfl⟩
    rcases List.mem_map.mp he₂ with ⟨p₂, hp₂, hpeq⟩
    have h1 := (hs₁.2.1 p₁ hp₁).2
    have h2 := (hs₂.2.1 p₂ hp₂).2
    rw [hpeq] at h2
    rcases hdisj p₁.1 with h0 | h0 <;> omega
  · intro p hp
    dsimp only
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · have h1 := hs₁.2.1 p hp₁
      have h20 : cap₂ p.1 = 0 := (hdisj p.1).resolve_left (by omega)
      exact ⟨h1.1, h1.2.1, by omega⟩
    · have h2 := hs₂.2.1 p hp₂
      have h10 : cap₁ p.1 = 0 := (hdisj p.1).resolve_right (by omega)
      exact ⟨h2.1, h2.2.1, by omega⟩
  · intro e hpos
    dsimp only at hpos ⊢
    rcases hdisj e with h0 | h0
    · have h2 : 0 < cap₂ e := by omega
      have hEq : cap₁ e + cap₂ e = cap₂ e := by omega
      rw [hEq]; exact List.mem_append_right _ (hs₂.2.2 e h2)
    · have h1 : 0 < cap₁ e := by omega
      have hEq : cap₁ e + cap₂ e = cap₁ e := by omega
      rw [hEq]; exact List.mem_append_left _ (hs₁.2.2 e h1)

/-- Embed a capacity function `cap : Sym2 V → ℕ` along an injection `f : V ↪ W`, assigning weight
`0` to all edges outside `f`. -/
noncomputable def embedCap {V W : Type*} [Fintype V] [DecidableEq W]
    (f : V ↪ W) (cap : Sym2 V → ℕ) : Sym2 W → ℕ :=
  fun e ↦ ∑ e₀ ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e₀ ↦ Sym2.map f e₀ = e), cap e₀

private theorem embedCap_map {V W : Type*} [Fintype V] [DecidableEq W]
    (f : V ↪ W) (cap : Sym2 V → ℕ) (e₀ : Sym2 V) :
    embedCap f cap (Sym2.map f e₀) = cap e₀ := by
  classical
  unfold embedCap
  have hinj := Sym2.map.injective f.injective
  have hfilt : (Finset.univ : Finset (Sym2 V)).filter (fun x ↦ Sym2.map f x = Sym2.map f e₀) =
      {e₀} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ hinj h, fun h ↦ by rw [h]⟩
  rw [hfilt, Finset.sum_singleton]

private theorem embedCap_eq_zero_of_not_range {V W : Type*} [Fintype V] [DecidableEq W]
    (f : V ↪ W) (cap : Sym2 V → ℕ) {e : Sym2 W} (he : ∀ e₀ : Sym2 V, Sym2.map f e₀ ≠ e) :
    embedCap f cap e = 0 := by
  unfold embedCap
  have hemp : (Finset.univ : Finset (Sym2 V)).filter (fun e₀ ↦ Sym2.map f e₀ = e) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro e₀ _; exact he e₀
  rw [hemp, Finset.sum_empty]

theorem isValidWeightedGraphStream_map_embed {V W : Type*}
    [Fintype V] [DecidableEq W]
    (f : V ↪ W) {cap : Sym2 V → ℕ} {s : List (Sym2 V × ℕ)}
    (hs : IsValidWeightedGraphStream cap s) :
    IsValidWeightedGraphStream (embedCap f cap)
      (s.map fun p ↦ (Sym2.map f p.1, p.2)) := by
  have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_map]
    have hcomp : (Prod.fst ∘ fun p : Sym2 V × ℕ ↦ (Sym2.map f p.1, p.2)) =
        Sym2.map f ∘ Prod.fst := rfl
    rw [hcomp, ← List.map_map]
    exact hs.1.map hinj
  · intro p hp
    rcases List.mem_map.mp hp with ⟨⟨e, w⟩, hmem, rfl⟩
    have h1 := hs.2.1 (e, w) hmem
    refine ⟨?_, h1.2.1, ?_⟩
    · rcases e with ⟨u, v⟩
      have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using h1.1
      change ¬ (s(f u, f v)).IsDiag
      rw [Sym2.mk_isDiag_iff]; exact fun h ↦ hne (f.injective h)
    · rw [embedCap_map]; exact h1.2.2
  · intro e hpos
    by_cases hrange : ∃ e₀ : Sym2 V, Sym2.map f e₀ = e
    · rcases hrange with ⟨e₀, rfl⟩
      rw [embedCap_map] at hpos ⊢
      exact List.mem_map.mpr ⟨(e₀, cap e₀), hs.2.2 e₀ hpos, rfl⟩
    · push Not at hrange
      rw [embedCap_eq_zero_of_not_range f cap hrange] at hpos
      omega

theorem stMinCutValue_embedCap {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (cap : Sym2 V → ℕ) {s t : V} (hst : s ≠ t) :
    stMinCutValue (embedCap f cap) (f s) (f t) = stMinCutValue cap s t := by
  have hcut_pull : ∀ S : Finset W,
      stCutWeight (embedCap f cap) S = stCutWeight cap (Finset.univ.filter fun v ↦ f v ∈ S) := by
    intro S
    let S₀ : Finset V := Finset.univ.filter fun v ↦ f v ∈ S
    have hS0_compl : Finset.univ \ S₀ = Finset.univ.filter fun v ↦ f v ∉ S := by
      ext v; simp [S₀]
    unfold stCutWeight
    have hzero_u : ∀ u ∈ S, (∀ a : V, f a ≠ u) →
        ∑ v ∈ Finset.univ \ S, embedCap f cap s(u, v) = 0 := by
      intro u _ hu
      refine Finset.sum_eq_zero fun v _ ↦ embedCap_eq_zero_of_not_range f cap fun e₀ hEq ↦ ?_
      rcases e₀ with ⟨a, b⟩
      change s(f a, f b) = s(u, v) at hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hu a h1
      · exact hu b h2
    have hzero_v : ∀ (a : V),
        ∑ v ∈ Finset.univ \ S, embedCap f cap s(f a, v) =
          ∑ b ∈ Finset.univ \ S₀, cap s(a, b) := by
      intro a
      rw [hS0_compl]
      have hsub : (Finset.univ.filter fun b : V ↦ f b ∉ S).image f ⊆ Finset.univ \ S := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ f.injective h)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        change embedCap f cap (Sym2.map f s(a, b)) = cap s(a, b)
        exact embedCap_map f cap s(a, b)
      · intro w hw hnot
        refine embedCap_eq_zero_of_not_range f cap fun e₀ hEq ↦ ?_
        rcases e₀ with ⟨x, y⟩
        change s(f x, f y) = s(f a, w) at hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, hy⟩ | ⟨hx, _⟩
        · exact hnot (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [hy]; exact (Finset.mem_sdiff.mp hw).2⟩, hy⟩)
        · exact hnot (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [hx]; exact (Finset.mem_sdiff.mp hw).2⟩, hx⟩)
    have hsub_u : S₀.image f ⊆ S := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
      exact (Finset.mem_filter.mp ha).2
    rw [← Finset.sum_subset hsub_u]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ f.injective h)]
      exact Finset.sum_congr rfl fun a _ ↦ hzero_v a
    · intro u hu hnot
      refine hzero_u u hu fun a ha ↦ hnot (Finset.mem_image.mpr ⟨a,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [ha]⟩, ha⟩)
  apply le_antisymm
  · obtain ⟨S₀, hs₀, ht₀, hval₀⟩ := exists_stMinCut cap hst
    have hpush := stMinCutValue_le (embedCap f cap) (S := S₀.image f)
      (Finset.mem_image_of_mem f hs₀)
      (by simp only [Finset.mem_image, not_exists, not_and]; intro x hx hfx
          have hxt : x = t := f.injective hfx
          exact ht₀ (hxt ▸ hx))
    have hpull_eq : (Finset.univ.filter fun v : V ↦ f v ∈ S₀.image f) = S₀ := by
      ext v; simp [f.injective.eq_iff]
    rw [hcut_pull, hpull_eq, hval₀] at hpush
    exact hpush
  · obtain ⟨S, hs, ht, hval⟩ := exists_stMinCut (embedCap f cap) (fun h ↦ hst (f.injective h))
    rw [← hval, hcut_pull]
    exact stMinCutValue_le cap (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
      (by simp [ht])

/-! ## Countable-Support Yao Averaging and Semi-Streaming Pass Conversion -/

private lemma tsum_finset_sum_ennreal {α ι : Type*} (s : Finset ι) (f : α → ι → ℝ≥0∞) :
    (∑' a : α, ∑ i ∈ s, f a i) = ∑ i ∈ s, ∑' a : α, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [tsum_add, ih]

private lemma pmf_toOuterMeasure_le_one {β : Type*} (p : PMF β) (s : Set β) :
    p.toOuterMeasure s ≤ 1 :=
  (p.toOuterMeasure.mono (Set.subset_univ s)).trans_eq
    (by simp [PMF.toOuterMeasure_apply, p.tsum_coe])

/-- Countable-support Yao averaging principle: if a distribution `μ : PMF α` (with arbitrary,
possibly infinite, carrier `α`) has error at most `ε` on every element in the support of a finite
input distribution `ν : PMF ι`, then there exists `a ∈ μ.support` whose `ν`-distributional error
is at most `ε`. -/
theorem exists_det_of_pmf_error_le {α ι : Type*} [Finite ι]
    (μ : PMF α) (ν : PMF ι) (bad : α → ι → Prop) {ε : ℝ}
    (hε : ∀ i ∈ ν.support, (μ.toOuterMeasure {a | bad a i}).toReal ≤ ε) :
    ∃ a ∈ μ.support, (ν.toOuterMeasure {i | bad a i}).toReal ≤ ε := by
  classical
  let _ := Fintype.ofFinite ι
  have hμ_ne : μ.support.Nonempty := PMF.support_nonempty μ
  have hν_ne : ν.support.Nonempty := PMF.support_nonempty ν
  have hε_nn : 0 ≤ ε := by
    rcases hν_ne with ⟨i₀, hi₀⟩
    exact ENNReal.toReal_nonneg.trans (hε i₀ hi₀)
  by_cases hε1 : 1 ≤ ε
  · rcases hμ_ne with ⟨a₀, ha₀⟩
    refine ⟨a₀, ha₀, ?_⟩
    exact (ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using pmf_toOuterMeasure_le_one ν _)).trans hε1
  push Not at hε1
  set E : ℝ≥0∞ := ENNReal.ofReal ε
  have hE_ne_top : E ≠ ⊤ := ENNReal.ofReal_ne_top
  have hν1 : ∑ i : ι, ν i = 1 := by
    have h := ν.tsum_coe
    rwa [tsum_fintype] at h
  have hsum_le : ∑ i : ι, ν i * (∑' a : α, if bad a i then μ a else 0) ≤ E := by
    have hterm : ∀ i : ι, ν i * (∑' a : α, if bad a i then μ a else 0) ≤ ν i * E := by
      intro i
      by_cases hi : i ∈ ν.support
      · refine mul_le_mul_of_nonneg_left ?_ zero_le
        have h1 : (∑' a : α, if bad a i then μ a else 0) = μ.toOuterMeasure {a | bad a i} := by
          rw [PMF.toOuterMeasure_apply]
          congr 1
        rw [h1]
        have hne : μ.toOuterMeasure {a | bad a i} ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ _)
        rw [← ENNReal.ofReal_toReal hne]
        exact ENNReal.ofReal_le_ofReal (hε i hi)
      · have h0 : ν i = 0 := (PMF.mem_support_iff ν i).not.mp hi |> not_not.mp
        simp [h0]
    calc ∑ i : ι, ν i * (∑' a : α, if bad a i then μ a else 0)
        ≤ ∑ i : ι, ν i * E := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : ι, ν i) * E := (Finset.sum_mul _ _ _).symm
      _ = 1 * E := by rw [hν1]
      _ = E := one_mul E
  have hswap : (∑' a : α, μ a * ∑ i : ι, if bad a i then ν i else 0) ≤ E := by
    have hrew : (∑' a : α, μ a * ∑ i : ι, if bad a i then ν i else 0) =
        ∑ i : ι, ν i * (∑' a : α, if bad a i then μ a else 0) := by
      have h1 : (∑' a : α, μ a * ∑ i : ι, if bad a i then ν i else 0) =
          ∑' a : α, ∑ i : ι, (if bad a i then μ a * ν i else 0) := by
        congr 1; funext a
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      rw [h1, tsum_finset_sum_ennreal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.tsum_mul_left]
      congr 1; funext a
      split_ifs <;> simp [mul_comm]
    rw [hrew]; exact hsum_le
  by_contra hall
  push Not at hall
  have hgt : ∀ a ∈ μ.support, E < ∑ i : ι, if bad a i then ν i else 0 := by
    intro a ha
    have hlt := hall a ha
    have hmeas : ν.toOuterMeasure {i | bad a i} = ∑ i : ι, if bad a i then ν i else 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : bad a i <;> simp [Set.indicator, h]
    rw [← hmeas]
    by_contra hle
    push Not at hle
    have hto := ENNReal.toReal_le_of_le_ofReal hε_nn hle
    linarith
  rcases hμ_ne with ⟨a₀, ha₀⟩
  have hμ0_ne0 : μ a₀ ≠ 0 := (PMF.mem_support_iff μ a₀).mp ha₀
  have hμ0_top : μ a₀ ≠ ⊤ := PMF.apply_ne_top μ a₀
  have hstrict_a₀ : μ a₀ * E < μ a₀ * ∑ i : ι, if bad a₀ i then ν i else 0 := by
    rw [mul_comm (μ a₀), mul_comm (μ a₀)]
    exact ENNReal.mul_lt_mul_left hμ0_ne0 hμ0_top (hgt a₀ ha₀)
  have hle_rest : (∑' a : α, if a = a₀ then 0 else μ a * E) ≤
      ∑' a : α, if a = a₀ then 0 else μ a * ∑ i : ι, if bad a i then ν i else 0 := by
    refine tsum_le_tsum fun a ↦ ?_
    split_ifs
    · exact le_rfl
    · by_cases ha : a ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (hgt a ha).le zero_le
      · have h0 : μ a = 0 := (PMF.mem_support_iff μ a).not.mp ha |> not_not.mp
        simp [h0]
  have hrest_ne_top : (∑' a : α, if a = a₀ then 0 else μ a * E) ≠ ⊤ := by
    have hleE : (∑' a : α, if a = a₀ then 0 else μ a * E) ≤ E := by
      calc (∑' a : α, if a = a₀ then 0 else μ a * E)
          ≤ ∑' a : α, μ a * E := tsum_le_tsum fun a ↦ by split_ifs <;> simp
        _ = (∑' a : α, μ a) * E := ENNReal.tsum_mul_right
        _ = E := by rw [μ.tsum_coe, one_mul]
    exact ne_top_of_le_ne_top hE_ne_top hleE
  have hE_eq : E = μ a₀ * E + ∑' a : α, if a = a₀ then 0 else μ a * E := by
    calc E = (∑' a : α, μ a) * E := by rw [μ.tsum_coe, one_mul]
      _ = ∑' a : α, μ a * E := ENNReal.tsum_mul_right.symm
      _ = μ a₀ * E + ∑' a : α, if a = a₀ then 0 else μ a * E := tsum_eq_add_tsum_ite a₀
  have hsum_eq : (∑' a : α, μ a * ∑ i : ι, if bad a i then ν i else 0) =
      μ a₀ * (∑ i : ι, if bad a₀ i then ν i else 0) +
        ∑' a : α, if a = a₀ then 0 else μ a * ∑ i : ι, if bad a i then ν i else 0 :=
    tsum_eq_add_tsum_ite a₀
  have hlt_tot : E < ∑' a : α, μ a * ∑ i : ι, if bad a i then ν i else 0 := by
    rw [hE_eq, hsum_eq]
    exact ENNReal.add_lt_add_of_lt_of_le hrest_ne_top hstrict_a₀ hle_rest
  exact (lt_of_lt_of_le hlt_tot hswap).false

/-- Converts any multi-pass space lower bound `c₀ * n^2 / p^3 - 2 * n * log₂ n / p ≤ b` into a
semi-streaming polynomial pass lower bound `p ≥ (c₀ / (C + 2))^(1/3) * n^(1/3) / (log₂ n)^(d/3)`
whenever `b ≤ C * n * (log₂ n)^d` (`C ≥ 1`, `d ≥ 1`). -/
theorem semistreaming_pass_lb_of_space_lb {n p b d : ℕ} {c₀ C : ℝ}
    (hc₀ : 0 < c₀) (hC : 1 ≤ C) (hd : 1 ≤ d) (hp : 1 ≤ p) (hn : 2 ≤ n)
    (hspace_lb : c₀ * (n : ℝ) ^ 2 / (p : ℝ) ^ 3 -
      2 * (n : ℝ) * Real.logb 2 (n : ℝ) / (p : ℝ) ≤ (b : ℝ))
    (hsemi : (b : ℝ) ≤ C * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ d) :
    (c₀ / (C + 2)) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d ≤ (p : ℝ) ^ 3 ∧
    (c₀ / (C + 2)) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) /
      (Real.logb 2 (n : ℝ)) ^ ((d : ℝ) / 3) ≤ (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hlog_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
  have hlog_le_pow : Real.logb 2 (n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ d := by
    calc Real.logb 2 (n : ℝ) = (Real.logb 2 (n : ℝ)) ^ 1 := (pow_one _).symm
      _ ≤ (Real.logb 2 (n : ℝ)) ^ d := pow_le_pow_right₀ hlog1 hd
  have hp2_le_p3 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 := by
    calc (p : ℝ) ^ 2 = (p : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (p : ℝ) ^ 2 * (p : ℝ) := mul_le_mul_of_nonneg_left hp1 (by positivity)
      _ = (p : ℝ) ^ 3 := by ring
  have hcomb : c₀ * (n : ℝ) ^ 2 / (p : ℝ) ^ 3 ≤
      (b : ℝ) + 2 * (n : ℝ) * Real.logb 2 (n : ℝ) / (p : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb (show (0 : ℝ) ≤ (p : ℝ) ^ 3 by positivity)
  have hlhs : (c₀ * (n : ℝ) ^ 2 / (p : ℝ) ^ 3) * (p : ℝ) ^ 3 = c₀ * (n : ℝ) ^ 2 := by
    field_simp
  have hrhs : ((b : ℝ) + 2 * (n : ℝ) * Real.logb 2 (n : ℝ) / (p : ℝ)) * (p : ℝ) ^ 3 =
      (b : ℝ) * (p : ℝ) ^ 3 + 2 * (n : ℝ) * Real.logb 2 (n : ℝ) * (p : ℝ) ^ 2 := by
    field_simp
  rw [hlhs, hrhs] at hmul
  have hupper : (b : ℝ) * (p : ℝ) ^ 3 + 2 * (n : ℝ) * Real.logb 2 (n : ℝ) * (p : ℝ) ^ 2 ≤
      (C + 2) * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ d * (p : ℝ) ^ 3 := by
    have h1 : (b : ℝ) * (p : ℝ) ^ 3 ≤ C * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ d * (p : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hsemi (by positivity)
    have h2 : 2 * (n : ℝ) * Real.logb 2 (n : ℝ) * (p : ℝ) ^ 2 ≤
        2 * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ d * (p : ℝ) ^ 3 := by
      have ha : 2 * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ 2 * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ d :=
        mul_le_mul_of_nonneg_left hlog_le_pow (by positivity)
      exact mul_le_mul ha hp2_le_p3 (by positivity) (by positivity)
    linarith
  have hstep : c₀ * (n : ℝ) ≤ (C + 2) * (Real.logb 2 (n : ℝ)) ^ d * (p : ℝ) ^ 3 := by
    nlinarith [hmul.trans hupper]
  have hcube : (c₀ / (C + 2)) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d ≤ (p : ℝ) ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have hC2 : (0 : ℝ) < C + 2 := by linarith
    calc (c₀ / (C + 2)) * (n : ℝ) = (c₀ * (n : ℝ)) / (C + 2) := by ring
      _ ≤ ((C + 2) * (Real.logb 2 (n : ℝ)) ^ d * (p : ℝ) ^ 3) / (C + 2) :=
          div_le_div_of_nonneg_right hstep hC2.le
      _ = (p : ℝ) ^ 3 * (Real.logb 2 (n : ℝ)) ^ d := by field_simp
  refine ⟨hcube, ?_⟩
  have hpow13 := Real.rpow_le_rpow (by positivity) hcube (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  have hp3_13 : ((p : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = (p : ℝ) := by
    rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hlhs_13 : ((c₀ / (C + 2)) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d) ^ ((1 : ℝ) / 3) =
      (c₀ / (C + 2)) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) /
        (Real.logb 2 (n : ℝ)) ^ ((d : ℝ) / 3) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (Real.logb 2 (n : ℝ)) d,
      ← Real.rpow_mul hlog_pos.le]
    ring_nf
  rwa [hlhs_13, hp3_13] at hpow13

end Cslib.Streaming
