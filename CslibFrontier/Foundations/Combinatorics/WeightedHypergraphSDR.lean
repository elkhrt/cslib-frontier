/-
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma

/-!
# Weighted Hypergraph Systems of Distinct Representatives

Defines weighted hypergraphs `(V, E, edges, weight)` together with capacity-constrained systems
of distinct representatives (WSDRs), weighted set cardinalities, and almost-extending edge orders.

## Main results

* `CslibFrontier.WeightedHypergraphSDR.hasWSDR_iff_hall`: weighted Hall's marriage theorem
  characterizing existence of a WSDR via `|X| ≤ ∑ v ∈ V_X, weight v` for all `X ⊆ E`.
* `CslibFrontier.WeightedHypergraphSDR.hasWSDR_of_degree_le_weightedCard`: degree vs. edge-weight
  sufficiency criterion for hypergraphs with nonempty edges.
* `CslibFrontier.WeightedHypergraphSDR.hasWSDR_iff_degree_le_of_uniform`: regular weighted
  `k`-uniform equivalence (`HasWSDR ↔ d ≤ k`).
* `CslibFrontier.WeightedHypergraphSDR.hasWSDR_of_almostExtending_uniform_lower`: Hall-type SDR
  sufficiency for unit-weight hypergraphs with an `s`-almost extending edge order and minimum edge
  size at least `s + 1`.
-/

public section

namespace CslibFrontier.WeightedHypergraphSDR

open scoped BigOperators

/-- A finite weighted hypergraph with vertex type `V`, edge index type `E`, incidence map `edges`,
and nonnegative integer vertex capacities `weight`. -/
@[ext]
structure WeightedHypergraph (V E : Type*) where
  /-- The finite set of vertices incident to each edge. -/
  edges : E → Finset V
  /-- The capacity weight assigned to each vertex. -/
  weight : V → ℕ

/-- The `w`-weighted cardinality `∑_{v ∈ S} w(v)` of a finite vertex subset. -/
@[expose] def weightedCard {V : Type*} (w : V → ℕ) (S : Finset V) : ℕ :=
  ∑ v ∈ S, w v

@[simp]
theorem weightedCard_empty {V : Type*} (w : V → ℕ) : weightedCard w ∅ = 0 := by
  simp [weightedCard]

@[simp]
theorem weightedCard_singleton {V : Type*} (w : V → ℕ) (v : V) :
    weightedCard w {v} = w v := by
  simp [weightedCard]

theorem weightedCard_mono {V : Type*} (w : V → ℕ) {S T : Finset V} (hST : S ⊆ T) :
    weightedCard w S ≤ weightedCard w T :=
  Finset.sum_le_sum_of_subset hST

/-- The number of hyperedges containing vertex `v`. -/
@[expose] def WeightedHypergraph.degree {V E : Type*} [Fintype E] [DecidableEq V]
    (G : WeightedHypergraph V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e => v ∈ G.edges e).card

/-- The vertex support `V_X` of a finite subset `X` of edges. -/
@[expose] def WeightedHypergraph.vertexSupport {V E : Type*} [DecidableEq V]
    (G : WeightedHypergraph V E) (X : Finset E) : Finset V :=
  X.biUnion G.edges

/-- A weighted system of distinct representatives (WSDR) for `G`: a map choosing one incident
vertex per edge such that each vertex `v` represents at most `G.weight v` edges. -/
@[expose] def WeightedHypergraph.IsWSDR {V E : Type*} [Fintype E] [DecidableEq V]
    (G : WeightedHypergraph V E) (f : E → V) : Prop :=
  (∀ e : E, f e ∈ G.edges e) ∧
    ∀ v : V, (Finset.univ.filter fun e => f e = v).card ≤ G.weight v

/-- Existence of a WSDR on `G`. -/
@[expose] def WeightedHypergraph.HasWSDR {V E : Type*} [Fintype E] [DecidableEq V]
    (G : WeightedHypergraph V E) : Prop :=
  ∃ f : E → V, G.IsWSDR f

/-- Weighted Hall's marriage theorem: `G` has a WSDR if and only if every edge subset `X` has size
at most the weighted cardinality of its vertex support `V_X`. -/
theorem hasWSDR_iff_hall {V E : Type*} [Fintype E] [DecidableEq V]
    (G : WeightedHypergraph V E) :
    G.HasWSDR ↔ ∀ X : Finset E, X.card ≤ weightedCard G.weight (G.vertexSupport X) := by
  constructor
  · rintro ⟨f, hmem, hcap⟩ X
    have hsub : X.image f ⊆ G.vertexSupport X := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨e, he, hmem e⟩
    calc
      X.card = ∑ v ∈ X.image f, (X.filter fun e => f e = v).card :=
        Finset.card_eq_sum_card_fiberwise fun _ he => Finset.mem_image_of_mem f he
      _ ≤ ∑ v ∈ X.image f, (Finset.univ.filter fun e => f e = v).card := by
        refine Finset.sum_le_sum fun v _ => Finset.card_le_card ?_
        intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact he.2
      _ ≤ ∑ v ∈ X.image f, G.weight v := Finset.sum_le_sum fun v _ => hcap v
      _ ≤ weightedCard G.weight (G.vertexSupport X) :=
        Finset.sum_le_sum_of_subset hsub
  · intro hHall
    let V' := Σ v : V, Fin (G.weight v)
    let rep (v : V) : Finset V' :=
      (Finset.univ : Finset (Fin (G.weight v))).map
        ⟨fun i => ⟨v, i⟩, fun i j hij => by cases hij; rfl⟩
    let t (e : E) : Finset V' := (G.edges e).biUnion rep
    have ht_disj : ∀ (S : Finset V), (S : Set V).PairwiseDisjoint rep := by
      intro S v₁ _ v₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨u, i⟩ h₁ h₂
      simp only [rep, Finset.mem_map, Finset.mem_univ, true_and] at h₁ h₂
      rcases h₁ with ⟨i₁, hi₁⟩
      rcases h₂ with ⟨i₂, hi₂⟩
      change (⟨v₁, i₁⟩ : V') = ⟨u, i⟩ at hi₁
      change (⟨v₂, i₂⟩ : V') = ⟨u, i⟩ at hi₂
      cases hi₁
      cases hi₂
      exact hne rfl
    have ht_card : ∀ X : Finset E,
        (X.biUnion t).card = weightedCard G.weight (G.vertexSupport X) := by
      intro X
      have hbi : X.biUnion t = (G.vertexSupport X).biUnion rep := by
        ext x
        simp only [Finset.mem_biUnion, WeightedHypergraph.vertexSupport, t]
        constructor
        · rintro ⟨e, he, v, hv, hx⟩
          exact ⟨v, ⟨e, he, hv⟩, hx⟩
        · rintro ⟨v, ⟨e, he, hv⟩, hx⟩
          exact ⟨e, he, v, hv, hx⟩
      rw [hbi, Finset.card_biUnion (ht_disj _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [rep]
    have hHall' : ∀ X : Finset E, X.card ≤ (X.biUnion t).card := by
      intro X
      rw [ht_card X]
      exact hHall X
    obtain ⟨f', hf'inj, hf'mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall'
    refine ⟨fun e => (f' e).1, fun e => ?_, fun v => ?_⟩
    · obtain ⟨u, hu, hfu⟩ := Finset.mem_biUnion.mp (hf'mem e)
      simp only [rep, Finset.mem_map, Finset.mem_univ, true_and] at hfu
      rcases hfu with ⟨i, hi⟩
      change (f' e).1 ∈ G.edges e
      rwa [← congrArg Sigma.fst hi]
    · have him : ∀ e ∈ Finset.univ.filter (fun e => (f' e).1 = v), f' e ∈ rep v := by
        intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp only [rep, Finset.mem_map, Finset.mem_univ, true_and]
        rcases hfx : f' e with ⟨w, j⟩
        simp only [hfx] at he ⊢
        subst he
        exact ⟨j, rfl⟩
      calc
        (Finset.univ.filter fun e => (f' e).1 = v).card
          = ((Finset.univ.filter fun e => (f' e).1 = v).image f').card :=
            (Finset.card_image_of_injective _ hf'inj).symm
        _ ≤ (rep v).card := by
          refine Finset.card_le_card ?_
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
          exact him e he
        _ = G.weight v := by simp [rep]

/-- If every edge is nonempty and `deg(v) ≤ |e|_w` for all vertices `v` and edges `e`, then `G`
admits a WSDR. -/
theorem hasWSDR_of_degree_le_weightedCard {V E : Type*} [Fintype E] [DecidableEq V]
    (G : WeightedHypergraph V E)
    (hne : ∀ e : E, (G.edges e).Nonempty)
    (hdeg : ∀ (v : V) (e : E), G.degree v ≤ weightedCard G.weight (G.edges e)) :
    G.HasWSDR := by
  rw [hasWSDR_iff_hall]
  intro X
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp
  · rcases Nat.eq_zero_or_pos (∑ e ∈ X, weightedCard G.weight (G.edges e)) with hm_zero | hm_pos
    · exfalso
      obtain ⟨e₀, he₀⟩ := hXne
      obtain ⟨v₀, hv₀⟩ := hne e₀
      have hsum_zero : weightedCard G.weight (G.edges e₀) = 0 :=
        Finset.sum_eq_zero_iff.mp hm_zero e₀ he₀
      have hdeg_pos : 0 < G.degree v₀ :=
        Finset.card_pos.mpr ⟨e₀, by simp [hv₀]⟩
      have := hdeg v₀ e₀
      omega
    · obtain ⟨e₀, he₀, hmin⟩ := X.exists_min_image
        (fun e => weightedCard G.weight (G.edges e)) hXne
      let D := weightedCard G.weight (G.edges e₀)
      have hD_pos : 0 < D := by
        by_contra hD0
        have hD_eq : D = 0 := by omega
        obtain ⟨v₀, hv₀⟩ := hne e₀
        have hdeg_pos : 0 < G.degree v₀ :=
          Finset.card_pos.mpr ⟨e₀, by simp [hv₀]⟩
        have := hdeg v₀ e₀
        omega
      have h_double :
          ∑ e ∈ X, weightedCard G.weight (G.edges e) =
            ∑ v ∈ G.vertexSupport X, G.weight v * (X.filter fun e => v ∈ G.edges e).card := by
        simp only [weightedCard]
        have hswap : ∀ e ∈ X, (∑ v ∈ G.edges e, G.weight v) =
            ∑ v ∈ G.vertexSupport X, if v ∈ G.edges e then G.weight v else 0 := by
          intro e he
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext v
          simp only [Finset.mem_filter, WeightedHypergraph.vertexSupport, Finset.mem_biUnion]
          exact ⟨fun hv => ⟨⟨e, he, hv⟩, hv⟩, fun h => h.2⟩
        rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      have h_upper :
          ∑ v ∈ G.vertexSupport X, G.weight v * (X.filter fun e => v ∈ G.edges e).card ≤
            D * weightedCard G.weight (G.vertexSupport X) := by
        calc
          ∑ v ∈ G.vertexSupport X, G.weight v * (X.filter fun e => v ∈ G.edges e).card
            ≤ ∑ v ∈ G.vertexSupport X, G.weight v * D := by
              refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
              calc
                (X.filter fun e => v ∈ G.edges e).card ≤ G.degree v := by
                  refine Finset.card_le_card fun e he => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                  exact he.2
                _ ≤ D := hdeg v e₀
          _ = D * weightedCard G.weight (G.vertexSupport X) := by
              rw [← Finset.sum_mul, weightedCard, mul_comm]
      have h_lower : D * X.card ≤ ∑ e ∈ X, weightedCard G.weight (G.edges e) := by
        calc
          D * X.card = ∑ _ ∈ X, D := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ e ∈ X, weightedCard G.weight (G.edges e) :=
            Finset.sum_le_sum fun e he => hmin e he
      have hmul : D * X.card ≤ D * weightedCard G.weight (G.vertexSupport X) :=
        h_lower.trans (h_double.symm ▸ h_upper)
      exact Nat.le_of_mul_le_mul_left hmul hD_pos

/-- A weighted hypergraph is weighted `k`-uniform (`k > 0`) if every edge has `w`-weight `k`. -/
@[expose] def WeightedHypergraph.IsWeightedKUniform {V E : Type*} (G : WeightedHypergraph V E)
    (k : ℕ) : Prop :=
  0 < k ∧ ∀ e : E, weightedCard G.weight (G.edges e) = k

/-- A `k`-uniform (`k > 0`), `d`-regular weighted hypergraph has a WSDR if and only if `d ≤ k`. -/
theorem hasWSDR_iff_degree_le_of_uniform {V E : Type*} [Fintype E] [DecidableEq V]
    (G : WeightedHypergraph V E) {k d : ℕ}
    (hk : G.IsWeightedKUniform k)
    (hreg : ∀ v : V, G.degree v = d)
    (hneE : Nonempty E) :
    G.HasWSDR ↔ d ≤ k := by
  constructor
  · intro hwsdr
    have hle := (hasWSDR_iff_hall G).mp hwsdr Finset.univ
    have h_edge_sum :
        ∑ e : E, weightedCard G.weight (G.edges e) = k * Fintype.card E := by
      simp only [hk.2, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have h_vsup_sum :
        ∑ e : E, weightedCard G.weight (G.edges e) =
          d * weightedCard G.weight (G.vertexSupport Finset.univ) := by
      simp only [weightedCard]
      have hswap : ∀ e : E, (∑ v ∈ G.edges e, G.weight v) =
          ∑ v ∈ G.vertexSupport Finset.univ, if v ∈ G.edges e then G.weight v else 0 := by
        intro e
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v
        simp only [Finset.mem_filter, WeightedHypergraph.vertexSupport, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        exact ⟨fun hv => ⟨⟨e, hv⟩, hv⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl (fun e _ => hswap e), Finset.sum_comm]
      calc
        ∑ v ∈ G.vertexSupport Finset.univ,
            ∑ e ∈ Finset.univ, (if v ∈ G.edges e then G.weight v else 0)
          = ∑ v ∈ G.vertexSupport Finset.univ, G.weight v * G.degree v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
              WeightedHypergraph.degree]
        _ = d * weightedCard G.weight (G.vertexSupport Finset.univ) := by
            simp only [hreg, weightedCard]
            rw [Finset.sum_congr rfl (fun _ _ => mul_comm _ d), ← Finset.mul_sum]
    have hle' : Fintype.card E ≤ weightedCard G.weight (G.vertexSupport Finset.univ) := by
      simpa using hle
    have hmul : d * Fintype.card E ≤ k * Fintype.card E := by
      calc
        d * Fintype.card E
          ≤ d * weightedCard G.weight (G.vertexSupport Finset.univ) :=
            Nat.mul_le_mul_left d hle'
        _ = ∑ e : E, weightedCard G.weight (G.edges e) := h_vsup_sum.symm
        _ = k * Fintype.card E := h_edge_sum
    exact Nat.le_of_mul_le_mul_right hmul Fintype.card_pos
  · intro hdk
    refine hasWSDR_of_degree_le_weightedCard G ?_ ?_
    · intro e
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hk0 := hk.2 e
      rw [hem, weightedCard_empty] at hk0
      exact hk.1.ne hk0
    · intro v e
      rw [hreg v, hk.2 e]
      exact hdk

/-- Vertices covered strictly before step `t` under an edge permutation `e`. -/
@[expose] def prefixVertices {n m : ℕ} (G : WeightedHypergraph (Fin n) (Fin m))
    (e : Fin m ≃ Fin m) (t : Fin m) : Finset (Fin n) :=
  (Finset.univ.filter fun s : Fin m => s.1 < t.1).biUnion fun s => G.edges (e s)

/-- Step `t` extends the hypergraph if `G.edges (e t)` introduces a fresh vertex. -/
@[expose] def IsExtendingStep {n m : ℕ} (G : WeightedHypergraph (Fin n) (Fin m))
    (e : Fin m ≃ Fin m) (t : Fin m) : Prop :=
  (G.edges (e t) \ prefixVertices G e t).Nonempty

/-- Set of non-extending steps under edge ordering `e`. -/
@[expose] noncomputable def nonExtendingSteps {n m : ℕ}
    (G : WeightedHypergraph (Fin n) (Fin m)) (e : Fin m ≃ Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun t : Fin m => ¬IsExtendingStep G e t

/-- An edge ordering `e` is `s`-almost extending if at most `s` steps fail to introduce a fresh
vertex. -/
@[expose] def IsAlmostExtendingOrder {n m : ℕ} (G : WeightedHypergraph (Fin n) (Fin m))
    (e : Fin m ≃ Fin m) (s : ℕ) : Prop :=
  (nonExtendingSteps G e).card ≤ s

private lemma mem_prefixVertices_of_lt {n m : ℕ} {G : WeightedHypergraph (Fin n) (Fin m)}
    {e : Fin m ≃ Fin m} {s t : Fin m} (hst : s.1 < t.1) {v : Fin n} (hv : v ∈ G.edges (e s)) :
    v ∈ prefixVertices G e t :=
  Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hst⟩, hv⟩

/-- Any unit-weight hypergraph whose edges have size at least `u` and which admits an `s`-almost
extending edge ordering with `s + 1 ≤ u` has a WSDR. -/
theorem hasWSDR_of_almostExtending_uniform_lower {n m s u : ℕ}
    (G : WeightedHypergraph (Fin n) (Fin m))
    (hw : ∀ v : Fin n, G.weight v = 1)
    (hu : ∀ j : Fin m, u ≤ (G.edges j).card)
    {e : Fin m ≃ Fin m} (he : IsAlmostExtendingOrder G e s)
    (hsu : s + 1 ≤ u) :
    G.HasWSDR := by
  classical
  rw [hasWSDR_iff_hall]
  intro X
  have hwc : ∀ S : Finset (Fin n), weightedCard G.weight S = S.card := fun S => by
    simp [weightedCard, hw]
  rw [hwc]
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp
  · let Y : Finset (Fin m) := X.image e.symm
    have hYne : Y.Nonempty := hXne.image e.symm
    have hYcard : Y.card = X.card := Finset.card_image_of_injective X e.symm.injective
    let t0 : Fin m := Y.min' hYne
    have ht0_Y : t0 ∈ Y := Finset.min'_mem Y hYne
    obtain ⟨j0, hj0_X, hj0_eq⟩ := Finset.mem_image.mp ht0_Y
    have he_t0_X : e t0 ∈ X := by
      have : e t0 = j0 := by rw [← hj0_eq, e.apply_symm_apply]
      rwa [this]
    have hn_pos : 0 < n := by
      have hle : (G.edges (e t0)).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (G.edges (e t0))
      have := hu (e t0)
      omega
    let Ext : Finset (Fin m) := (Y.erase t0) \ nonExtendingSteps G e
    have hExt_prop : ∀ t ∈ Ext, IsExtendingStep G e t := fun t ht => by
      have ht_not := (Finset.mem_sdiff.mp ht).2
      simp only [nonExtendingSteps, Finset.mem_filter, Finset.mem_univ, true_and,
        not_not] at ht_not
      exact ht_not
    let rep : Fin m → Fin n := fun t =>
      if h : IsExtendingStep G e t then Classical.choose h else ⟨0, hn_pos⟩
    have hrep_spec : ∀ t ∈ Ext,
        rep t ∈ G.edges (e t) ∧ rep t ∉ prefixVertices G e t := fun t ht => by
      have hex := hExt_prop t ht
      dsimp only [rep]
      simp only [hex, ↓reduceDIte]
      exact Finset.mem_sdiff.mp (Classical.choose_spec hex)
    have hExt_sub_support : Ext.image rep ⊆ G.vertexSupport X := by
      intro v hv
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
      have htY : t ∈ Y := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp ht).1
      obtain ⟨j, hjX, hjeq⟩ := Finset.mem_image.mp htY
      have het_X : e t ∈ X := by
        have : e t = j := by rw [← hjeq, e.apply_symm_apply]
        rwa [this]
      exact Finset.mem_biUnion.mpr ⟨e t, het_X, (hrep_spec t ht).1⟩
    have ht0_sub_support : G.edges (e t0) ⊆ G.vertexSupport X := fun v hv =>
      Finset.mem_biUnion.mpr ⟨e t0, he_t0_X, hv⟩
    have hdisj : Disjoint (G.edges (e t0)) (Ext.image rep) := by
      rw [Finset.disjoint_left]
      intro v hv0 hvExt
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hvExt
      have ht_erase := (Finset.mem_sdiff.mp ht).1
      have ht_ne : t ≠ t0 := (Finset.mem_erase.mp ht_erase).1
      have ht_le : t0 ≤ t := Finset.min'_le Y t (Finset.mem_of_mem_erase ht_erase)
      have ht_lt : t0.1 < t.1 := lt_of_le_of_ne ht_le (Fin.val_ne_of_ne ht_ne.symm)
      exact (hrep_spec t ht).2 (mem_prefixVertices_of_lt ht_lt hv0)
    have hinj : Set.InjOn rep Ext := by
      intro t1 ht1 t2 ht2 heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h12 | h21
      · have hmem : rep t1 ∈ prefixVertices G e t2 :=
          mem_prefixVertices_of_lt h12 (hrep_spec t1 ht1).1
        rw [heq] at hmem
        exact (hrep_spec t2 ht2).2 hmem
      · have hmem : rep t2 ∈ prefixVertices G e t1 :=
          mem_prefixVertices_of_lt h21 (hrep_spec t2 ht2).1
        rw [← heq] at hmem
        exact (hrep_spec t1 ht1).2 hmem
    have hExt_card : Ext.card = (Ext.image rep).card :=
      (Finset.card_image_of_injOn hinj).symm
    have hExt_lower : X.card - 1 - s ≤ Ext.card := by
      have h1 : (Y.erase t0).card = X.card - 1 := by
        rw [Finset.card_erase_of_mem ht0_Y, hYcard]
      have h2 : (Y.erase t0).card ≤ Ext.card + (nonExtendingSteps G e).card := by
        refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_union_le _ _)
        by_cases hmem : x ∈ nonExtendingSteps G e
        · exact Finset.mem_union_right _ hmem
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hmem⟩)
      have h3 : (nonExtendingSteps G e).card ≤ s := he
      omega
    have hunion_sub : G.edges (e t0) ∪ Ext.image rep ⊆ G.vertexSupport X :=
      Finset.union_subset ht0_sub_support hExt_sub_support
    have hcard_union :
        (G.edges (e t0)).card + Ext.card = (G.edges (e t0) ∪ Ext.image rep).card := by
      rw [Finset.card_union_of_disjoint hdisj, hExt_card]
    have h1X : 1 ≤ X.card := Finset.one_le_card.mpr hXne
    have h_u0 : u ≤ (G.edges (e t0)).card := hu (e t0)
    have h_sup : (G.edges (e t0) ∪ Ext.image rep).card ≤ (G.vertexSupport X).card :=
      Finset.card_le_card hunion_sub
    omega

end CslibFrontier.WeightedHypergraphSDR
