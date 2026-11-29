/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Directed Uniform Hypergraphs and Shannon Capacity

This module defines loopless directed `k`-uniform hypergraphs, their diagonal-augmented edge
supports, strong products and strong powers, independent sets, independence numbers, and Shannon
capacity, and establishes supermultiplicativity under strong products and Fekete convergence.

## Main definitions

* `CslibFrontier.Combinatorics.DirectedUniformHypergraph`: a loopless directed `k`-uniform
  hypergraph on a vertex type `V`.
* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.support`: the diagonal-augmented support
  `E ∪ {(v, …, v) : v ∈ V}`.
* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.strongProd`,
  `CslibFrontier.Combinatorics.DirectedUniformHypergraph.strongPow`: the strong product `G ⊠ H`
  and iterated strong power `H^{⊠ n}`.
* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.IsIndepSet`,
  `CslibFrontier.Combinatorics.DirectedUniformHypergraph.indepNum`: independent sets and the
  independence number `α(H)`.
* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.shannonCapacity`: the Shannon capacity
  `Θ(H) = ⨆ n, α(H^{⊠ (n + 1)})^{1/(n + 1)}`.

## Main results

* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.indepNum_mul_le_strongProd`:
  `α(G) * α(H) ≤ α(G ⊠ H)`.
* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.tendsto_shannonCapacity`:
  `α(H^{⊠ n})^{1/n} → Θ(H)` as `n → ∞`.
* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.shannonCapacity_strongPow`:
  `Θ(H^{⊠ d}) = Θ(H) ^ d` for `d ≥ 1`.
* `CslibFrontier.Combinatorics.DirectedUniformHypergraph.Iso.shannonCapacity_eq`:
  isomorphic finite hypergraphs have equal Shannon capacity.
-/

namespace CslibFrontier.Combinatorics

open Filter Topology

/-- A tuple `e : Fin k → V` is constant (diagonal) if all its coordinates are equal. -/
@[expose] public def IsConstTuple {k : ℕ} {V : Type*} (e : Fin k → V) : Prop :=
  ∃ v : V, ∀ i : Fin k, e i = v

public lemma isConstTuple_const {k : ℕ} {V : Type*} (v : V) :
    IsConstTuple (fun _ : Fin k => v) :=
  ⟨v, fun _ => rfl⟩

public lemma isConstTuple_iff_forall_eq {k : ℕ} {V : Type*} [NeZero k] {e : Fin k → V} :
    IsConstTuple e ↔ ∀ i j : Fin k, e i = e j := by
  constructor
  · rintro ⟨v, hv⟩ i j
    rw [hv i, hv j]
  · intro h
    exact ⟨e 0, fun i => h i 0⟩

/-- A loopless directed `k`-uniform hypergraph on vertex type `V`. Edges are non-constant
`k`-tuples of vertices (each edge has at least two distinct coordinates). -/
@[ext]
public structure DirectedUniformHypergraph (k : ℕ) (V : Type*) where
  /-- The set of directed `k`-uniform hyperedges. -/
  edges : Set (Fin k → V)
  /-- Hyperedges are non-diagonal (no constant self-loops `(v, …, v)`). -/
  loopless : ∀ e ∈ edges, ∃ i j : Fin k, e i ≠ e j

namespace DirectedUniformHypergraph

variable {k : ℕ} {V W : Type*}

public lemma const_not_mem_edges (H : DirectedUniformHypergraph k V) (v : V) :
    (fun _ : Fin k => v) ∉ H.edges := by
  intro h
  obtain ⟨_, _, hij⟩ := H.loopless _ h
  exact hij rfl

/-- A directed `k`-uniform hypergraph is undirected if its edge set is invariant under coordinate
permutations. -/
@[expose] public def IsUndirected (H : DirectedUniformHypergraph k V) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (e : Fin k → V), e ∈ H.edges → (e ∘ σ) ∈ H.edges

/-- The support `E ∪ {(v, …, v) : v ∈ V}` of the adjacency tensor of `H`. -/
@[expose] public def support (H : DirectedUniformHypergraph k V) : Set (Fin k → V) :=
  H.edges ∪ {e | IsConstTuple e}

public lemma mem_support_iff (H : DirectedUniformHypergraph k V) (e : Fin k → V) :
    e ∈ H.support ↔ e ∈ H.edges ∨ IsConstTuple e :=
  Iff.rfl

public lemma const_mem_support (H : DirectedUniformHypergraph k V) (v : V) :
    (fun _ : Fin k => v) ∈ H.support :=
  Or.inr (isConstTuple_const v)

public lemma not_isConstTuple_of_mem_edges (H : DirectedUniformHypergraph k V) {e : Fin k → V}
    (he : e ∈ H.edges) : ¬ IsConstTuple e := by
  rintro ⟨v, hv⟩
  obtain ⟨i, j, hij⟩ := H.loopless e he
  exact hij ((hv i).trans (hv j).symm)

/-- The `{0, 1}`-valued adjacency tensor `A_H` of `H` over any semiring `R`: `1` on `H.support`
and `0` elsewhere. -/
@[expose] public noncomputable def adjTensor (R : Type*) [Zero R] [One R]
    (H : DirectedUniformHypergraph k V) : (Fin k → V) → R := fun e => by
  classical
  exact if e ∈ H.support then 1 else 0

public lemma adjTensor_apply_eq_ite {R : Type*} [Zero R] [One R]
    (H : DirectedUniformHypergraph k V) (e : Fin k → V) [Decidable (e ∈ H.support)] :
    H.adjTensor R e = if e ∈ H.support then 1 else 0 := by
  classical
  simp only [adjTensor]
  split_ifs <;> rfl

public lemma adjTensor_eq_one_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (H : DirectedUniformHypergraph k V) (e : Fin k → V) :
    H.adjTensor R e = 1 ↔ e ∈ H.support := by
  classical
  rw [adjTensor_apply_eq_ite]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h0 => absurd h0.symm (NeZero.ne 1), fun h' => absurd h' h⟩

public lemma adjTensor_ne_zero_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (H : DirectedUniformHypergraph k V) (e : Fin k → V) :
    H.adjTensor R e ≠ 0 ↔ e ∈ H.support := by
  classical
  rw [adjTensor_apply_eq_ite]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => NeZero.ne 1⟩
  · exact ⟨fun h0 => absurd rfl h0, fun h' => absurd h' h⟩

/-- The strong product `G ⊠ H` of two directed `k`-uniform hypergraphs. -/
@[expose] public def strongProd (G : DirectedUniformHypergraph k V)
    (H : DirectedUniformHypergraph k W) : DirectedUniformHypergraph k (V × W) where
  edges := {e |
    (IsConstTuple (Prod.fst ∘ e) ∧ (Prod.snd ∘ e) ∈ H.edges) ∨
    ((Prod.fst ∘ e) ∈ G.edges ∧ IsConstTuple (Prod.snd ∘ e)) ∨
    ((Prod.fst ∘ e) ∈ G.edges ∧ (Prod.snd ∘ e) ∈ H.edges)}
  loopless := by
    rintro e (⟨_, hw⟩ | ⟨hv, _⟩ | ⟨hv, _⟩)
    · obtain ⟨i, j, hij⟩ := H.loopless _ hw
      exact ⟨i, j, fun h => hij (congrArg Prod.snd h)⟩
    · obtain ⟨i, j, hij⟩ := G.loopless _ hv
      exact ⟨i, j, fun h => hij (congrArg Prod.fst h)⟩
    · obtain ⟨i, j, hij⟩ := G.loopless _ hv
      exact ⟨i, j, fun h => hij (congrArg Prod.fst h)⟩

public lemma mem_strongProd_edges_iff (G : DirectedUniformHypergraph k V)
    (H : DirectedUniformHypergraph k W) (e : Fin k → V × W) :
    e ∈ (G.strongProd H).edges ↔
      (Prod.fst ∘ e) ∈ G.support ∧ (Prod.snd ∘ e) ∈ H.support ∧
      ((Prod.fst ∘ e) ∈ G.edges ∨ (Prod.snd ∘ e) ∈ H.edges) := by
  simp only [strongProd, Set.mem_ofPred_eq, support, Set.mem_union]
  tauto

public lemma mem_strongProd_support_iff (G : DirectedUniformHypergraph k V)
    (H : DirectedUniformHypergraph k W) (e : Fin k → V × W) :
    e ∈ (G.strongProd H).support ↔ (Prod.fst ∘ e) ∈ G.support ∧ (Prod.snd ∘ e) ∈ H.support := by
  constructor
  · rintro (he | ⟨⟨v, w⟩, h⟩)
    · rw [mem_strongProd_edges_iff] at he
      exact ⟨he.1, he.2.1⟩
    · exact ⟨Or.inr ⟨v, fun i => congrArg Prod.fst (h i)⟩,
        Or.inr ⟨w, fun i => congrArg Prod.snd (h i)⟩⟩
  · rintro ⟨h1, h2⟩
    rcases h1 with h1e | ⟨v, hv⟩
    · exact Or.inl ((mem_strongProd_edges_iff G H e).mpr ⟨Or.inl h1e, h2, Or.inl h1e⟩)
    · rcases h2 with h2e | ⟨w, hw⟩
      · exact Or.inl ((mem_strongProd_edges_iff G H e).mpr
          ⟨Or.inr ⟨v, hv⟩, Or.inl h2e, Or.inr h2e⟩)
      · exact Or.inr ⟨(v, w), fun i => Prod.ext (hv i) (hw i)⟩

/-- The `n`-th strong power `H^{⊠ n}` on vertex set `Fin n → V`. A `k`-tuple of vectors is an
edge iff every coordinate slice lies in `H.support` and at least one lies in `H.edges`. -/
@[expose] public def strongPow (H : DirectedUniformHypergraph k V) (n : ℕ) :
    DirectedUniformHypergraph k (Fin n → V) where
  edges := {e | (∀ j : Fin n, (fun i => e i j) ∈ H.support) ∧
    ∃ j : Fin n, (fun i => e i j) ∈ H.edges}
  loopless := by
    rintro e ⟨_, j, hj⟩
    obtain ⟨i₁, i₂, hi⟩ := H.loopless _ hj
    exact ⟨i₁, i₂, fun h => hi (congrFun h j)⟩

public lemma mem_strongPow_edges_iff (H : DirectedUniformHypergraph k V) (n : ℕ)
    (e : Fin k → Fin n → V) :
    e ∈ (H.strongPow n).edges ↔
      (∀ j : Fin n, (fun i => e i j) ∈ H.support) ∧
      ∃ j : Fin n, (fun i => e i j) ∈ H.edges :=
  Iff.rfl

public lemma mem_strongPow_support_iff (H : DirectedUniformHypergraph k V) (n : ℕ)
    (e : Fin k → Fin n → V) :
    e ∈ (H.strongPow n).support ↔ ∀ j : Fin n, (fun i => e i j) ∈ H.support := by
  constructor
  · rintro (he | ⟨v, hv⟩) j
    · exact he.1 j
    · exact Or.inr ⟨v j, fun i => congrFun (hv i) j⟩
  · intro h
    by_cases hex : ∃ j : Fin n, (fun i => e i j) ∈ H.edges
    · exact Or.inl ⟨h, hex⟩
    · push Not at hex
      have hconst : ∀ j : Fin n, IsConstTuple (fun i => e i j) := fun j =>
        (h j).resolve_left (hex j)
      choose v hv using hconst
      exact Or.inr ⟨v, fun i => funext fun j => hv j i⟩

/-- An independent set in `H` is a subset `S ⊆ V` containing no hyperedge of `H`. -/
@[expose] public def IsIndepSet (H : DirectedUniformHypergraph k V) (S : Set V) : Prop :=
  ∀ e ∈ H.edges, ∃ i : Fin k, e i ∉ S

public lemma isIndepSet_iff (H : DirectedUniformHypergraph k V) (S : Set V) :
    H.IsIndepSet S ↔ ∀ e ∈ H.edges, ¬ (∀ i : Fin k, e i ∈ S) := by
  simp only [IsIndepSet, not_forall]

public lemma isIndepSet_empty (H : DirectedUniformHypergraph k V) :
    H.IsIndepSet (∅ : Set V) := by
  intro e he
  obtain ⟨i, -, -⟩ := H.loopless e he
  exact ⟨i, Set.notMem_empty _⟩

public lemma isIndepSet_singleton (H : DirectedUniformHypergraph k V) (v : V) :
    H.IsIndepSet ({v} : Set V) := by
  intro e he
  by_contra h
  push Not at h
  obtain ⟨i, j, hij⟩ := H.loopless e he
  exact hij ((Set.mem_singleton_iff.mp (h i)).trans (Set.mem_singleton_iff.mp (h j)).symm)

public lemma IsIndepSet.mono {H : DirectedUniformHypergraph k V} {S T : Set V}
    (hT : H.IsIndepSet T) (hST : S ⊆ T) : H.IsIndepSet S := by
  intro e he
  obtain ⟨i, hi⟩ := hT e he
  exact ⟨i, fun hmem => hi (hST hmem)⟩

public lemma IsIndepSet.prod {G : DirectedUniformHypergraph k V}
    {H : DirectedUniformHypergraph k W} {S : Set V} {T : Set W}
    (hS : G.IsIndepSet S) (hT : H.IsIndepSet T) :
    (G.strongProd H).IsIndepSet (S ×ˢ T) := by
  intro e he
  rw [mem_strongProd_edges_iff] at he
  rcases he.2.2 with hG | hH
  · obtain ⟨i, hi⟩ := hS _ hG
    exact ⟨i, fun hmem => hi hmem.1⟩
  · obtain ⟨i, hi⟩ := hT _ hH
    exact ⟨i, fun hmem => hi hmem.2⟩

/-- An isomorphism of directed `k`-uniform hypergraphs. -/
public structure Iso (G : DirectedUniformHypergraph k V) (H : DirectedUniformHypergraph k W) where
  /-- The underlying bijection on vertices. -/
  toEquiv : V ≃ W
  /-- Preservation of hyperedges. -/
  map_mem_edges_iff : ∀ e : Fin k → V, (toEquiv ∘ e) ∈ H.edges ↔ e ∈ G.edges

/-- The independence number `α(H)`: maximum cardinality of an independent set in `H`. -/
@[expose] public noncomputable def indepNum (H : DirectedUniformHypergraph k V) : ℕ :=
  sSup {s : ℕ | ∃ S : Finset V, H.IsIndepSet (S : Set V) ∧ S.card = s}

public lemma bddAbove_indepNum_set [Finite V] (H : DirectedUniformHypergraph k V) :
    BddAbove {s : ℕ | ∃ S : Finset V, H.IsIndepSet (S : Set V) ∧ S.card = s} := by
  let _ := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro s ⟨S, -, rfl⟩
  exact S.card_le_univ

public lemma card_le_indepNum [Finite V] {H : DirectedUniformHypergraph k V} {S : Finset V}
    (hS : H.IsIndepSet (S : Set V)) : S.card ≤ H.indepNum :=
  le_csSup (bddAbove_indepNum_set H) ⟨S, hS, rfl⟩

public lemma exists_isIndepSet_card_eq_indepNum [Finite V] (H : DirectedUniformHypergraph k V) :
    ∃ S : Finset V, H.IsIndepSet (S : Set V) ∧ S.card = H.indepNum := by
  have hne : {s : ℕ | ∃ S : Finset V, H.IsIndepSet (S : Set V) ∧ S.card = s}.Nonempty :=
    ⟨0, ∅, by simpa using H.isIndepSet_empty, Finset.card_empty⟩
  exact Nat.sSup_mem hne (bddAbove_indepNum_set H)

public lemma indepNum_le_card [Fintype V] (H : DirectedUniformHypergraph k V) :
    H.indepNum ≤ Fintype.card V := by
  refine csSup_le' ?_
  rintro s ⟨S, -, rfl⟩
  exact S.card_le_univ

public lemma one_le_indepNum [Finite V] [Nonempty V] (H : DirectedUniformHypergraph k V) :
    1 ≤ H.indepNum := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := card_le_indepNum (H := H) (S := {v}) (by simpa using H.isIndepSet_singleton v)
  simpa using h

private lemma Iso.indepNum_le [Finite V] [Finite W] {G : DirectedUniformHypergraph k V}
    {H : DirectedUniformHypergraph k W} (e : G.Iso H) : G.indepNum ≤ H.indepNum := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isIndepSet_card_eq_indepNum G
  have himg : H.IsIndepSet ((S.image e.toEquiv : Finset W) : Set W) := by
    intro ed hed
    have hpre : (e.toEquiv.symm ∘ ed) ∈ G.edges := by
      rw [← e.map_mem_edges_iff]
      have : e.toEquiv ∘ (e.toEquiv.symm ∘ ed) = ed := by ext i; simp
      rwa [this]
    obtain ⟨i, hi⟩ := hS _ hpre
    refine ⟨i, ?_⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, not_exists, not_and]
    intro a ha heq
    apply hi
    have hsub : e.toEquiv.symm (ed i) = a := by rw [← heq, Equiv.symm_apply_apply]
    change e.toEquiv.symm (ed i) ∈ (S : Set V)
    rw [hsub]
    exact ha
  rw [← hcard, ← Finset.card_image_of_injective S e.toEquiv.injective]
  exact card_le_indepNum himg

public lemma Iso.indepNum_eq [Finite V] [Finite W] {G : DirectedUniformHypergraph k V}
    {H : DirectedUniformHypergraph k W} (iso : G.Iso H) : G.indepNum = H.indepNum := by
  refine le_antisymm iso.indepNum_le (Iso.indepNum_le ⟨iso.toEquiv.symm, fun ed => ?_⟩)
  rw [← iso.map_mem_edges_iff]
  have : iso.toEquiv ∘ (iso.toEquiv.symm ∘ ed) = ed := by ext i; simp
  rw [this]

/-- Supermultiplicativity of the independence number under strong product:
`α(G) · α(H) ≤ α(G ⊠ H)`. -/
public theorem indepNum_mul_le_strongProd [Finite V] [Finite W]
    (G : DirectedUniformHypergraph k V) (H : DirectedUniformHypergraph k W) :
    G.indepNum * H.indepNum ≤ (G.strongProd H).indepNum := by
  obtain ⟨S, hS, hSc⟩ := exists_isIndepSet_card_eq_indepNum G
  obtain ⟨T, hT, hTc⟩ := exists_isIndepSet_card_eq_indepNum H
  have hprod : (G.strongProd H).IsIndepSet ((S ×ˢ T : Finset (V × W)) : Set (V × W)) := by
    rw [Finset.coe_product]
    exact hS.prod hT
  calc G.indepNum * H.indepNum = S.card * T.card := by rw [hSc, hTc]
    _ = (S ×ˢ T).card := (Finset.card_product S T).symm
    _ ≤ (G.strongProd H).indepNum := card_le_indepNum hprod

/-- Canonical isomorphism `H^{⊠ (m + n)} ≃ H^{⊠ m} ⊠ H^{⊠ n}`. -/
public def strongPowAddIso (H : DirectedUniformHypergraph k V) (m n : ℕ) :
    (H.strongPow (m + n)).Iso ((H.strongPow m).strongProd (H.strongPow n)) where
  toEquiv :=
    { toFun := fun f => (fun i => f (Fin.castAdd n i), fun j => f (Fin.natAdd m j))
      invFun := fun p => Fin.addCases p.1 p.2
      left_inv := fun f => by
        ext x
        refine Fin.addCases (fun i => ?_) (fun j => ?_) x <;> simp
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext i <;> simp }
  map_mem_edges_iff := fun e => by
    rw [mem_strongProd_edges_iff, mem_strongPow_edges_iff, mem_strongPow_support_iff,
      mem_strongPow_support_iff, mem_strongPow_edges_iff, mem_strongPow_edges_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun j => Fin.addCases h1 h2 j, ?_⟩
      rcases h3 with ⟨_, i, hi⟩ | ⟨_, j, hj⟩
      · exact ⟨Fin.castAdd n i, hi⟩
      · exact ⟨Fin.natAdd m j, hj⟩
    · rintro ⟨hall, x, hx⟩
      refine ⟨fun i => hall (Fin.castAdd n i), fun j => hall (Fin.natAdd m j), ?_⟩
      refine Fin.addCases (fun i hi => Or.inl ⟨fun a => hall (Fin.castAdd n a), i, hi⟩)
        (fun j hj => Or.inr ⟨fun b => hall (Fin.natAdd m b), j, hj⟩) x hx

/-- Canonical isomorphism `(H^{⊠ d})^{⊠ n} ≃ H^{⊠ (d * n)}`. -/
public def strongPowMulIso (H : DirectedUniformHypergraph k V) (d n : ℕ) :
    ((H.strongPow d).strongPow n).Iso (H.strongPow (d * n)) :=
  let eqv : (Fin n × Fin d) ≃ Fin (d * n) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm n d))
  { toEquiv := (Equiv.curry (Fin n) (Fin d) V).symm.trans
      (Equiv.arrowCongr eqv (Equiv.refl V))
    map_mem_edges_iff := fun e => by
      rw [mem_strongPow_edges_iff, mem_strongPow_edges_iff]
      constructor
      · rintro ⟨hall, x, hx⟩
        refine ⟨fun j => ?_, ?_⟩
        · rw [mem_strongPow_support_iff]
          intro i
          have := hall (eqv (j, i))
          simpa using this
        · refine ⟨(eqv.symm x).1, ?_⟩
          rw [mem_strongPow_edges_iff]
          refine ⟨fun i => ?_, (eqv.symm x).2, hx⟩
          have := hall (eqv ((eqv.symm x).1, i))
          simpa using this
      · rintro ⟨hall, j, hj⟩
        rw [mem_strongPow_edges_iff] at hj
        refine ⟨fun x => ?_, ?_⟩
        · have hj' := hall (eqv.symm x).1
          rw [mem_strongPow_support_iff] at hj'
          exact hj' (eqv.symm x).2
        · obtain ⟨i, hi⟩ := hj.2
          refine ⟨eqv (j, i), ?_⟩
          simpa using hi }

/-- Canonical isomorphism `H^{⊠ 1} ≃ H`. -/
public def strongPowOneIso (H : DirectedUniformHypergraph k V) :
    (H.strongPow 1).Iso H where
  toEquiv := Equiv.funUnique (Fin 1) V
  map_mem_edges_iff := fun e => by
    rw [mem_strongPow_edges_iff]
    constructor
    · intro h
      exact ⟨fun j => by rw [Fin.eq_zero j]; exact Or.inl h, 0, h⟩
    · rintro ⟨_, j, hj⟩
      rwa [Fin.eq_zero j] at hj

public lemma indepNum_strongPow_one [Finite V] (H : DirectedUniformHypergraph k V) :
    (H.strongPow 1).indepNum = H.indepNum :=
  (strongPowOneIso H).indepNum_eq

public lemma indepNum_strongPow_add [Finite V] (H : DirectedUniformHypergraph k V) (m n : ℕ) :
    (H.strongPow m).indepNum * (H.strongPow n).indepNum ≤ (H.strongPow (m + n)).indepNum := by
  rw [(strongPowAddIso H m n).indepNum_eq]
  exact indepNum_mul_le_strongProd (H.strongPow m) (H.strongPow n)

public lemma indepNum_strongPow_mul [Finite V] (H : DirectedUniformHypergraph k V) (d n : ℕ) :
    ((H.strongPow d).strongPow n).indepNum = (H.strongPow (d * n)).indepNum :=
  (strongPowMulIso H d n).indepNum_eq

public lemma indepNum_strongPow_le [Fintype V] (H : DirectedUniformHypergraph k V) (n : ℕ) :
    (H.strongPow n).indepNum ≤ (Fintype.card V) ^ n := by
  simpa [Fintype.card_fun, Fintype.card_fin] using indepNum_le_card (H.strongPow n)

/-- The Shannon capacity `Θ(H) = sup_{n ≥ 1} α(H^{⊠ n})^{1/n}` of a directed `k`-uniform
hypergraph. By Fekete's lemma (`tendsto_shannonCapacity`), this equals
`lim_{n → ∞} α(H^{⊠ n})^{1/n}` on finite vertex sets. -/
@[expose] public noncomputable def shannonCapacity
    (H : DirectedUniformHypergraph k V) : ℝ :=
  ⨆ n : ℕ, ((H.strongPow (n + 1)).indepNum : ℝ) ^ ((n + 1 : ℝ)⁻¹)

private lemma rpow_inv_succ_le_of_le_pow {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (n : ℕ)
    (h : a ≤ t ^ (n + 1)) : a ^ ((n + 1 : ℝ)⁻¹) ≤ t :=
  (Real.rpow_inv_le_iff_of_pos ha ht (by positivity)).2 (by exact_mod_cast h)

public lemma rpow_indepNum_strongPow_le_card [Fintype V] (H : DirectedUniformHypergraph k V)
    (n : ℕ) :
    ((H.strongPow (n + 1)).indepNum : ℝ) ^ ((n + 1 : ℝ)⁻¹) ≤ Fintype.card V :=
  rpow_inv_succ_le_of_le_pow (Nat.cast_nonneg _) (Nat.cast_nonneg _) n
    (by exact_mod_cast indepNum_strongPow_le H (n + 1))

public lemma bddAbove_range_rpow_indepNum [Finite V] (H : DirectedUniformHypergraph k V) :
    BddAbove (Set.range fun n : ℕ => ((H.strongPow (n + 1)).indepNum : ℝ) ^ ((n + 1 : ℝ)⁻¹)) := by
  let _ := Fintype.ofFinite V
  exact ⟨Fintype.card V, by rintro _ ⟨n, rfl⟩; exact rpow_indepNum_strongPow_le_card H n⟩

public lemma rpow_indepNum_strongPow_le_shannonCapacity [Finite V]
    (H : DirectedUniformHypergraph k V) {n : ℕ} (hn : 1 ≤ n) :
    ((H.strongPow n).indepNum : ℝ) ^ ((n : ℝ)⁻¹) ≤ H.shannonCapacity := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : ((H.strongPow (m + 1)).indepNum : ℝ) ^ ((m + 1 : ℝ)⁻¹) ≤ H.shannonCapacity :=
    le_ciSup (bddAbove_range_rpow_indepNum H) m
  rwa [Nat.cast_add, Nat.cast_one]

public lemma shannonCapacity_nonneg (H : DirectedUniformHypergraph k V) :
    0 ≤ H.shannonCapacity :=
  Real.iSup_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

public lemma shannonCapacity_le_card [Fintype V] (H : DirectedUniformHypergraph k V) :
    H.shannonCapacity ≤ Fintype.card V :=
  ciSup_le (rpow_indepNum_strongPow_le_card H)

public lemma shannonCapacity_le {H : DirectedUniformHypergraph k V} {t : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → ((H.strongPow n).indepNum : ℝ) ≤ t ^ n) :
    H.shannonCapacity ≤ t := by
  have ht : 0 ≤ t := by
    have := h 1 le_rfl
    simpa using (Nat.cast_nonneg _).trans this
  exact ciSup_le fun n => rpow_inv_succ_le_of_le_pow (Nat.cast_nonneg _) ht n
    (h (n + 1) (Nat.succ_pos n))

public lemma indepNum_le_shannonCapacity [Finite V] (H : DirectedUniformHypergraph k V) :
    (H.indepNum : ℝ) ≤ H.shannonCapacity := by
  simpa [indepNum_strongPow_one] using rpow_indepNum_strongPow_le_shannonCapacity H le_rfl

public lemma shannonCapacity_eq_zero_of_isEmpty [IsEmpty V]
    (H : DirectedUniformHypergraph k V) : H.shannonCapacity = 0 := by
  let _ := Fintype.ofIsEmpty (α := V)
  exact le_antisymm (by simpa using H.shannonCapacity_le_card) H.shannonCapacity_nonneg

/-- Fekete's lemma for directed hypergraph Shannon capacity:
`α(H^{⊠ n})^{1/n} → Θ(H)` as `n → ∞`. -/
public theorem tendsto_shannonCapacity [Finite V] (H : DirectedUniformHypergraph k V) :
    Tendsto (fun n : ℕ => ((H.strongPow (n + 1)).indepNum : ℝ) ^ ((n + 1 : ℝ)⁻¹)) atTop
      (𝓝 H.shannonCapacity) := by
  let _ := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [shannonCapacity_eq_zero_of_isEmpty]
    refine tendsto_const_nhds.congr fun n => ?_
    have h0 : (H.strongPow (n + 1)).indepNum = 0 := by
      have hle := indepNum_strongPow_le H (n + 1)
      rw [Fintype.card_eq_zero, zero_pow (Nat.succ_ne_zero n)] at hle
      exact Nat.le_zero.mp hle
    rw [h0, Nat.cast_zero, Real.zero_rpow (by positivity)]
  set a : ℕ → ℝ := fun n => ((H.strongPow n).indepNum : ℝ) with ha
  have hapos : ∀ n, 0 < a n := fun n => Nat.cast_pos.2 (one_le_indepNum (H.strongPow n))
  set u : ℕ → ℝ := fun n => (a n)⁻¹ with hu
  have hsub : Submultiplicative u := fun m n => by
    simpa only [hu, ← mul_inv] using inv_anti₀ (mul_pos (hapos m) (hapos n))
      (by simpa only [ha, Nat.cast_mul] using
        (Nat.cast_le (α := ℝ)).2 (indepNum_strongPow_add H m n))
  have hunn : ∀ n, 0 ≤ u n := fun n => (inv_pos.2 (hapos n)).le
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hlow : (Fintype.card V : ℝ)⁻¹ ≤ hsub.lim := by
    change _ ≤ sInf _
    refine le_csInf (Set.nonempty_Ici.image _) ?_
    rintro _ ⟨n, hn, rfl⟩
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 hn
    have h1 : (Fintype.card V : ℝ)⁻¹ ^ n ≤ u n := by
      simpa only [hu, ha, inv_pow, Nat.cast_pow] using inv_anti₀ (hapos n)
        (Nat.cast_le.2 (indepNum_strongPow_le H n))
    calc (Fintype.card V : ℝ)⁻¹ = ((Fintype.card V : ℝ)⁻¹ ^ n) ^ (n : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) hn0).symm
      _ ≤ u n ^ (n : ℝ)⁻¹ := by gcongr
  have hLpos : 0 < hsub.lim := lt_of_lt_of_le (by positivity) hlow
  have hT : Tendsto (fun n => a n ^ (n : ℝ)⁻¹) atTop (𝓝 hsub.lim⁻¹) := by
    refine ((hsub.tendsto_lim hunn).inv₀ hLpos.ne').congr fun n => ?_
    simp only [hu, Real.inv_rpow (hapos n).le, inv_inv]
  have hT' : Tendsto (fun n : ℕ => a (n + 1) ^ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 hsub.lim⁻¹) :=
    (tendsto_add_atTop_iff_nat 1).2 hT
  have hS : H.shannonCapacity = hsub.lim⁻¹ := by
    refine le_antisymm (ciSup_le fun n => ?_) (le_of_tendsto' hT' fun n => ?_)
    · simpa only [hu, Real.inv_rpow (Nat.cast_nonneg _), inv_inv, ha, Nat.cast_add,
          Nat.cast_one] using
        inv_anti₀ hLpos (hsub.lim_le_rpow hunn (Nat.add_one_ne_zero n))
    · simpa [ha, Nat.cast_add, Nat.cast_one] using
        rpow_indepNum_strongPow_le_shannonCapacity H (Nat.succ_pos n)
  rw [hS]
  simpa [ha, Nat.cast_add, Nat.cast_one] using hT'

/-- The Shannon capacity of the `d`-th strong power satisfies `Θ(H^{⊠ d}) = Θ(H) ^ d` for
`d ≥ 1`. -/
public theorem shannonCapacity_strongPow [Finite V] (H : DirectedUniformHypergraph k V)
    {d : ℕ} (hd : 1 ≤ d) :
    (H.strongPow d).shannonCapacity = H.shannonCapacity ^ d := by
  have hhd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hseq : Tendsto
      (fun n : ℕ => (((H.strongPow d).strongPow (n + 1)).indepNum : ℝ) ^ ((n + 1 : ℝ)⁻¹))
      atTop (𝓝 (H.shannonCapacity ^ d)) := by
    have hsub : Tendsto
        (fun n : ℕ => ((H.strongPow (d * (n + 1))).indepNum : ℝ) ^ ((d * (n + 1) : ℝ)⁻¹))
        atTop (𝓝 H.shannonCapacity) := by
      have h1 := H.tendsto_shannonCapacity
      have hmono : Tendsto (fun n : ℕ => d * (n + 1) - 1) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        refine ⟨b, fun n hn => ?_⟩
        have : 1 * (n + 1) ≤ d * (n + 1) := Nat.mul_le_mul_right _ hd
        omega
      refine (h1.comp hmono).congr fun n => ?_
      have hpos : 1 ≤ d * (n + 1) := Nat.mul_pos hd (Nat.succ_pos n)
      have heq : d * (n + 1) - 1 + 1 = d * (n + 1) := Nat.sub_add_cancel hpos
      have hcast : ((d * (n + 1) - 1 : ℕ) : ℝ) + 1 = (d : ℝ) * ((n : ℝ) + 1) := by
        exact_mod_cast heq
      simp only [Function.comp_apply, hcast]
      rw [heq]
    have hpow := hsub.pow d
    refine hpow.congr fun n => ?_
    rw [indepNum_strongPow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    have hnp : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hhd, hnp]
  exact tendsto_nhds_unique (H.strongPow d).tendsto_shannonCapacity hseq

/-- If `H` has `|V|` vertices and `H^{⊠ n}` (`n ≥ 1`) has an independent set of size `s`, then
`s^{1/n} ≤ Θ(H) ≤ |V|`. -/
public theorem rpow_le_shannonCapacity_and_le_card [Fintype V]
    (H : DirectedUniformHypergraph k V) {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n → V)} (hS : (H.strongPow n).IsIndepSet (S : Set (Fin n → V))) :
    (S.card : ℝ) ^ ((n : ℝ)⁻¹) ≤ H.shannonCapacity ∧ H.shannonCapacity ≤ Fintype.card V := by
  refine ⟨?_, H.shannonCapacity_le_card⟩
  calc (S.card : ℝ) ^ ((n : ℝ)⁻¹)
      ≤ ((H.strongPow n).indepNum : ℝ) ^ ((n : ℝ)⁻¹) := by
        gcongr
        exact_mod_cast card_le_indepNum hS
    _ ≤ H.shannonCapacity := rpow_indepNum_strongPow_le_shannonCapacity H hn

/-- The inverse of a hypergraph isomorphism. -/
public def Iso.symm {G : DirectedUniformHypergraph k V} {H : DirectedUniformHypergraph k W}
    (iso : G.Iso H) : H.Iso G where
  toEquiv := iso.toEquiv.symm
  map_mem_edges_iff := fun e => by
    rw [← iso.map_mem_edges_iff]
    have : iso.toEquiv ∘ (iso.toEquiv.symm ∘ e) = e := by ext i; simp
    rw [this]

/-- Hypergraph isomorphism lifts to strong powers. -/
public def Iso.strongPow {G : DirectedUniformHypergraph k V} {H : DirectedUniformHypergraph k W}
    (iso : G.Iso H) (n : ℕ) : (G.strongPow n).Iso (H.strongPow n) where
  toEquiv := Equiv.arrowCongr (Equiv.refl (Fin n)) iso.toEquiv
  map_mem_edges_iff := fun e => by
    have hsupp : ∀ j : Fin n,
        (fun i => iso.toEquiv (e i j)) ∈ H.support ↔ (fun i => e i j) ∈ G.support := by
      intro j
      simp only [mem_support_iff]
      constructor
      · rintro (he | ⟨w, hw⟩)
        · exact Or.inl ((iso.map_mem_edges_iff (fun i => e i j)).mp he)
        · exact Or.inr ⟨iso.toEquiv.symm w, fun i => by
            have := congrArg iso.toEquiv.symm (hw i)
            simpa using this⟩
      · rintro (he | ⟨v, hv⟩)
        · exact Or.inl ((iso.map_mem_edges_iff (fun i => e i j)).mpr he)
        · exact Or.inr ⟨iso.toEquiv v, fun i => congrArg iso.toEquiv (hv i)⟩
    rw [mem_strongPow_edges_iff, mem_strongPow_edges_iff]
    constructor
    · rintro ⟨hall, j, hj⟩
      exact ⟨fun t => (hsupp t).mp (hall t), j, (iso.map_mem_edges_iff (fun i => e i j)).mp hj⟩
    · rintro ⟨hall, j, hj⟩
      exact ⟨fun t => (hsupp t).mpr (hall t), j, (iso.map_mem_edges_iff (fun i => e i j)).mpr hj⟩

/-- Isomorphic finite hypergraphs have equal Shannon capacity. -/
public theorem Iso.shannonCapacity_eq [Finite V] [Finite W]
    {G : DirectedUniformHypergraph k V} {H : DirectedUniformHypergraph k W}
    (iso : G.Iso H) : G.shannonCapacity = H.shannonCapacity := by
  simp only [shannonCapacity]
  congr 1
  ext n
  rw [(iso.strongPow (n + 1)).indepNum_eq]

end DirectedUniformHypergraph

end CslibFrontier.Combinatorics
