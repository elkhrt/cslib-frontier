module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.DeltaMatroid.Symmetric
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Order.SymmDiff

/-!
# Matching Gadgets and Alternating-Component Partitions for Delta-Matroids

Formalizes finite matching gadgets with mandatory (`{1}`) and optional (`{0, 1}`) internal degree
constraints, their reduction to induced-subgraph perfect matchings via pendant leaves, and the
alternating-component singleton-and-pair partition theorem for matching-realizable Boolean
relations, implying that every nonempty matching-realizable relation is a delta-matroid.

## Main definitions

* `CslibFrontier.MatchingGadget`: finite simple graph on `Fin n ⊕ V` whose dangling vertices
  `Fin n` each have degree `1` and form an independent set, with internal saturation flags
  `mustCover : V → Bool`.
* `CslibFrontier.MatchingGadget.Realizes`: realization of a Boolean tuple by a matching covering
  selected dangling vertices and all mandatory internal vertices.
* `CslibFrontier.IsMatchingRealizableRel`: existence of a finite matching gadget realizing an
  `n`-ary Boolean relation.

## Main results

* `CslibFrontier.MatchingGadget.realizes_iff_exists_induced_perfectMatching`: equivalence between
  matching-gadget realization and induced-subgraph perfect matchings after attaching pendant leaves
  to optional internal vertices.
* `CslibFrontier.IsMatchingRealizableRel.exists_singleton_pair_partition`: for any
  matching-realizable relation `R` and `α₁, α₂ ∈ R`, the difference set partitions into singletons
  and pairs whose arbitrary unions can be simultaneously flipped in both `α₁` and `α₂` while staying
  in `R`.
* `CslibFrontier.IsMatchingRealizableRel.isDeltaMatroid`: every nonempty matching-realizable
  Boolean relation is a delta-matroid.
-/

public section

open Finset Function
open scoped symmDiff

namespace CslibFrontier

/-- A matching gadget of arity `n` with internal vertex type `V`, consisting of a simple graph on
`Fin n ⊕ V` where every dangling vertex `.inl u` (`u : Fin n`) has degree `1`, no two dangling
vertices are adjacent, and each internal vertex `v : V` carries either `{1}` (`mustCover v = true`)
or `{0, 1}` (`mustCover v = false`). -/
structure MatchingGadget (V : Type*) [Fintype V] (n : ℕ) where
  /-- Underlying simple graph on dangling (`Fin n`) and internal (`V`) vertices. -/
  graph : SimpleGraph (Fin n ⊕ V)
  /-- Each dangling vertex has degree `1` in `graph`. -/
  deg_dangling_eq_one : ∀ u : Fin n, (open scoped Classical in graph.degree (.inl u)) = 1
  /-- Dangling vertices form an independent set in `graph`. -/
  no_dangling_adj : ∀ u₁ u₂ : Fin n, ¬ graph.Adj (.inl u₁) (.inl u₂)
  /-- Internal constraint label: `true` represents `{1}` (must saturate), `false` represents
  `{0, 1}` (optional). -/
  mustCover : V → Bool

namespace MatchingGadget

section Core

variable {V : Type*} [Fintype V] {n : ℕ}

/-- A matching gadget `gad` realizes a Boolean tuple `α : Fin n → Bool` if `gad.graph` has a
matching `M` whose covered dangling vertices are `{u | α u = true}` and which covers every internal
vertex `v : V` with `gad.mustCover v = true`. -/
@[expose]
def Realizes (gad : MatchingGadget V n) (α : Fin n → Bool) : Prop :=
  ∃ M : gad.graph.Subgraph, M.IsMatching ∧
    (∀ u : Fin n, Sum.inl u ∈ M.verts ↔ α u = true) ∧
    (∀ v : V, gad.mustCover v = true → Sum.inr v ∈ M.verts)

/-- A matching gadget `gad` realizes an `n`-ary Boolean relation `R : Set (Fin n → Bool)` if
`∀ α, α ∈ R ↔ gad.Realizes α`. -/
@[expose]
def RealizesRel (gad : MatchingGadget V n) (R : Set (Fin n → Bool)) : Prop :=
  ∀ α : Fin n → Bool, α ∈ R ↔ gad.Realizes α

/-- Optional internal vertices `{v : V // gad.mustCover v = false}` receiving pendant leaves in the
perfect-matching reduction. -/
abbrev OptionalVert (gad : MatchingGadget V n) : Type _ :=
  {v : V // gad.mustCover v = false}

/-- Inclusion of `Fin n ⊕ V` into `Fin n ⊕ V ⊕ gad.OptionalVert`. -/
@[expose]
def liftVert (gad : MatchingGadget V n) : Fin n ⊕ V → Fin n ⊕ V ⊕ gad.OptionalVert
  | .inl u => .inl u
  | .inr v => .inr (.inl v)

private theorem liftVert_injective (gad : MatchingGadget V n) :
    Function.Injective gad.liftVert := by
  rintro (u₁ | v₁) (u₂ | v₂) h <;> simp [liftVert] at h <;> simpa using h

/-- Augmented perfect-matching graph on `Fin n ⊕ V ⊕ gad.OptionalVert` obtained by attaching a new
degree-`1` leaf `.inr (.inr x)` to each optional internal vertex `.inr (.inl x.1)`. -/
def augmentedGraph (gad : MatchingGadget V n) :
    SimpleGraph (Fin n ⊕ V ⊕ gad.OptionalVert) where
  Adj a b :=
    match a, b with
    | .inl u₁, .inl u₂ => gad.graph.Adj (.inl u₁) (.inl u₂)
    | .inl u, .inr (.inl v) => gad.graph.Adj (.inl u) (.inr v)
    | .inr (.inl v), .inl u => gad.graph.Adj (.inr v) (.inl u)
    | .inr (.inl v₁), .inr (.inl v₂) => gad.graph.Adj (.inr v₁) (.inr v₂)
    | .inr (.inl v), .inr (.inr x) => v = x.1
    | .inr (.inr x), .inr (.inl v) => v = x.1
    | _, _ => False
  symm := ⟨fun a b h ↦ by
    cases a with
    | inl _ =>
      cases b with
      | inl _ => exact h.symm
      | inr b' =>
        cases b' with
        | inl _ => exact h.symm
        | inr _ => exact h
    | inr a' =>
      cases a' with
      | inl _ =>
        cases b with
        | inl _ => exact h.symm
        | inr b' =>
          cases b' with
          | inl _ => exact h.symm
          | inr _ => exact h
      | inr _ =>
        cases b with
        | inl _ => exact h
        | inr b' =>
          cases b' with
          | inl _ => exact h
          | inr _ => exact h⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | inl u => exact gad.graph.loopless.irrefl (.inl u) h
    | inr a' =>
      cases a' with
      | inl v => exact gad.graph.loopless.irrefl (.inr v) h
      | inr _ => exact h⟩

/-- Target vertex subset `(U_α ∪ V ∪ X₁)` in `Fin n ⊕ V ⊕ gad.OptionalVert`. -/
@[expose]
def targetVerts (gad : MatchingGadget V n) (α : Fin n → Bool) (X₁ : Set gad.OptionalVert) :
    Set (Fin n ⊕ V ⊕ gad.OptionalVert) :=
  {z | match z with
    | .inl u => α u = true
    | .inr (.inl _) => True
    | .inr (.inr x) => x ∈ X₁}

/-- Every dangling vertex and pendant leaf in `gad.augmentedGraph` has degree `1`, and no edge of
`gad.augmentedGraph` joins two vertices in `Fin n ⊕ gad.OptionalVert`. -/
theorem augmentedGraph_leaf_properties (gad : MatchingGadget V n) :
    (∀ u : Fin n, (open scoped Classical in gad.augmentedGraph.degree (.inl u)) = 1) ∧
    (∀ x : gad.OptionalVert,
      (open scoped Classical in gad.augmentedGraph.degree (.inr (.inr x))) = 1) ∧
    (∀ u₁ u₂ : Fin n, ¬ gad.augmentedGraph.Adj (.inl u₁) (.inl u₂)) ∧
    (∀ x₁ x₂ : gad.OptionalVert, ¬ gad.augmentedGraph.Adj (.inr (.inr x₁)) (.inr (.inr x₂))) ∧
    (∀ (u : Fin n) (x : gad.OptionalVert),
      ¬ gad.augmentedGraph.Adj (.inl u) (.inr (.inr x))) := by
  refine ⟨?_, ?_, gad.no_dangling_adj, fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  · intro u
    have hdeg := gad.deg_dangling_eq_one u
    classical
    have hdeg' : gad.graph.degree (.inl u) = 1 := (degree_congr_inst _).trans hdeg
    have hbij : (gad.augmentedGraph.neighborFinset (.inl u)).card =
        (gad.graph.neighborFinset (.inl u)).card := by
      refine Finset.card_bij
        (fun z _ ↦ match z with
          | .inl u' => .inl u'
          | .inr (.inl v) => .inr v
          | .inr (.inr _) => .inl u)
        ?_ ?_ ?_
      · intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz ⊢
        cases z with
        | inl u' => exact hz
        | inr z' =>
          cases z' with
          | inl v => exact hz
          | inr x => exact False.elim hz
      · intro z₁ hz₁ z₂ hz₂ heq
        rw [SimpleGraph.mem_neighborFinset] at hz₁ hz₂
        cases z₁ with
        | inl u₁ =>
          cases z₂ with
          | inl u₂ => simpa using heq
          | inr z₂' =>
            cases z₂' with
            | inl _ => simp at heq
            | inr _ => exact False.elim hz₂
        | inr z₁' =>
          cases z₁' with
          | inl v₁ =>
            cases z₂ with
            | inl _ => simp at heq
            | inr z₂' =>
              cases z₂' with
              | inl v₂ => simpa using heq
              | inr _ => exact False.elim hz₂
          | inr _ => exact False.elim hz₁
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        cases y with
        | inl u' =>
          exact ⟨.inl u', (gad.augmentedGraph.mem_neighborFinset _ _).mpr hy, rfl⟩
        | inr v =>
          exact ⟨.inr (.inl v), (gad.augmentedGraph.mem_neighborFinset _ _).mpr hy, rfl⟩
    have hd_aug : gad.augmentedGraph.degree (.inl u) = 1 := by
      rw [← gad.augmentedGraph.card_neighborFinset_eq_degree (.inl u), hbij,
        gad.graph.card_neighborFinset_eq_degree (.inl u), hdeg']
    exact (degree_congr_inst _).trans hd_aug
  · intro x
    classical
    have hsing : gad.augmentedGraph.neighborFinset (.inr (.inr x)) = {.inr (.inl x.1)} := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      cases z with
      | inl _ => simp [augmentedGraph]
      | inr z' =>
        cases z' with
        | inl v => simp [augmentedGraph]
        | inr _ => simp [augmentedGraph]
    have hd_x : gad.augmentedGraph.degree (.inr (.inr x)) = 1 := by
      rw [← gad.augmentedGraph.card_neighborFinset_eq_degree (.inr (.inr x)),
        hsing, Finset.card_singleton]
    exact (degree_congr_inst _).trans hd_x

/-- Equivalence between `gad.Realizes α` and existence of `X₁ ⊆ OptionalVert` such that the induced
subgraph of `gad.augmentedGraph` on `targetVerts α X₁` admits a perfect matching. -/
theorem realizes_iff_exists_induced_perfectMatching (gad : MatchingGadget V n)
    (α : Fin n → Bool) :
    gad.Realizes α ↔
      ∃ X₁ : Set gad.OptionalVert,
        ∃ M : (gad.augmentedGraph.induce (gad.targetVerts α X₁)).Subgraph,
          M.IsPerfectMatching := by
  constructor
  · rintro ⟨F, hFmatch, hF_u, hF_v⟩
    let X₁ : Set gad.OptionalVert := {x | Sum.inr x.1 ∉ F.verts}
    let S := gad.targetVerts α X₁
    let M : (gad.augmentedGraph.induce S).Subgraph := {
      verts := Set.univ
      Adj := fun a b ↦
        match a.1, b.1 with
        | .inl u₁, .inl u₂ => F.Adj (.inl u₁) (.inl u₂)
        | .inl u, .inr (.inl v) => F.Adj (.inl u) (.inr v)
        | .inr (.inl v), .inl u => F.Adj (.inr v) (.inl u)
        | .inr (.inl v₁), .inr (.inl v₂) => F.Adj (.inr v₁) (.inr v₂)
        | .inr (.inl v), .inr (.inr x) => v = x.1 ∧ Sum.inr v ∉ F.verts
        | .inr (.inr x), .inr (.inl v) => v = x.1 ∧ Sum.inr v ∉ F.verts
        | _, _ => False
      adj_sub := by
        rintro ⟨a, _⟩ ⟨b, _⟩ hab
        cases a with
        | inl _ =>
          cases b with
          | inl _ => exact F.adj_sub hab
          | inr b' =>
            cases b' with
            | inl _ => exact F.adj_sub hab
            | inr _ => exact False.elim hab
        | inr a' =>
          cases a' with
          | inl _ =>
            cases b with
            | inl _ => exact F.adj_sub hab
            | inr b' =>
              cases b' with
              | inl _ => exact F.adj_sub hab
              | inr _ => exact hab.1
          | inr _ =>
            cases b with
            | inl _ => exact False.elim hab
            | inr b' =>
              cases b' with
              | inl _ => exact hab.1
              | inr _ => exact False.elim hab
      edge_vert := fun _ ↦ trivial
      symm := ⟨fun ⟨a, _⟩ ⟨b, _⟩ hab ↦ by
        cases a with
        | inl _ =>
          cases b with
          | inl _ => exact hab.symm
          | inr b' =>
            cases b' with
            | inl _ => exact hab.symm
            | inr _ => exact False.elim hab
        | inr a' =>
          cases a' with
          | inl _ =>
            cases b with
            | inl _ => exact hab.symm
            | inr b' =>
              cases b' with
              | inl _ => exact hab.symm
              | inr _ => exact hab
          | inr _ =>
            cases b with
            | inl _ => exact False.elim hab
            | inr b' =>
              cases b' with
              | inl _ => exact hab
              | inr _ => exact False.elim hab⟩
    }
    refine ⟨X₁, M, ⟨?_, fun _ ↦ trivial⟩⟩
    rintro ⟨z, hz⟩ _
    have memS_of_F : ∀ y ∈ F.verts, gad.liftVert y ∈ S := by
      rintro (u | v) hy
      · exact (hF_u u).mp hy
      · trivial
    cases z with
    | inl u =>
      have huF : Sum.inl u ∈ F.verts := (hF_u u).mpr hz
      obtain ⟨w, hw_adj, hw_uniq⟩ := hFmatch huF
      have hwS : gad.liftVert w ∈ S := memS_of_F w (F.edge_vert hw_adj.symm)
      refine ⟨⟨gad.liftVert w, hwS⟩, ?_, ?_⟩
      · cases w <;> exact hw_adj
      · rintro ⟨q, _⟩ hq
        ext1
        cases q with
        | inl u' =>
          have hwu := hw_uniq (.inl u') hq
          exact congrArg gad.liftVert hwu
        | inr q' =>
          cases q' with
          | inl v' =>
            have hwu := hw_uniq (.inr v') hq
            exact congrArg gad.liftVert hwu
          | inr _ => exact False.elim hq
    | inr z' =>
      cases z' with
      | inl v =>
        by_cases hvF : Sum.inr v ∈ F.verts
        · obtain ⟨w, hw_adj, hw_uniq⟩ := hFmatch hvF
          have hwS : gad.liftVert w ∈ S := memS_of_F w (F.edge_vert hw_adj.symm)
          refine ⟨⟨gad.liftVert w, hwS⟩, ?_, ?_⟩
          · cases w <;> exact hw_adj
          · rintro ⟨q, _⟩ hq
            ext1
            cases q with
            | inl u' =>
              have hwu := hw_uniq (.inl u') hq
              exact congrArg gad.liftVert hwu
            | inr q' =>
              cases q' with
              | inl v' =>
                have hwu := hw_uniq (.inr v') hq
                exact congrArg gad.liftVert hwu
              | inr _ => exact False.elim (hq.2 hvF)
        · have hv_opt : gad.mustCover v = false := by
            cases hmc : gad.mustCover v
            · rfl
            · exact False.elim (hvF (hF_v v hmc))
          let x : gad.OptionalVert := ⟨v, hv_opt⟩
          have hxS : Sum.inr (Sum.inr x) ∈ S := hvF
          refine ⟨⟨.inr (.inr x), hxS⟩, ⟨rfl, hvF⟩, ?_⟩
          rintro ⟨q, _⟩ hq
          ext1
          cases q with
          | inl _ => exact False.elim (hvF (F.edge_vert hq))
          | inr q' =>
            cases q' with
            | inl _ => exact False.elim (hvF (F.edge_vert hq))
            | inr x' =>
              have hvx : x' = x := Subtype.ext hq.1.symm
              simp [hvx]
      | inr x =>
        have hx_not : Sum.inr x.1 ∉ F.verts := hz
        refine ⟨⟨.inr (.inl x.1), trivial⟩, ⟨rfl, hx_not⟩, ?_⟩
        rintro ⟨q, _⟩ hq
        ext1
        cases q with
        | inl _ => exact False.elim hq
        | inr q' =>
          cases q' with
          | inl _ => simp [hq.1]
          | inr _ => exact False.elim hq
  · rintro ⟨X₁, M, hMmatch, hMspan⟩
    let S := gad.targetVerts α X₁
    let MAdj : (Fin n ⊕ V) → (Fin n ⊕ V) → Prop := fun y₁ y₂ ↦
      ∃ (h₁ : gad.liftVert y₁ ∈ S) (h₂ : gad.liftVert y₂ ∈ S),
        M.Adj ⟨gad.liftVert y₁, h₁⟩ ⟨gad.liftVert y₂, h₂⟩
    let F : gad.graph.Subgraph := {
      verts := {y | ∃ y', MAdj y y'}
      Adj := MAdj
      adj_sub := by
        rintro (u₁ | v₁) (u₂ | v₂) ⟨h₁, h₂, hadj⟩ <;> exact M.adj_sub hadj
      edge_vert := fun ⟨h₁, h₂, hadj⟩ ↦ ⟨_, h₁, h₂, hadj⟩
      symm := ⟨fun _ _ ⟨h₁, h₂, hadj⟩ ↦ ⟨h₂, h₁, hadj.symm⟩⟩
    }
    refine ⟨F, ?_, ?_, ?_⟩
    · rintro y ⟨y', h₁, h₂, hadj⟩
      refine ⟨y', ⟨h₁, h₂, hadj⟩, ?_⟩
      rintro y'' ⟨_, h₂', hadj'⟩
      obtain ⟨_, _, huniq⟩ := hMmatch (hMspan ⟨gad.liftVert y, h₁⟩)
      have heq1 := huniq ⟨gad.liftVert y', h₂⟩ hadj
      have heq2 := huniq ⟨gad.liftVert y'', h₂'⟩ hadj'
      have hval : gad.liftVert y'' = gad.liftVert y' :=
        congrArg Subtype.val (heq2.trans heq1.symm)
      exact gad.liftVert_injective hval
    · intro u
      constructor
      · rintro ⟨_, h₁, _, _⟩
        exact h₁
      · intro hα
        have huS : gad.liftVert (.inl u) ∈ S := hα
        obtain ⟨⟨w, hwS⟩, hadj, _⟩ := hMmatch (hMspan ⟨gad.liftVert (.inl u), huS⟩)
        cases w with
        | inl u' => exact ⟨.inl u', huS, hwS, hadj⟩
        | inr w' =>
          cases w' with
          | inl v' => exact ⟨.inr v', huS, hwS, hadj⟩
          | inr _ => exact False.elim (M.adj_sub hadj)
    · intro v hmc
      obtain ⟨⟨w, hwS⟩, hadj, _⟩ := hMmatch (hMspan ⟨.inr (.inl v), trivial⟩)
      cases w with
      | inl u' => exact ⟨.inl u', trivial, hwS, hadj⟩
      | inr w' =>
        cases w' with
        | inl v' => exact ⟨.inr v', trivial, hwS, hadj⟩
        | inr x =>
          have hvx : v = x.1 := M.adj_sub hadj
          have hfalse : gad.mustCover v = false := hvx ▸ x.2
          simp [hmc] at hfalse

end Core

end MatchingGadget

/-- An `n`-ary Boolean relation `R : Set (Fin n → Bool)` is matching realizable if there exists a
finite matching gadget realizing `R`. -/
@[expose]
def IsMatchingRealizableRel {n : ℕ} (R : Set (Fin n → Bool)) : Prop :=
  ∃ (m : ℕ) (gad : MatchingGadget (Fin m) n), gad.RealizesRel R

/-- Any matching gadget over an arbitrary `[Fintype V]` transfers along `Fintype.equivFin V` to a
matching gadget over `Fin (Fintype.card V)` realizing the same relation. -/
theorem IsMatchingRealizableRel.of_fintype {V : Type*} [Fintype V] {n : ℕ}
    {R : Set (Fin n → Bool)} (gad : MatchingGadget V n) (hR : gad.RealizesRel R) :
    IsMatchingRealizableRel R := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eSum : (Fin n ⊕ V) ≃ (Fin n ⊕ Fin (Fintype.card V)) := Equiv.sumCongr (Equiv.refl _) e
  let gad' : MatchingGadget (Fin (Fintype.card V)) n := {
    graph := gad.graph.map eSum.toEmbedding
    deg_dangling_eq_one := fun u ↦ by
      have hdeg := gad.deg_dangling_eq_one u
      classical
      have hdeg' : gad.graph.degree (.inl u) = 1 := (degree_congr_inst _).trans hdeg
      have hcard : ((gad.graph.map eSum.toEmbedding).neighborFinset (.inl u)).card =
          (gad.graph.neighborFinset (.inl u)).card := by
        refine Finset.card_bij (fun z _ ↦ eSum.symm z) ?_ ?_ ?_
        · intro z hz
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj] at hz
          obtain ⟨a, b, hab, ha, hb⟩ := hz
          rw [SimpleGraph.mem_neighborFinset]
          have ha' : a = .inl u := eSum.injective (by simpa [eSum] using ha)
          have hb' : b = eSum.symm z := by
            have := congrArg eSum.symm hb
            simpa only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] using this
          exact ha' ▸ hb' ▸ hab
        · intro z₁ _ z₂ _ h
          exact eSum.symm.injective h
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          refine ⟨eSum y, ?_, Equiv.symm_apply_apply eSum y⟩
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj]
          exact ⟨.inl u, y, hy, rfl, rfl⟩
      have hd_map : (gad.graph.map eSum.toEmbedding).degree (.inl u) = 1 := by
        rw [← (gad.graph.map eSum.toEmbedding).card_neighborFinset_eq_degree (.inl u),
          hcard, gad.graph.card_neighborFinset_eq_degree (.inl u), hdeg']
      exact (degree_congr_inst _).trans hd_map
    no_dangling_adj := fun u₁ u₂ hadj ↦ by
      rw [SimpleGraph.map_adj] at hadj
      obtain ⟨a, b, hab, ha, hb⟩ := hadj
      have ha' : a = .inl u₁ := eSum.injective (by simpa [eSum] using ha)
      have hb' : b = .inl u₂ := eSum.injective (by simpa [eSum] using hb)
      exact gad.no_dangling_adj u₁ u₂ (ha' ▸ hb' ▸ hab)
    mustCover := fun i ↦ gad.mustCover (e.symm i)
  }
  refine ⟨Fintype.card V, gad', fun α ↦ ?_⟩
  rw [hR α]
  constructor
  · rintro ⟨M, hM, hu, hv⟩
    let M' : gad'.graph.Subgraph := {
      verts := eSum '' M.verts
      Adj := fun a b ↦ M.Adj (eSum.symm a) (eSum.symm b)
      adj_sub := fun hadj ↦ by
        rw [SimpleGraph.map_adj]
        exact ⟨_, _, M.adj_sub hadj, Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply _ _⟩
      edge_vert := fun hadj ↦ ⟨_, M.edge_vert hadj, Equiv.apply_symm_apply _ _⟩
      symm := ⟨fun _ _ hadj ↦ hadj.symm⟩
    }
    refine ⟨M', ?_, ?_, ?_⟩
    · rintro z ⟨y, hy, rfl⟩
      obtain ⟨w, hw, huniq⟩ := hM hy
      have hw' : M'.Adj (eSum y) (eSum w) := by
        change M.Adj (eSum.symm (eSum y)) (eSum.symm (eSum w))
        simpa only [Equiv.symm_apply_apply] using hw
      refine ⟨eSum w, hw', fun q hq ↦ ?_⟩
      have hq' : M.Adj y (eSum.symm q) := by
        change M.Adj (eSum.symm (eSum y)) (eSum.symm q) at hq
        simpa only [Equiv.symm_apply_apply] using hq
      have hqw := huniq (eSum.symm q) hq'
      exact (Equiv.apply_symm_apply eSum q).symm.trans (congrArg eSum hqw)
    · intro u
      constructor
      · rintro ⟨y, hy, heq⟩
        have hyu : y = .inl u := eSum.injective (by simpa [eSum] using heq)
        exact (hu u).mp (hyu ▸ hy)
      · intro hα
        exact ⟨.inl u, (hu u).mpr hα, rfl⟩
    · intro i hi
      exact ⟨.inr (e.symm i), hv (e.symm i) hi, by simp [eSum]⟩
  · rintro ⟨M', hM', hu', hv'⟩
    let M : gad.graph.Subgraph := {
      verts := eSum.symm '' M'.verts
      Adj := fun a b ↦ M'.Adj (eSum a) (eSum b)
      adj_sub := fun hadj ↦ by
        have hmap := M'.adj_sub hadj
        rw [SimpleGraph.map_adj] at hmap
        obtain ⟨a', b', hab, ha, hb⟩ := hmap
        exact (eSum.injective ha) ▸ (eSum.injective hb) ▸ hab
      edge_vert := fun hadj ↦ ⟨_, M'.edge_vert hadj, Equiv.symm_apply_apply _ _⟩
      symm := ⟨fun _ _ hadj ↦ hadj.symm⟩
    }
    refine ⟨M, ?_, ?_, ?_⟩
    · rintro z ⟨y, hy, rfl⟩
      obtain ⟨w, hw, huniq⟩ := hM' hy
      have hw' : M.Adj (eSum.symm y) (eSum.symm w) := by
        change M'.Adj (eSum (eSum.symm y)) (eSum (eSum.symm w))
        simpa only [Equiv.apply_symm_apply] using hw
      refine ⟨eSum.symm w, hw', fun q hq ↦ ?_⟩
      have hq' : M'.Adj y (eSum q) := by
        change M'.Adj (eSum (eSum.symm y)) (eSum q) at hq
        simpa only [Equiv.apply_symm_apply] using hq
      have hqw := huniq (eSum q) hq'
      exact (Equiv.symm_apply_apply eSum q).symm.trans (congrArg eSum.symm hqw)
    · intro u
      constructor
      · rintro ⟨y, hy, heq⟩
        have hyu : y = .inl u := eSum.symm.injective (by simpa [eSum] using heq)
        exact (hu' u).mp (hyu ▸ hy)
      · intro hα
        exact ⟨.inl u, (hu' u).mpr hα, rfl⟩
    · intro v hv_mc
      have hv_mc' : gad'.mustCover (e v) = true := by
        dsimp only [gad']
        simpa only [Equiv.symm_apply_apply] using hv_mc
      exact ⟨.inr (e v), hv' (e v) hv_mc', by simp [eSum]⟩

/-! ### Bounded-Degree Connected Components and Alternating-Component Partition -/

private theorem walk_internal_two_neighbors {Z : Type*} (K : SimpleGraph Z)
    {x y v : Z} (r : K.Walk x y) (hr : r.IsPath) (hvr : v ∈ r.support) :
    (v ≠ x → v ≠ y → ∃ u₁ u₂, u₁ ≠ u₂ ∧ u₁ ∈ r.support ∧ u₂ ∈ r.support ∧
      K.Adj v u₁ ∧ K.Adj v u₂) ∧
    (v = y → x ≠ y → ∃ u₁, u₁ ∈ r.support ∧ K.Adj v u₁) := by
  induction r with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hvr
    exact ⟨fun h ↦ False.elim (h hvr), fun _ hxy ↦ False.elim (hxy rfl)⟩
  | @cons x m y hxm rest ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hr
    rcases hr with ⟨hrest_path, hx_not_mem⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hvr
    rcases hvr with rfl | hv_rest
    · refine ⟨fun h ↦ False.elim (h rfl), fun hxy _ ↦ False.elim (hx_not_mem ?_)⟩
      simp [hxy]
    · obtain ⟨ih_int, ih_end⟩ := ih hrest_path hv_rest
      refine ⟨fun _ hvy ↦ ?_, fun hvy _ ↦ ?_⟩
      · by_cases hvm : v = m
        · subst hvm
          cases rest with
          | nil => exact False.elim (hvy rfl)
          | @cons _ m₂ _ hmm₂ rest₂ =>
            have hxm₂ : x ≠ m₂ := fun h ↦ hx_not_mem (by
              simp [h, SimpleGraph.Walk.start_mem_support])
            exact ⟨x, m₂, hxm₂, List.mem_cons_self,
              List.mem_cons_of_mem x (List.mem_cons_of_mem v rest₂.start_mem_support),
              hxm.symm, hmm₂⟩
        · obtain ⟨u₁, u₂, hne_u, hu₁, hu₂, ha₁, ha₂⟩ := ih_int hvm hvy
          exact ⟨u₁, u₂, hne_u, List.mem_cons_of_mem x hu₁,
            List.mem_cons_of_mem x hu₂, ha₁, ha₂⟩
      · by_cases hmy : m = y
        · subst hmy
          subst hvy
          exact ⟨x, List.mem_cons_self, hxm.symm⟩
        · obtain ⟨u₁, hu₁, ha₁⟩ := ih_end hvy hmy
          exact ⟨u₁, List.mem_cons_of_mem x hu₁, ha₁⟩

/-- In a simple graph `K` where every vertex has degree at most `2`, no connected component of `K`
can contain `3` distinct vertices of degree `1`. -/
private theorem connectedComponent_le_two_deg_one {Z : Type*} [Fintype Z] (K : SimpleGraph Z)
    [DecidableRel K.Adj]
    (hmax2 : ∀ z : Z, K.degree z ≤ 2)
    (c : K.ConnectedComponent)
    {z₁ z₂ z₃ : Z}
    (hc₁ : K.connectedComponentMk z₁ = c)
    (hc₂ : K.connectedComponentMk z₂ = c)
    (hc₃ : K.connectedComponentMk z₃ = c)
    (hd₁ : K.degree z₁ = 1)
    (hd₂ : K.degree z₂ = 1)
    (hd₃ : K.degree z₃ = 1) :
    z₁ = z₂ ∨ z₁ = z₃ ∨ z₂ = z₃ := by
  classical
  by_contra hdist
  push Not at hdist
  rcases hdist with ⟨hne12, hne13, hne23⟩
  have hreach12 : K.Reachable z₁ z₂ := SimpleGraph.ConnectedComponent.exact (hc₁.trans hc₂.symm)
  obtain ⟨p, hp⟩ := hreach12.exists_isPath
  have hclosed : ∀ v ∈ p.support, ∀ w, K.Adj v w → w ∈ p.support := by
    intro v hv w hvw
    obtain ⟨b, hadj_first, q, hp_eq⟩ :
        ∃ (b : Z) (hadj : K.Adj z₁ b) (q : K.Walk b z₂), p = .cons hadj q := by
      cases p with
      | nil => exact False.elim (hne12 rfl)
      | cons hadj q => exact ⟨_, hadj, q, rfl⟩
    rw [hp_eq] at hv hp ⊢
    by_cases hv1 : v = z₁
    · subst v
      have hb_mem : b ∈ K.neighborFinset z₁ := (K.mem_neighborFinset z₁ b).mpr hadj_first
      have hw_mem : w ∈ K.neighborFinset z₁ := (K.mem_neighborFinset z₁ w).mpr hvw
      have hcard1 : (K.neighborFinset z₁).card = 1 :=
        (K.card_neighborFinset_eq_degree z₁).trans hd₁
      obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hcard1
      have hbu : b = u₀ := Finset.mem_singleton.mp (hu₀ ▸ hb_mem)
      have hwu : w = u₀ := Finset.mem_singleton.mp (hu₀ ▸ hw_mem)
      rw [hwu, ← hbu]
      exact List.mem_cons_of_mem z₁ q.start_mem_support
    · obtain ⟨hint, hend⟩ := walk_internal_two_neighbors K (.cons hadj_first q) hp hv
      by_cases hv2 : v = z₂
      · subst v
        obtain ⟨u₁, _, ha₁⟩ := hend rfl hne12
        have hu_mem : u₁ ∈ K.neighborFinset z₂ := (K.mem_neighborFinset z₂ u₁).mpr ha₁
        have hw_mem : w ∈ K.neighborFinset z₂ := (K.mem_neighborFinset z₂ w).mpr hvw
        have hcard1 : (K.neighborFinset z₂).card = 1 :=
          (K.card_neighborFinset_eq_degree z₂).trans hd₂
        obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hcard1
        have h1 : u₁ = u₀ := Finset.mem_singleton.mp (hu₀ ▸ hu_mem)
        have h2 : w = u₀ := Finset.mem_singleton.mp (hu₀ ▸ hw_mem)
        rwa [h2, ← h1]
      · obtain ⟨u₁, u₂, hne_u, _, _, ha₁, ha₂⟩ := hint hv1 hv2
        have hsub : ({u₁, u₂} : Finset Z) ⊆ K.neighborFinset v := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rw [SimpleGraph.mem_neighborFinset]
          rcases ht with rfl | rfl <;> assumption
        have hcard2 : ({u₁, u₂} : Finset Z).card = 2 := Finset.card_pair hne_u
        have hdeg_le : (K.neighborFinset v).card ≤ 2 :=
          (K.card_neighborFinset_eq_degree v).trans_le (hmax2 v)
        have heq_set : ({u₁, u₂} : Finset Z) = K.neighborFinset v :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hw_pair : w ∈ ({u₁, u₂} : Finset Z) := by
          rw [heq_set, SimpleGraph.mem_neighborFinset]
          exact hvw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_pair
        rcases hw_pair with rfl | rfl <;> assumption
  have hreach13 : K.Reachable z₁ z₃ := SimpleGraph.ConnectedComponent.exact (hc₁.trans hc₃.symm)
  obtain ⟨w13⟩ := hreach13
  have hz₃_mem : z₃ ∈ p.support := by
    have hwalk : ∀ {a b : Z} (r : K.Walk a b), a ∈ p.support → b ∈ p.support := by
      intro a b r ha
      induction r with
      | nil => exact ha
      | cons hadj rest ih => exact ih (hclosed _ ha _ hadj)
    exact hwalk w13 p.start_mem_support
  obtain ⟨hint, _⟩ := walk_internal_two_neighbors K p hp hz₃_mem
  obtain ⟨u₁, u₂, hne_u, _, _, ha₁, ha₂⟩ := hint hne13.symm hne23.symm
  have hcard_ge2 : 2 ≤ (K.neighborFinset z₃).card :=
    Finset.one_lt_card.mpr ⟨u₁, (K.mem_neighborFinset z₃ u₁).mpr ha₁,
      u₂, (K.mem_neighborFinset z₃ u₂).mpr ha₂, hne_u⟩
  rw [K.card_neighborFinset_eq_degree z₃] at hcard_ge2
  omega

/-- **Alternating-Component Singleton-and-Pair Partition Theorem**: for any matching-realizable
`n`-ary Boolean relation `R` and any `α₁, α₂ ∈ R`, there exists a family
`parts : Finset (Finset (Fin n))` of pairwise-disjoint nonempty subsets of `{u | α₁ u ≠ α₂ u}`,
each of cardinality `1` or `2`, whose disjoint union is `{u | α₁ u ≠ α₂ u}` and such that for every
subfamily `sub ⊆ parts`, flipping `sub.biUnion id` sends `α₁` into `R` and sends `α₂` into `R`. -/
theorem IsMatchingRealizableRel.exists_singleton_pair_partition {n : ℕ}
    {R : Set (Fin n → Bool)} (hR : IsMatchingRealizableRel R)
    {α₁ α₂ : Fin n → Bool} (hα₁ : α₁ ∈ R) (hα₂ : α₂ ∈ R) :
    ∃ parts : Finset (Finset (Fin n)),
      (∀ B ∈ parts, B.card = 1 ∨ B.card = 2) ∧
      (parts : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      parts.biUnion id = Finset.univ.filter (fun u : Fin n ↦ α₁ u ≠ α₂ u) ∧
      ∀ sub ⊆ parts,
        Cslib.BitString.flipOn (sub.biUnion id) α₁ ∈ R ∧
        Cslib.BitString.flipOn (sub.biUnion id) α₂ ∈ R := by
  classical
  obtain ⟨m, gad, hgad⟩ := hR
  obtain ⟨X₁, M₁_ind, hM₁_pm⟩ :=
    (gad.realizes_iff_exists_induced_perfectMatching α₁).mp ((hgad α₁).mp hα₁)
  obtain ⟨X₂, M₂_ind, hM₂_pm⟩ :=
    (gad.realizes_iff_exists_induced_perfectMatching α₂).mp ((hgad α₂).mp hα₂)
  let Z := Fin n ⊕ Fin m ⊕ gad.OptionalVert
  let G₀ := gad.augmentedGraph
  let S₁ := gad.targetVerts α₁ X₁
  let S₂ := gad.targetVerts α₂ X₂
  let H₁ : SimpleGraph Z := {
    Adj := fun a b ↦ ∃ (ha : a ∈ S₁) (hb : b ∈ S₁), M₁_ind.Adj ⟨a, ha⟩ ⟨b, hb⟩
    symm := ⟨fun _ _ ⟨ha, hb, h⟩ ↦ ⟨hb, ha, h.symm⟩⟩
    loopless := ⟨fun a ⟨ha, _, h⟩ ↦ M₁_ind.loopless.irrefl ⟨a, ha⟩ h⟩
  }
  let H₂ : SimpleGraph Z := {
    Adj := fun a b ↦ ∃ (ha : a ∈ S₂) (hb : b ∈ S₂), M₂_ind.Adj ⟨a, ha⟩ ⟨b, hb⟩
    symm := ⟨fun _ _ ⟨ha, hb, h⟩ ↦ ⟨hb, ha, h.symm⟩⟩
    loopless := ⟨fun a ⟨ha, _, h⟩ ↦ M₂_ind.loopless.irrefl ⟨a, ha⟩ h⟩
  }
  have hH₁_sub : H₁ ≤ G₀ := fun _ _ ⟨_, _, h⟩ ↦ M₁_ind.adj_sub h
  have hH₂_sub : H₂ ≤ G₀ := fun _ _ ⟨_, _, h⟩ ↦ M₂_ind.adj_sub h
  have hH₁_uniq : ∀ z : Z, (z ∈ S₁ → ∃! w, H₁.Adj z w) ∧ (z ∉ S₁ → ∀ w, ¬ H₁.Adj z w) := by
    intro z
    refine ⟨fun hz ↦ ?_, fun hz _ ⟨ha, _, _⟩ ↦ hz ha⟩
    obtain ⟨⟨w, hw⟩, hadj, huniq⟩ := hM₁_pm.1 (hM₁_pm.2 ⟨z, hz⟩)
    refine ⟨w, ⟨hz, hw, hadj⟩, fun w' ⟨_, hw', hadj'⟩ ↦ ?_⟩
    exact congrArg Subtype.val (huniq ⟨w', hw'⟩ hadj')
  have hH₂_uniq : ∀ z : Z, (z ∈ S₂ → ∃! w, H₂.Adj z w) ∧ (z ∉ S₂ → ∀ w, ¬ H₂.Adj z w) := by
    intro z
    refine ⟨fun hz ↦ ?_, fun hz _ ⟨ha, _, _⟩ ↦ hz ha⟩
    obtain ⟨⟨w, hw⟩, hadj, huniq⟩ := hM₂_pm.1 (hM₂_pm.2 ⟨z, hz⟩)
    refine ⟨w, ⟨hz, hw, hadj⟩, fun w' ⟨_, hw', hadj'⟩ ↦ ?_⟩
    exact congrArg Subtype.val (huniq ⟨w', hw'⟩ hadj')
  have hH₁_deg : ∀ z : Z, H₁.degree z = if z ∈ S₁ then 1 else 0 := by
    intro z
    by_cases hz : z ∈ S₁
    · obtain ⟨w, hw, huniq⟩ := (hH₁_uniq z).1 hz
      have hset : H₁.neighborFinset z = {w} := by
        ext q
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨fun hq ↦ huniq q hq, fun hq ↦ hq ▸ hw⟩
      rw [← H₁.card_neighborFinset_eq_degree z, hset, Finset.card_singleton]
      simp [hz]
    · have hset : H₁.neighborFinset z = ∅ := by
        ext q
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        exact (hH₁_uniq z).2 hz q
      rw [← H₁.card_neighborFinset_eq_degree z, hset, Finset.card_empty]
      simp [hz]
  have hH₂_deg : ∀ z : Z, H₂.degree z = if z ∈ S₂ then 1 else 0 := by
    intro z
    by_cases hz : z ∈ S₂
    · obtain ⟨w, hw, huniq⟩ := (hH₂_uniq z).1 hz
      have hset : H₂.neighborFinset z = {w} := by
        ext q
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨fun hq ↦ huniq q hq, fun hq ↦ hq ▸ hw⟩
      rw [← H₂.card_neighborFinset_eq_degree z, hset, Finset.card_singleton]
      simp [hz]
    · have hset : H₂.neighborFinset z = ∅ := by
        ext q
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        exact (hH₂_uniq z).2 hz q
      rw [← H₂.card_neighborFinset_eq_degree z, hset, Finset.card_empty]
      simp [hz]
  let K : SimpleGraph Z := H₁ ∆ H₂
  have hK_max2 : ∀ z : Z, K.degree z ≤ 2 := by
    intro z
    have hsub : K.neighborFinset z ⊆ H₁.neighborFinset z ∪ H₂.neighborFinset z := by
      intro w hw
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, K] at hw ⊢
      rw [symmDiff_def] at hw
      rcases hw with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
    calc K.degree z = (K.neighborFinset z).card := (K.card_neighborFinset_eq_degree z).symm
      _ ≤ (H₁.neighborFinset z ∪ H₂.neighborFinset z).card := Finset.card_le_card hsub
      _ ≤ (H₁.neighborFinset z).card + (H₂.neighborFinset z).card := Finset.card_union_le _ _
      _ = H₁.degree z + H₂.degree z := by simp [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ 1 + 1 := by rw [hH₁_deg, hH₂_deg]; split_ifs <;> omega
      _ = 2 := rfl
  have hK_deg1_dangling : ∀ u : Fin n, α₁ u ≠ α₂ u → K.degree (.inl u) = 1 := by
    intro u hdiff
    have hpar := degree_symmDiff_mod_two H₁ H₂ (.inl u)
    have hm1 : (Sum.inl u ∈ S₁) ↔ (α₁ u = true) := Iff.rfl
    have hm2 : (Sum.inl u ∈ S₂) ↔ (α₂ u = true) := Iff.rfl
    have hsum : H₁.degree (.inl u) + H₂.degree (.inl u) = 1 := by
      rw [hH₁_deg, hH₂_deg]
      simp only [hm1, hm2]
      cases h1 : α₁ u <;> cases h2 : α₂ u <;> simp_all
    have hle := hK_max2 (.inl u)
    change K.degree (.inl u) % 2 = _ at hpar
    omega
  let I : Finset (Fin n) := Finset.univ.filter (fun u : Fin n ↦ α₁ u ≠ α₂ u)
  let blockOf : K.ConnectedComponent → Finset (Fin n) :=
    fun c ↦ I.filter (fun u ↦ K.connectedComponentMk (.inl u) = c)
  let activeComps : Finset K.ConnectedComponent := I.image (fun u ↦ K.connectedComponentMk (.inl u))
  let parts : Finset (Finset (Fin n)) := activeComps.image blockOf
  have hblock_nonempty : ∀ c ∈ activeComps, (blockOf c).Nonempty := by
    intro c hc
    obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨u, Finset.mem_filter.mpr ⟨huI, rfl⟩⟩
  refine ⟨parts, ?_, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    have hpos : 1 ≤ (blockOf c).card := Finset.card_pos.mpr (hblock_nonempty c hc)
    have hle2 : (blockOf c).card ≤ 2 := by
      by_contra hgt
      have hgt1 : 1 < (blockOf c).card := by omega
      obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := Finset.one_lt_card.mp hgt1
      have hc_er1 : ((blockOf c).erase u₁).card = (blockOf c).card - 1 :=
        Finset.card_erase_of_mem hu₁
      have hu₂_er1 : u₂ ∈ (blockOf c).erase u₁ := Finset.mem_erase.mpr ⟨hne12.symm, hu₂⟩
      have hc_er2 : (((blockOf c).erase u₁).erase u₂).card = ((blockOf c).erase u₁).card - 1 :=
        Finset.card_erase_of_mem hu₂_er1
      have hpos_er : 0 < (((blockOf c).erase u₁).erase u₂).card := by omega
      have hrem : (((blockOf c).erase u₁).erase u₂).Nonempty := Finset.card_pos.mp hpos_er
      obtain ⟨u₃, hu₃_er⟩ := hrem
      have hne32 : u₃ ≠ u₂ := (Finset.mem_erase.mp hu₃_er).1
      have hne31 : u₃ ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃_er).2).1
      have hu₃ : u₃ ∈ blockOf c := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃_er).2).2
      obtain ⟨hu₁I, hc₁⟩ := Finset.mem_filter.mp hu₁
      obtain ⟨hu₂I, hc₂⟩ := Finset.mem_filter.mp hu₂
      obtain ⟨hu₃I, hc₃⟩ := Finset.mem_filter.mp hu₃
      have heq := connectedComponent_le_two_deg_one K hK_max2 c hc₁ hc₂ hc₃
        (hK_deg1_dangling u₁ (Finset.mem_filter.mp hu₁I).2)
        (hK_deg1_dangling u₂ (Finset.mem_filter.mp hu₂I).2)
        (hK_deg1_dangling u₃ (Finset.mem_filter.mp hu₃I).2)
      rcases heq with h | h | h
      · exact hne12 (Sum.inl.inj h)
      · exact hne31.symm (Sum.inl.inj h)
      · exact hne32.symm (Sum.inl.inj h)
    omega
  · intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe] at hB₁ hB₂
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hB₂
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (congrArg blockOf h)
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    exact hc_ne (((Finset.mem_filter.mp hu₁).2).symm.trans (Finset.mem_filter.mp hu₂).2)
  · ext u
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨B, hB, huB⟩
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hB
      exact (Finset.mem_filter.mp huB).1
    · intro huI
      refine ⟨blockOf (K.connectedComponentMk (.inl u)), ?_, Finset.mem_filter.mpr ⟨huI, rfl⟩⟩
      exact Finset.mem_image_of_mem blockOf (Finset.mem_image_of_mem _ huI)
  · intro sub hsub
    let P := sub.biUnion id
    let selComps : Set K.ConnectedComponent :=
      {c | c ∈ activeComps ∧ blockOf c ∈ sub}
    let U_sel : Set Z := {z | K.connectedComponentMk z ∈ selComps}
    have hu_sel_iff : ∀ u ∈ I, (Sum.inl u ∈ U_sel ↔ u ∈ P) := by
      intro u huI
      let cu := K.connectedComponentMk (.inl u)
      have hcu : cu ∈ activeComps := Finset.mem_image_of_mem _ huI
      constructor
      · intro hsel
        exact Finset.mem_biUnion.mpr ⟨blockOf cu, hsel.2, Finset.mem_filter.mpr ⟨huI, rfl⟩⟩
      · intro huP
        obtain ⟨B, hBsub, huB⟩ := Finset.mem_biUnion.mp huP
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (hsub hBsub)
        have hce : c = cu := ((Finset.mem_filter.mp huB).2).symm
        refine ⟨hcu, ?_⟩
        simpa only [cu, hce] using hBsub
    have htoggle : ∀ (α_a α_b : Fin n → Bool) (H_a H_b : SimpleGraph Z) (S_a S_b : Set Z)
        (X_a X_b : Set gad.OptionalVert),
        H_a ≤ G₀ → H_b ≤ G₀ →
        S_a = gad.targetVerts α_a X_a → S_b = gad.targetVerts α_b X_b →
        (∀ z : Z, (z ∈ S_a → ∃! w, H_a.Adj z w) ∧ (z ∉ S_a → ∀ w, ¬ H_a.Adj z w)) →
        (∀ z : Z, (z ∈ S_b → ∃! w, H_b.Adj z w) ∧ (z ∉ S_b → ∀ w, ¬ H_b.Adj z w)) →
        H_a ∆ H_b = K →
        (∀ u : Fin n, α_a u ≠ α_b u ↔ u ∈ I) →
        Cslib.BitString.flipOn P α_a ∈ R := by
      intro α_a α_b H_a H_b S_a S_b X_a X_b hHaG hHbG hSa hSb hUa hUb hKeq hI_iff
      have hno_cross : ∀ {z w : Z}, z ∈ U_sel → w ∉ U_sel → (H_a.Adj z w ↔ H_b.Adj z w) := by
        intro z w hz hw
        by_contra hiff
        have hKzw : K.Adj z w := by
          rw [← hKeq, symmDiff_def]
          by_cases ha : H_a.Adj z w
          · have hb : ¬ H_b.Adj z w := fun hb ↦ hiff ⟨fun _ ↦ hb, fun _ ↦ ha⟩
            exact Or.inl ⟨ha, hb⟩
          · have hb : H_b.Adj z w := by
              by_contra hb
              exact hiff ⟨fun h ↦ False.elim (ha h), fun h ↦ False.elim (hb h)⟩
            exact Or.inr ⟨hb, ha⟩
        have heq_c : K.connectedComponentMk w = K.connectedComponentMk z :=
          SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons hKzw.symm .nil⟩
        have hw_in : w ∈ U_sel := by
          change K.connectedComponentMk w ∈ selComps
          rw [heq_c]
          exact hz
        exact hw hw_in
      let H' : SimpleGraph Z := {
        Adj := fun z w ↦ if z ∈ U_sel ∧ w ∈ U_sel then H_b.Adj z w else H_a.Adj z w
        symm := ⟨fun z w h ↦ by
          split_ifs at h ⊢ with h1 h2 h2
          · exact h.symm
          · exact False.elim (h2 ⟨h1.2, h1.1⟩)
          · exact False.elim (h1 ⟨h2.2, h2.1⟩)
          · exact h.symm⟩
        loopless := ⟨fun z h ↦ by
          by_cases hz : z ∈ U_sel
          · simp only [hz, and_self, ↓reduceIte] at h
            exact H_b.loopless.irrefl z h
          · simp only [hz, false_and, ↓reduceIte] at h
            exact H_a.loopless.irrefl z h⟩
      }
      have hH'_in : ∀ {z : Z}, z ∈ U_sel → ∀ w, (H'.Adj z w ↔ H_b.Adj z w) := by
        intro z hz w
        by_cases hw : w ∈ U_sel
        · simp [H', hz, hw]
        · simp [H', hz, hw, hno_cross hz hw]
      have hH'_out : ∀ {z : Z}, z ∉ U_sel → ∀ w, (H'.Adj z w ↔ H_a.Adj z w) := by
        intro z hz w
        simp [H', hz]
      let X' : Set gad.OptionalVert :=
        {x | if Sum.inr (Sum.inr x) ∈ U_sel then x ∈ X_b else x ∈ X_a}
      let α' := Cslib.BitString.flipOn P α_a
      let S' := gad.targetVerts α' X'
      have hS'_mem : ∀ z : Z, z ∈ S' ↔ (if z ∈ U_sel then z ∈ S_b else z ∈ S_a) := by
        rintro (u | v | x)
        · change (α' u = true) ↔
            (if Sum.inl u ∈ U_sel then Sum.inl u ∈ S_b else Sum.inl u ∈ S_a)
          have hm_a : (Sum.inl u ∈ S_a) ↔ (α_a u = true) := by rw [hSa]; rfl
          have hm_b : (Sum.inl u ∈ S_b) ↔ (α_b u = true) := by rw [hSb]; rfl
          simp only [hm_a, hm_b, α', Cslib.BitString.flipOn]
          by_cases hdiff : α_a u ≠ α_b u
          · have huI : u ∈ I := (hI_iff u).mp hdiff
            have hsel := hu_sel_iff u huI
            by_cases huP : u ∈ P
            · have hin : Sum.inl u ∈ U_sel := hsel.mpr huP
              simp only [huP, hin, ↓reduceIte]
              cases ha : α_a u <;> cases hb : α_b u <;> simp_all
            · have hout : Sum.inl u ∉ U_sel := fun h ↦ huP (hsel.mp h)
              simp [huP, hout]
          · push Not at hdiff
            by_cases huP : u ∈ P
            · obtain ⟨B, hBsub, huB⟩ := Finset.mem_biUnion.mp huP
              obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (hsub hBsub)
              have huI := (Finset.mem_filter.mp huB).1
              exact False.elim (((hI_iff u).mpr huI) hdiff)
            · simp only [huP, ↓reduceIte, hdiff]
              split_ifs <;> rfl
        · rw [hSa, hSb]
          change True ↔ if _ then True else True
          split_ifs <;> rfl
        · rw [hSa, hSb]
          change (if Sum.inr (Sum.inr x) ∈ U_sel then x ∈ X_b else x ∈ X_a) ↔
            (if Sum.inr (Sum.inr x) ∈ U_sel then x ∈ X_b else x ∈ X_a)
          rfl
      rw [hgad α', gad.realizes_iff_exists_induced_perfectMatching α']
      refine ⟨X', {
        verts := Set.univ
        Adj := fun a b ↦ H'.Adj a.1 b.1
        adj_sub := fun {a b} h ↦ by
          dsimp only [H'] at h
          split_ifs at h
          · exact hHbG h
          · exact hHaG h
        edge_vert := fun _ ↦ trivial
        symm := ⟨fun _ _ h ↦ h.symm⟩
      }, ⟨?_, fun _ ↦ trivial⟩⟩
      rintro ⟨z, hzS'⟩ _
      by_cases hz : z ∈ U_sel
      · have hzSb : z ∈ S_b := by simpa [hz] using (hS'_mem z).mp hzS'
        obtain ⟨w, hw, huniq⟩ := (hUb z).1 hzSb
        have hwSb : w ∈ S_b := by
          by_contra hw_not
          exact (hUb w).2 hw_not z hw.symm
        have hwS' : w ∈ S' := by
          rw [hS'_mem]
          by_cases hw_sel : w ∈ U_sel
          · simp [hw_sel, hwSb]
          · have hwHa : H_a.Adj z w := (hno_cross hz hw_sel).mpr hw
            have hwSa : w ∈ S_a := by
              by_contra hnot
              exact (hUa w).2 hnot z hwHa.symm
            simp [hw_sel, hwSa]
        refine ⟨⟨w, hwS'⟩, (hH'_in hz w).mpr hw, fun q_sub hq ↦ ?_⟩
        exact Subtype.ext (huniq q_sub.1 ((hH'_in hz q_sub.1).mp hq))
      · have hzSa : z ∈ S_a := by simpa [hz] using (hS'_mem z).mp hzS'
        obtain ⟨w, hw, huniq⟩ := (hUa z).1 hzSa
        have hwSa : w ∈ S_a := by
          by_contra hw_not
          exact (hUa w).2 hw_not z hw.symm
        have hwS' : w ∈ S' := by
          rw [hS'_mem]
          by_cases hw_sel : w ∈ U_sel
          · have hwHb : H_b.Adj z w := ((hno_cross hw_sel hz).mp hw.symm).symm
            have hwSb : w ∈ S_b := by
              by_contra hnot
              exact (hUb w).2 hnot z hwHb.symm
            simp [hw_sel, hwSb]
          · simp [hw_sel, hwSa]
        refine ⟨⟨w, hwS'⟩, (hH'_out hz w).mpr hw, fun q_sub hq ↦ ?_⟩
        exact Subtype.ext (huniq q_sub.1 ((hH'_out hz q_sub.1).mp hq))
    refine ⟨htoggle α₁ α₂ H₁ H₂ S₁ S₂ X₁ X₂ hH₁_sub hH₂_sub rfl rfl hH₁_uniq hH₂_uniq rfl
      (fun u ↦ by simp [I]),
      htoggle α₂ α₁ H₂ H₁ S₂ S₁ X₂ X₁ hH₂_sub hH₁_sub rfl rfl hH₂_uniq hH₁_uniq
      (symmDiff_comm H₂ H₁) (fun u ↦ by simp [I, ne_comm])⟩

/-! ### Every Matching-Realizable Relation is a $\Delta$-Matroid -/

/-- Every nonempty matching-realizable Boolean relation is a $\Delta$-matroid. -/
theorem IsMatchingRealizableRel.isDeltaMatroid {n : ℕ} {R : Set (Fin n → Bool)}
    (hne : R.Nonempty) (hR : IsMatchingRealizableRel R) :
    Cslib.BitString.IsDeltaMatroid R := by
  classical
  refine ⟨hne, fun x y hx hy i hxyi ↦ ?_⟩
  obtain ⟨parts, hcard, _, hunion, hflip⟩ := hR.exists_singleton_pair_partition hx hy
  have hi : i ∈ parts.biUnion id := by
    rw [hunion]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxyi⟩
  obtain ⟨B, hBp, hiB⟩ := Finset.mem_biUnion.mp hi
  dsimp only [id_eq] at hiB
  have hsubB : ({B} : Finset (Finset (Fin n))) ⊆ parts := Finset.singleton_subset_iff.mpr hBp
  have hflipB := (hflip {B} hsubB).1
  simp only [Finset.singleton_biUnion, id_eq] at hflipB
  rcases hcard B hBp with hc1 | hc2
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
    rw [Finset.mem_singleton] at hiB
    subst hiB
    refine ⟨i, hxyi, ?_⟩
    have hpair : ({i, i} : Finset (Fin n)) = {i} := Finset.pair_eq_singleton i
    rwa [hpair]
  · obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp hc2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiB
    rcases hiB with rfl | rfl
    · have hv_mem : v ∈ parts.biUnion id := Finset.mem_biUnion.mpr ⟨{i, v}, hBp, by simp⟩
      rw [hunion, Finset.mem_filter] at hv_mem
      exact ⟨v, hv_mem.2, hflipB⟩
    · have hu_mem : u ∈ parts.biUnion id := Finset.mem_biUnion.mpr ⟨{u, i}, hBp, by simp⟩
      rw [hunion, Finset.mem_filter] at hu_mem
      have hcomm : ({i, u} : Finset (Fin n)) = {u, i} := Finset.pair_comm i u
      exact ⟨u, hu_mem.2, hcomm ▸ hflipB⟩

end CslibFrontier
