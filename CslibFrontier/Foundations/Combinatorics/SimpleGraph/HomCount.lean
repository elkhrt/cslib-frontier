module

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Setoid.Basic

/-!
# Homomorphism Counts and Graph Isomorphism Theorems

This module develops left and right homomorphism counts between finite simple graphs together with
the two classical homomorphism-profile characterization theorems:

- **Left homomorphism characterization (Lovász isomorphism theorem)**: two finite nonempty simple
  graphs `G` and `H` are isomorphic if and only if they have the same homomorphism count
  `homCount F G = homCount F H` from every finite graph `F` with at most `min |V(G)| |V(H)|`
  vertices.
- **Right homomorphism characterization (Chaudhuri–Vardi theorem)**: two finite nonempty simple
  graphs `G` and `H` are isomorphic if and only if they have the same homomorphism count
  `homCount G F = homCount H F` into every finite graph `F` with at most `max |V(G)| |V(H)|`
  vertices.

## Main definitions

- `CslibFrontier.SimpleGraph.tensorProd`: direct (categorical / Kronecker) product `G × H` of
  simple graphs.
- `CslibFrontier.SimpleGraph.homCount`, `CslibFrontier.SimpleGraph.embCount`,
  `CslibFrontier.SimpleGraph.sEmbCount`, `CslibFrontier.SimpleGraph.autCount`: cardinalities of
  homomorphisms, subgraph copies, induced embeddings, and automorphisms.

## Main results

- `CslibFrontier.SimpleGraph.homCount_sum_left`,
  `CslibFrontier.SimpleGraph.homCount_sum_right_of_connected`,
  `CslibFrontier.SimpleGraph.homCount_tensorProd_right`,
  `CslibFrontier.SimpleGraph.homCount_eq_prod_connectedComponent`: algebraic identities for
  homomorphism counts under disjoint unions, connected components, and tensor products.
- `CslibFrontier.SimpleGraph.lovasz_isomorphism_theorem`: left homomorphism counts determine a
  finite nonempty simple graph up to isomorphism.
- `CslibFrontier.SimpleGraph.chaudhuri_vardi_isomorphism_theorem`: right homomorphism counts
  determine a finite nonempty simple graph up to isomorphism.
-/

public section

namespace CslibFrontier.SimpleGraph

open _root_.SimpleGraph

variable {U V W : Type*}

/-- Direct (tensor / categorical) product `G × H` of two simple graphs. -/
def tensorProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∧ H.Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency characterization for `tensorProd`. -/
@[simp]
theorem tensorProd_adj {G : SimpleGraph V} {H : SimpleGraph W} {p q : V × W} :
    (tensorProd G H).Adj p q ↔ G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 := Iff.rfl

/-- Number of graph homomorphisms `F →g G`. -/
noncomputable def homCount (F : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card (F →g G)

/-- Number of injective graph homomorphisms (`SimpleGraph.Copy F G`). -/
noncomputable def embCount (F : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card (F.Copy G)

/-- Number of induced subgraph embeddings `F ↪g G`. -/
noncomputable def sEmbCount (F : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card (F ↪g G)

/-- Number of graph automorphisms `F ≃g F`. -/
noncomputable def autCount (F : SimpleGraph V) : ℕ :=
  Nat.card (F ≃g F)

private lemma finite_hom [Finite V] [Finite W] (F : SimpleGraph V) (G : SimpleGraph W) :
    Finite (F →g G) :=
  Finite.of_injective (fun f : F →g G ↦ (f : V → W)) DFunLike.coe_injective

private lemma finite_copy [Finite V] [Finite W] (F : SimpleGraph V) (G : SimpleGraph W) :
    Finite (F.Copy G) :=
  Finite.of_injective (fun f : F.Copy G ↦ (f : V → W)) DFunLike.coe_injective

/-- `homCount` is invariant under graph isomorphisms on both sides. -/
theorem homCount_congr {V₁ V₂ W₁ W₂ : Type*} {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂) (eG : G₁ ≃g G₂) :
    homCount F₁ G₁ = homCount F₂ G₂ := by
  refine Nat.card_congr
    { toFun := fun f ↦ (eG.toHom.comp f).comp eF.symm.toHom
      invFun := fun g ↦ (eG.symm.toHom.comp g).comp eF.toHom
      left_inv := fun f ↦ by ext v; simp
      right_inv := fun g ↦ by ext v; simp }

/-- `embCount` is invariant under graph isomorphisms on both sides. -/
theorem embCount_congr {V₁ V₂ W₁ W₂ : Type*} {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂) (eG : G₁ ≃g G₂) :
    embCount F₁ G₁ = embCount F₂ G₂ := by
  refine Nat.card_congr
    { toFun := fun f ↦ (eG.toCopy.comp f).comp eF.symm.toCopy
      invFun := fun g ↦ (eG.symm.toCopy.comp g).comp eF.toCopy
      left_inv := fun f ↦ by ext v; simp
      right_inv := fun g ↦ by ext v; simp }

/-- Disjoint union on the left multiplies homomorphism counts. -/
theorem homCount_sum_left {F₁ : SimpleGraph U} {F₂ : SimpleGraph V} {G : SimpleGraph W} :
    homCount (F₁ ⊕g F₂) G = homCount F₁ G * homCount F₂ G := by
  have e : ((F₁ ⊕g F₂) →g G) ≃ (F₁ →g G) × (F₂ →g G) :=
    { toFun := fun f ↦
        ({ toFun := fun u ↦ f (Sum.inl u), map_rel' := fun h ↦ f.map_rel h },
         { toFun := fun v ↦ f (Sum.inr v), map_rel' := fun h ↦ f.map_rel h })
      invFun := fun ⟨f₁, f₂⟩ ↦
        { toFun := Sum.elim f₁ f₂
          map_rel' := by
            rintro (a | a) (b | b) h
            · exact f₁.map_rel h
            · exact False.elim (by simp at h)
            · exact False.elim (by simp at h)
            · exact f₂.map_rel h }
      left_inv := fun f ↦ by ext x; cases x <;> rfl
      right_inv := fun ⟨f₁, f₂⟩ ↦ by apply Prod.ext <;> ext <;> rfl }
  rw [homCount, homCount, homCount, Nat.card_congr e, Nat.card_prod]

/-- Connected pattern graph into a disjoint union sums homomorphism counts. -/
theorem homCount_sum_right_of_connected [Finite U] [Finite V] [Finite W]
    {F : SimpleGraph U} (hF : F.Connected) (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    homCount F (G₁ ⊕g G₂) = homCount F G₁ + homCount F G₂ := by
  have := finite_hom F G₁
  have := finite_hom F G₂
  obtain ⟨u₀⟩ := hF.nonempty
  have hside : ∀ (f : F →g (G₁ ⊕g G₂)),
      (∀ u, ∃ v, f u = Sum.inl v) ∨ (∀ u, ∃ w, f u = Sum.inr w) := by
    intro f
    have hwalk : ∀ {a b : U}, F.Walk a b →
        ((∃ v, f a = Sum.inl v) → ∃ v', f b = Sum.inl v') ∧
        ((∃ w, f a = Sum.inr w) → ∃ w', f b = Sum.inr w') := by
      intro a b p
      induction p with
      | nil => exact ⟨id, id⟩
      | @cons x y z hxy _ ih =>
        have hstep := f.map_rel hxy
        refine ⟨?_, ?_⟩
        · rintro ⟨vx, hx⟩
          rw [hx] at hstep
          cases hy : f y with
          | inl vy => exact ih.1 ⟨vy, hy⟩
          | inr wy => rw [hy] at hstep; exact False.elim (by simp at hstep)
        · rintro ⟨wx, hx⟩
          rw [hx] at hstep
          cases hy : f y with
          | inl vy => rw [hy] at hstep; exact False.elim (by simp at hstep)
          | inr wy => exact ih.2 ⟨wy, hy⟩
    cases h0 : f u₀ with
    | inl v₀ => exact Or.inl fun u ↦ (hwalk (hF u₀ u).some).1 ⟨v₀, h0⟩
    | inr w₀ => exact Or.inr fun u ↦ (hwalk (hF u₀ u).some).2 ⟨w₀, h0⟩
  have hInl : ∀ (f : F →g (G₁ ⊕g G₂)) (v₀ : V), f u₀ = Sum.inl v₀ → ∀ u, ∃ v, f u = Sum.inl v :=
    fun f _ h0 ↦ (hside f).resolve_right fun h ↦ by
      obtain ⟨w, hw⟩ := h u₀; rw [h0] at hw; exact nomatch hw
  have hInr : ∀ (f : F →g (G₁ ⊕g G₂)) (w₀ : W), f u₀ = Sum.inr w₀ → ∀ u, ∃ w, f u = Sum.inr w :=
    fun f _ h0 ↦ (hside f).resolve_left fun h ↦ by
      obtain ⟨v, hv⟩ := h u₀; rw [h0] at hv; exact nomatch hv
  have e : (F →g (G₁ ⊕g G₂)) ≃ (F →g G₁) ⊕ (F →g G₂) :=
    { toFun := fun f ↦
        match h0 : f u₀ with
        | Sum.inl v₀ =>
          Sum.inl { toFun := fun u ↦ (hInl f v₀ h0 u).choose
                    map_rel' := fun {a b} hab ↦ by
                      have ha := (hInl f v₀ h0 a).choose_spec
                      have hb := (hInl f v₀ h0 b).choose_spec
                      have h1 := f.map_rel hab; rw [ha, hb] at h1; exact h1 }
        | Sum.inr w₀ =>
          Sum.inr { toFun := fun u ↦ (hInr f w₀ h0 u).choose
                    map_rel' := fun {a b} hab ↦ by
                      have ha := (hInr f w₀ h0 a).choose_spec
                      have hb := (hInr f w₀ h0 b).choose_spec
                      have h1 := f.map_rel hab; rw [ha, hb] at h1; exact h1 }
      invFun := Sum.elim
        (fun g₁ ↦ { toFun := fun u ↦ Sum.inl (g₁ u), map_rel' := fun h ↦ g₁.map_rel h })
        (fun g₂ ↦ { toFun := fun u ↦ Sum.inr (g₂ u), map_rel' := fun h ↦ g₂.map_rel h })
      left_inv := fun f ↦ by
        ext u
        dsimp only
        split
        · rename_i v₀ h0
          exact (hInl f v₀ h0 u).choose_spec.symm
        · rename_i w₀ h0
          exact (hInr f w₀ h0 u).choose_spec.symm
      right_inv := fun x ↦ by
        cases x with
        | inl g₁ =>
          change Sum.inl _ = Sum.inl g₁
          congr 1; ext u
          exact (Sum.inl.inj
            (hInl ⟨fun u ↦ Sum.inl (g₁ u), fun h ↦ g₁.map_rel h⟩ (g₁ u₀) rfl u).choose_spec).symm
        | inr g₂ =>
          change Sum.inr _ = Sum.inr g₂
          congr 1; ext u
          exact (Sum.inr.inj
            (hInr ⟨fun u ↦ Sum.inr (g₂ u), fun h ↦ g₂.map_rel h⟩ (g₂ u₀) rfl u).choose_spec).symm }
  rw [homCount, homCount, homCount, Nat.card_congr e, Nat.card_sum]

/-- Tensor product on the right multiplies homomorphism counts. -/
theorem homCount_tensorProd_right {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W} :
    homCount F (tensorProd G H) = homCount F G * homCount F H := by
  have e : (F →g tensorProd G H) ≃ (F →g G) × (F →g H) :=
    { toFun := fun f ↦
        ({ toFun := fun u ↦ (f u).1, map_rel' := fun h ↦ (f.map_rel h).1 },
         { toFun := fun u ↦ (f u).2, map_rel' := fun h ↦ (f.map_rel h).2 })
      invFun := fun ⟨f₁, f₂⟩ ↦
        { toFun := fun u ↦ (f₁ u, f₂ u), map_rel' := fun h ↦ ⟨f₁.map_rel h, f₂.map_rel h⟩ }
      left_inv := fun f ↦ by ext u <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ by apply Prod.ext <;> ext u <;> rfl }
  rw [homCount, homCount, homCount, Nat.card_congr e, Nat.card_prod]

/-- Connected-component factorization of homomorphism counts. -/
theorem homCount_eq_prod_connectedComponent [Finite V] [Finite W]
    (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G =
      ∏ᶠ c : F.ConnectedComponent,
        homCount (F.induce { v : V | F.connectedComponentMk v = c }) G := by
  classical
  have : Finite F.ConnectedComponent :=
    Finite.of_surjective F.connectedComponentMk Quot.mk_surjective
  have : Fintype F.ConnectedComponent := Fintype.ofFinite _
  have : ∀ c : F.ConnectedComponent,
      Finite (F.induce { v : V | F.connectedComponentMk v = c } →g G) := fun _ ↦ finite_hom _ _
  have e : (F →g G) ≃
      ∀ c : F.ConnectedComponent,
        (F.induce { v : V | F.connectedComponentMk v = c } →g G) :=
    { toFun := fun f c ↦ { toFun := fun v ↦ f v.1, map_rel' := fun h ↦ f.map_rel h }
      invFun := fun g ↦
        { toFun := fun v ↦ g (F.connectedComponentMk v) ⟨v, rfl⟩
          map_rel' := by
            intro u v huv
            have hcc : F.connectedComponentMk u = F.connectedComponentMk v :=
              ConnectedComponent.eq.mpr huv.reachable
            have hcast : ∀ {c₁ c₂ : F.ConnectedComponent} (h : c₁ = c₂) (x : V)
                (hx : F.connectedComponentMk x = c₁),
                g c₁ ⟨x, hx⟩ = g c₂ ⟨x, hx.trans h⟩ := by
              rintro c₁ _ rfl x hx; rfl
            rw [hcast hcc.symm v rfl]; exact (g (F.connectedComponentMk u)).map_rel huv }
      left_inv := fun _ ↦ by ext v; rfl
      right_inv := fun g ↦ by
        funext c; ext ⟨v, hv⟩; dsimp only
        have hcast : ∀ {c₁ c₂ : F.ConnectedComponent} (h : c₁ = c₂) (x : V)
            (hx : F.connectedComponentMk x = c₁),
            g c₁ ⟨x, hx⟩ = g c₂ ⟨x, hx.trans h⟩ := by
          rintro c₁ _ rfl x hx; rfl
        exact hcast hv v rfl }
  rw [finprod_eq_prod_of_fintype, homCount, Nat.card_congr e, Nat.card_pi]; rfl

private lemma finite_setoid [Finite V] : Finite (Setoid V) :=
  Finite.of_injective (fun s : Setoid V ↦ s.r) fun _ _ h ↦ by
    ext a b; exact iff_of_eq (congrFun (congrFun h a) b)

private lemma card_quotient_lt_of_ne_bot [Fintype V] (s : Setoid V) (hs : s ≠ ⊥)
    [Fintype (Quotient s)] : Fintype.card (Quotient s) < Fintype.card V := by
  classical
  have hnotinj : ¬ Function.Injective (Quotient.mk s) := by
    intro hinj; apply hs; ext a b
    exact ⟨fun h ↦ hinj (Quotient.sound h), fun h ↦ h ▸ s.refl a⟩
  rw [Function.Injective] at hnotinj; push Not at hnotinj
  obtain ⟨a, b, hab, hne⟩ := hnotinj
  have hsurj : Function.Surjective (fun x : { v : V // v ≠ b } ↦ Quotient.mk s x.1) := fun q ↦ by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    by_cases hv : v = b
    · exact ⟨⟨a, hne⟩, hv ▸ hab⟩
    · exact ⟨⟨v, hv⟩, rfl⟩
  have hle := Fintype.card_le_of_surjective _ hsurj
  have hlt : Fintype.card { v : V // v ≠ b } < Fintype.card V := by
    have h1 : Fintype.card { v : V // v ≠ b } + 1 = Fintype.card V := by
      have h2 := Fintype.card_subtype_compl (fun v : V ↦ v = b)
      simp only [Fintype.card_subtype_eq] at h2
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨b⟩
      change Fintype.card { v : V // ¬ v = b } + 1 = Fintype.card V
      omega
    omega
  exact lt_of_le_of_lt hle hlt

private def IsIndepSetoid (F : SimpleGraph V) (s : Setoid V) : Prop :=
  ∀ ⦃u v : V⦄, s.r u v → ¬ F.Adj u v

private def quotientGraph (F : SimpleGraph V) (s : Setoid V) (hs : IsIndepSetoid F s) :
    SimpleGraph (Quotient s) where
  Adj x y := ∃ a b : V, Quotient.mk s a = x ∧ Quotient.mk s b = y ∧ F.Adj a b
  symm := ⟨fun _ _ ⟨a, b, ha, hb, hab⟩ ↦ ⟨b, a, hb, ha, hab.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, ha, hb, hab⟩ ↦ hs (Quotient.exact (ha.trans hb.symm)) hab⟩

private lemma nonempty_iso_of_copy_both [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G.Copy H) (g : H.Copy G) :
    Nonempty (G ≃g H) := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype W
  have hcard : Fintype.card V = Fintype.card W :=
    le_antisymm (Fintype.card_le_of_injective f f.injective)
      (Fintype.card_le_of_injective g g.injective)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩
  let ef : V ≃ W := Equiv.ofBijective f hbij
  have hedge : Fintype.card G.edgeSet = Fintype.card H.edgeSet := by
    refine le_antisymm ?_ ?_
    · refine Fintype.card_le_of_injective (fun e : G.edgeSet ↦
        (⟨Sym2.map f e.1, by rcases e with ⟨e, he⟩; induction e using Sym2.ind with
          | _ u v => exact f.toHom.map_rel he⟩ : H.edgeSet)) ?_
      intro e₁ e₂ h12; exact Subtype.ext (Sym2.map.injective f.injective (congrArg Subtype.val h12))
    · refine Fintype.card_le_of_injective (fun e : H.edgeSet ↦
        (⟨Sym2.map g e.1, by rcases e with ⟨e, he⟩; induction e using Sym2.ind with
          | _ u v => exact g.toHom.map_rel he⟩ : G.edgeSet)) ?_
      intro e₁ e₂ h12; exact Subtype.ext (Sym2.map.injective g.injective (congrArg Subtype.val h12))
  let fEdge : G.edgeSet → H.edgeSet := fun e ↦
    ⟨Sym2.map ef e.1, by rcases e with ⟨e, he⟩; induction e using Sym2.ind with
      | _ u v => exact f.toHom.map_rel he⟩
  have hfsurj : Function.Surjective fEdge :=
    ((Fintype.bijective_iff_injective_and_card fEdge).mpr
      ⟨fun e₁ e₂ h12 ↦ Subtype.ext (Sym2.map.injective ef.injective (congrArg Subtype.val h12)),
        hedge⟩).2
  refine ⟨{ toEquiv := ef, map_rel_iff' := ?_ }⟩
  intro u v
  refine ⟨fun hadj ↦ ?_, fun hadj ↦ f.toHom.map_rel hadj⟩
  obtain ⟨⟨e, he⟩, hfe⟩ := hfsurj ⟨s(ef u, ef v), hadj⟩
  have hval : Sym2.map ef e = s(ef u, ef v) := congrArg Subtype.val hfe
  have hmap := congrArg (Sym2.map ef.symm) hval
  rw [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id] at hmap
  change e = s(ef.symm (ef u), ef.symm (ef v)) at hmap
  simp only [Equiv.symm_apply_apply] at hmap
  rw [hmap] at he
  exact he

private noncomputable def indepSetoidFinset [Finite V] (F : SimpleGraph V) :
    Finset { s : Setoid V // IsIndepSetoid F s } := by
  have := finite_setoid (V := V)
  exact (Set.finite_univ (α := { s : Setoid V // IsIndepSetoid F s })).toFinset

private lemma natCard_eq_sum_fiber {α β : Type*} [Finite α]
    (s : Finset β) (f : α → β) (hf : ∀ a, f a ∈ s) (g : β → ℕ)
    (hcard : ∀ b ∈ s, Nat.card { a : α // f a = b } = g b) :
    Nat.card α = ∑ b ∈ s, g b := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := s) (fun a _ ↦ hf a)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [← hcard b hb, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma homCount_eq_sum_embCount_quotient [Finite V] [Finite W]
    (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G = ∑ s ∈ indepSetoidFinset F, embCount (quotientGraph F s.1 s.2) G := by
  classical
  have := finite_hom F G
  refine natCard_eq_sum_fiber (indepSetoidFinset F)
    (fun f : F →g G ↦ ⟨Setoid.ker f, fun u v huv hadj ↦ by
      have h1 := f.map_rel hadj; rw [show f u = f v from huv] at h1; exact G.loopless.irrefl _ h1⟩)
    (fun _ ↦ by simp [indepSetoidFinset])
    (fun s ↦ embCount (quotientGraph F s.1 s.2) G) fun ⟨s, hs⟩ _ ↦ ?_
  refine Nat.card_congr
    { toFun := fun ⟨f, hker⟩ ↦
        have hker' : ∀ a b, s.r a b ↔ f a = f b := fun a b ↦ by
          have h := congrArg (fun t : Setoid V ↦ t.r a b) (congrArg Subtype.val hker)
          exact h.symm.to_iff
        { toHom :=
            { toFun := Quotient.lift f (fun a b hab ↦ (hker' a b).mp hab)
              map_rel' := by
                rintro x y ⟨a, b, rfl, rfl, hab⟩; exact f.map_rel hab }
          injective' := fun x y hxy ↦ by
            obtain ⟨a, rfl⟩ := Quotient.exists_rep x
            obtain ⟨b, rfl⟩ := Quotient.exists_rep y
            exact Quotient.sound ((hker' a b).mpr hxy) }
      invFun := fun g ↦
        ⟨{ toFun := fun v ↦ g (Quotient.mk s v)
           map_rel' := fun hab ↦ g.toHom.map_rel ⟨_, _, rfl, rfl, hab⟩ },
         Subtype.ext (by
           ext a b
           change g.toHom (Quotient.mk s a) = g.toHom (Quotient.mk s b) ↔ s.r a b
           rw [g.injective.eq_iff]; exact Quotient.eq (r := s))⟩
      left_inv := fun ⟨f, _⟩ ↦ by apply Subtype.ext; ext v; rfl
      right_inv := fun g ↦ by ext x; obtain ⟨v, rfl⟩ := Quotient.exists_rep x; rfl }

private def quotientBotIso (F : SimpleGraph V) :
    quotientGraph F ⊥ (fun _ _ h hadj ↦ F.loopless.irrefl _ (h ▸ hadj)) ≃g F where
  toEquiv :=
    { toFun := Quotient.lift id (fun _ _ h ↦ h)
      invFun := Quotient.mk ⊥
      left_inv := fun x ↦ by obtain ⟨v, rfl⟩ := Quotient.exists_rep x; rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro x y
    obtain ⟨u, rfl⟩ := Quotient.exists_rep x
    obtain ⟨v, rfl⟩ := Quotient.exists_rep y
    constructor
    · intro h; exact ⟨u, v, rfl, rfl, h⟩
    · rintro ⟨a, b, ha, hb, hab⟩
      have ha' : a = u := Quotient.exact ha
      have hb' : b = v := Quotient.exact hb
      exact ha' ▸ hb' ▸ hab

private lemma homCount_complete_one [Fintype V] (K : SimpleGraph V) :
    homCount (completeGraph (Fin 1)) K = Fintype.card V := by
  have e : (completeGraph (Fin 1) →g K) ≃ V :=
    { toFun := fun f ↦ f 0
      invFun := fun u ↦
        { toFun := fun _ ↦ u, map_rel' := fun h ↦ False.elim (h (Subsingleton.elim _ _)) }
      left_inv := fun f ↦ by ext i; exact congrArg f (Subsingleton.elim 0 i)
      right_inv := fun _ ↦ rfl }
  rw [homCount, Nat.card_congr e, Nat.card_eq_fintype_card]

/-- **Lovász isomorphism theorem**: two finite nonempty simple graphs `G` and `H` are isomorphic
if and only if `homCount F G = homCount F H` for every simple graph `F` on `Fin k` with
`1 ≤ k ≤ min |V(G)| |V(H)|`. -/
theorem lovasz_isomorphism_theorem [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    Nonempty (G ≃g H) ↔
      ∀ (k : ℕ), 1 ≤ k → k ≤ min (Fintype.card V) (Fintype.card W) →
        ∀ (F : SimpleGraph (Fin k)), homCount F G = homCount F H := by
  classical
  constructor
  · rintro ⟨e⟩ k _ _ F
    exact homCount_congr Iso.refl e
  · intro hhom
    have hK1 : homCount (completeGraph (Fin 1)) G = homCount (completeGraph (Fin 1)) H :=
      hhom 1 (le_refl 1) (le_min Fintype.card_pos Fintype.card_pos) (completeGraph (Fin 1))
    rw [homCount_complete_one G, homCount_complete_one H] at hK1
    set m := Fintype.card V
    have hemb : ∀ k ≤ m, 1 ≤ k → ∀ (F : SimpleGraph (Fin k)), embCount F G = embCount F H := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hkm hk1 F
        have hsumG := homCount_eq_sum_embCount_quotient F G
        have hsumH := homCount_eq_sum_embCount_quotient F H
        let botElem : { s : Setoid (Fin k) // IsIndepSetoid F s } :=
          ⟨⊥, fun _ _ h hadj ↦ F.loopless.irrefl _ (h ▸ hadj)⟩
        have hmemBot : botElem ∈ indepSetoidFinset F := by simp [indepSetoidFinset]
        have hsplitG := Finset.add_sum_erase (indepSetoidFinset F)
          (fun s ↦ embCount (quotientGraph F s.1 s.2) G) hmemBot
        have hsplitH := Finset.add_sum_erase (indepSetoidFinset F)
          (fun s ↦ embCount (quotientGraph F s.1 s.2) H) hmemBot
        have hrest :
            ∑ s ∈ (indepSetoidFinset F).erase botElem, embCount (quotientGraph F s.1 s.2) G =
            ∑ s ∈ (indepSetoidFinset F).erase botElem, embCount (quotientGraph F s.1 s.2) H := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsne : s.1 ≠ ⊥ := fun h ↦ (Finset.mem_erase.mp hs).1 (Subtype.ext h)
          have hlt : Fintype.card (Quotient s.1) < k := by
            simpa using card_quotient_lt_of_ne_bot s.1 hsne
          have hpos : 1 ≤ Fintype.card (Quotient s.1) := by
            have : Nonempty (Quotient s.1) := ⟨Quotient.mk s.1 ⟨0, hk1⟩⟩
            exact Fintype.card_pos
          let eQ := Fintype.equivFin (Quotient s.1)
          let Q := (quotientGraph F s.1 s.2).map eQ.toEmbedding
          have hQiso : quotientGraph F s.1 s.2 ≃g Q := Iso.map eQ _
          rw [embCount_congr hQiso Iso.refl, embCount_congr hQiso Iso.refl]
          exact ih _ hlt (le_trans (le_of_lt hlt) hkm) hpos Q
        have hhomF : homCount F G = homCount F H :=
          hhom k hk1 (by rw [← hK1, min_self]; exact hkm) F
        rw [hsumG, hsumH, ← hsplitG, ← hsplitH, hrest] at hhomF
        have hbotEq := Nat.add_right_cancel hhomF
        rw [← embCount_congr (quotientBotIso F) Iso.refl,
          ← embCount_congr (quotientBotIso F) Iso.refl]
        exact hbotEq
    let eG := Fintype.equivFin V
    let eH := Fintype.equivFinOfCardEq hK1.symm
    let FG := G.map eG.toEmbedding
    let FH := H.map eH.toEmbedding
    have hisoG : G ≃g FG := Iso.map eG G
    have hisoH : H ≃g FH := Iso.map eH H
    have hGH_eq : embCount G H = embCount G G := by
      rw [embCount_congr hisoG Iso.refl, embCount_congr hisoG Iso.refl]
      exact (hemb m (le_refl m) Fintype.card_pos FG).symm
    have hHG_eq : embCount H G = embCount H H := by
      rw [embCount_congr hisoH Iso.refl, embCount_congr hisoH Iso.refl]
      exact hemb m (le_refl m) Fintype.card_pos FH
    have hGH_pos : 0 < embCount G H := by
      rw [hGH_eq]; exact Nat.card_pos_iff.mpr ⟨⟨Copy.id G⟩, finite_copy G G⟩
    have hHG_pos : 0 < embCount H G := by
      rw [hHG_eq]; exact Nat.card_pos_iff.mpr ⟨⟨Copy.id H⟩, finite_copy H H⟩
    obtain ⟨f⟩ := (Nat.card_pos_iff.mp hGH_pos).1
    obtain ⟨g⟩ := (Nat.card_pos_iff.mp hHG_pos).1
    exact nonempty_iso_of_copy_both f g

private noncomputable def surjHomCount (G : SimpleGraph V) (F : SimpleGraph W) : ℕ :=
  Nat.card { f : G →g F // Function.Surjective f }

private lemma surjHomCount_congr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} (eG : G₁ ≃g G₂) (eF : F₁ ≃g F₂) :
    surjHomCount G₁ F₁ = surjHomCount G₂ F₂ := by
  refine Nat.card_congr
    { toFun := fun ⟨f, hf⟩ ↦
        ⟨(eF.toHom.comp f).comp eG.symm.toHom,
          eF.surjective.comp (hf.comp eG.symm.surjective)⟩
      invFun := fun ⟨g, hg⟩ ↦
        ⟨(eF.symm.toHom.comp g).comp eG.toHom,
          eF.symm.surjective.comp (hg.comp eG.surjective)⟩
      left_inv := fun ⟨f, _⟩ ↦ by apply Subtype.ext; ext v; simp
      right_inv := fun ⟨g, _⟩ ↦ by apply Subtype.ext; ext v; simp }

private lemma homCount_eq_sum_surjHomCount_induce [Finite V] [Fintype W] [Nonempty V]
    (G : SimpleGraph V) (F : SimpleGraph W) :
    homCount G F =
      ∑ S ∈ (Finset.univ : Finset W).powerset.filter Finset.Nonempty,
        surjHomCount G (F.induce (S : Set W)) := by
  classical
  cases nonempty_fintype V
  have := finite_hom G F
  refine natCard_eq_sum_fiber ((Finset.univ : Finset W).powerset.filter Finset.Nonempty)
    (fun f : G →g F ↦ Finset.univ.image f)
    (fun f ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.univ_nonempty.image f⟩)
    (fun S ↦ surjHomCount G (F.induce (S : Set W))) fun S _ ↦ ?_
  refine Nat.card_congr
    { toFun := fun ⟨f, hS⟩ ↦
        ⟨{ toFun := fun v ↦ ⟨f v, Finset.mem_coe.mpr (by
             have : f v ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ v)
             rwa [hS] at this)⟩
           map_rel' := fun h ↦ f.map_rel h },
         fun ⟨w, hw⟩ ↦ by
           have hw' : w ∈ Finset.univ.image f := by
             rw [hS]; exact Finset.mem_coe.mp hw
           obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hw'
           exact ⟨v, Subtype.ext hv⟩⟩
      invFun := fun ⟨g, hg⟩ ↦
        ⟨{ toFun := fun v ↦ (g v).1, map_rel' := fun h ↦ g.map_rel h },
         by
           ext w
           simp only [Finset.mem_image, Finset.mem_univ, true_and]
           constructor
           · rintro ⟨v, rfl⟩; exact Finset.mem_coe.mp (g v).2
           · intro hw
             obtain ⟨v, hv⟩ := hg ⟨w, Finset.mem_coe.mpr hw⟩
             exact ⟨v, congrArg Subtype.val hv⟩⟩
      left_inv := fun ⟨f, _⟩ ↦ by apply Subtype.ext; ext v; rfl
      right_inv := fun ⟨g, _⟩ ↦ by apply Subtype.ext; ext v; rfl }

/-- **Chaudhuri–Vardi right isomorphism theorem**: two finite nonempty simple graphs `G` and `H`
are isomorphic if and only if `homCount G F = homCount H F` for every simple graph `F` on `Fin k`
with `1 ≤ k ≤ max |V(G)| |V(H)|`. -/
theorem chaudhuri_vardi_isomorphism_theorem [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    Nonempty (G ≃g H) ↔
      ∀ (k : ℕ), 1 ≤ k → k ≤ max (Fintype.card V) (Fintype.card W) →
        ∀ (F : SimpleGraph (Fin k)), homCount G F = homCount H F := by
  classical
  constructor
  · rintro ⟨e⟩ k _ _ F
    exact homCount_congr e Iso.refl
  · intro hhom
    set m := max (Fintype.card V) (Fintype.card W)
    have hsurj : ∀ k ≤ m, 1 ≤ k → ∀ (F : SimpleGraph (Fin k)),
        surjHomCount G F = surjHomCount H F := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hkm hk1 F
        have hG := homCount_eq_sum_surjHomCount_induce G F
        have hH := homCount_eq_sum_surjHomCount_induce H F
        let dom : Finset (Finset (Fin k)) :=
          (Finset.univ : Finset (Fin k)).powerset.filter Finset.Nonempty
        have hmemTop : (Finset.univ : Finset (Fin k)) ∈ dom :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),
            ⟨⟨0, hk1⟩, Finset.mem_univ _⟩⟩
        have hsplitG := Finset.add_sum_erase dom
          (fun S : Finset (Fin k) ↦ surjHomCount G (F.induce (S : Set (Fin k)))) hmemTop
        have hsplitH := Finset.add_sum_erase dom
          (fun S : Finset (Fin k) ↦ surjHomCount H (F.induce (S : Set (Fin k)))) hmemTop
        have hrest :
            ∑ S ∈ dom.erase Finset.univ, surjHomCount G (F.induce (S : Set (Fin k))) =
            ∑ S ∈ dom.erase Finset.univ, surjHomCount H (F.induce (S : Set (Fin k))) := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hSne : S ≠ Finset.univ := (Finset.mem_erase.mp hS).1
          have hSnonempty : S.Nonempty := (Finset.mem_filter.mp (Finset.mem_erase.mp hS).2).2
          have hlt : S.card < k := by
            have h1 := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSne)
            rw [Finset.card_univ, Fintype.card_fin] at h1; exact h1
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr hSnonempty
          have hcardS : Fintype.card (S : Set (Fin k)) = S.card := by simp
          let eS : (S : Set (Fin k)) ≃ Fin S.card := Fintype.equivFinOfCardEq hcardS
          let FS := (F.induce (S : Set (Fin k))).map eS.toEmbedding
          have hFSiso : F.induce (S : Set (Fin k)) ≃g FS := Iso.map eS _
          rw [surjHomCount_congr Iso.refl hFSiso, surjHomCount_congr Iso.refl hFSiso]
          exact ih S.card hlt (le_trans (le_of_lt hlt) hkm) hpos FS
        have hhomF : homCount G F = homCount H F := hhom k hk1 hkm F
        rw [hG, hH] at hhomF
        change ∑ S ∈ dom, surjHomCount G (F.induce (S : Set (Fin k))) =
          ∑ S ∈ dom, surjHomCount H (F.induce (S : Set (Fin k))) at hhomF
        rw [← hsplitG, ← hsplitH, hrest] at hhomF
        have htop := Nat.add_right_cancel hhomF
        let eUniv : F.induce ((Finset.univ : Finset (Fin k)) : Set (Fin k)) ≃g F :=
          { toEquiv := Equiv.subtypeUnivEquiv (fun x ↦ Finset.mem_coe.mpr (Finset.mem_univ x))
            map_rel_iff' := Iff.rfl }
        rw [← surjHomCount_congr Iso.refl eUniv, ← surjHomCount_congr Iso.refl eUniv]
        exact htop
    let eG := Fintype.equivFin V
    let eH := Fintype.equivFin W
    have hGH_eq : surjHomCount G H = surjHomCount H H := by
      rw [surjHomCount_congr Iso.refl (Iso.map eH H), surjHomCount_congr Iso.refl (Iso.map eH H)]
      exact hsurj (Fintype.card W) (le_max_right _ _) Fintype.card_pos (H.map eH.toEmbedding)
    have hHG_eq : surjHomCount H G = surjHomCount G G := by
      rw [surjHomCount_congr Iso.refl (Iso.map eG G), surjHomCount_congr Iso.refl (Iso.map eG G)]
      exact (hsurj (Fintype.card V) (le_max_left _ _) Fintype.card_pos (G.map eG.toEmbedding)).symm
    have hfinGG : Finite { f : G →g G // Function.Surjective f } :=
      Finite.of_injective Subtype.val Subtype.val_injective
    have hfinHH : Finite { f : H →g H // Function.Surjective f } :=
      Finite.of_injective Subtype.val Subtype.val_injective
    have hGH_pos : 0 < surjHomCount G H := by
      rw [hGH_eq]; exact Nat.card_pos_iff.mpr ⟨⟨⟨Hom.id, Function.surjective_id⟩⟩, hfinHH⟩
    have hHG_pos : 0 < surjHomCount H G := by
      rw [hHG_eq]; exact Nat.card_pos_iff.mpr ⟨⟨⟨Hom.id, Function.surjective_id⟩⟩, hfinGG⟩
    obtain ⟨⟨f, hf⟩⟩ := (Nat.card_pos_iff.mp hGH_pos).1
    obtain ⟨⟨g, hg⟩⟩ := (Nat.card_pos_iff.mp hHG_pos).1
    have hcard : Fintype.card V = Fintype.card W :=
      le_antisymm (Fintype.card_le_of_surjective g hg) (Fintype.card_le_of_surjective f hf)
    have hfinj : Function.Injective f :=
      ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, hcard⟩).1
    have hginj : Function.Injective g :=
      ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg, hcard.symm⟩).1
    exact nonempty_iso_of_copy_both ⟨f, hfinj⟩ ⟨g, hginj⟩

end CslibFrontier.SimpleGraph

