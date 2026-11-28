module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grassmannians over Finite Fields, Quotient Bijections, and Subspace Sunflowers

This module develops foundational combinatorics of Grassmannians `Gr(V, ℓ)` over finite-dimensional
vector spaces `V` over finite fields (and division rings where applicable), strictly under standard
Lean axioms:

* **Grassmannian and Zoom carriers**: `Grassmann F V ℓ`, `Zoom F V Q W ℓ`, canonical quotient
  bijections `equivGrassmannQuot` and `zoomEquivGrassmannQuot`, and $q$-binomial cardinality bounds.
* **Subspace-disjointness density** (`card_grassmann_disjoint_div_ge`): lower bound on the fraction
  of `k`-subspaces intersecting a fixed subspace `H` trivially.
* **Subspace sunflower lemma** (`exists_subspaceSunflower`): any sufficiently large family of
  `d`-subspaces contains an `r`-sunflower whose petals pairwise intersect in a common core.
* **Codimension-sunflower dual** (`exists_codimSunflower`): dual formulation for families of
  codimension-`r` subspaces, yielding an intersection-regular subfamily.

## Main definitions

* `CslibFrontier.Grassmannian.Grassmann`: subspaces of `V` of fixed finite rank `ℓ`.
* `CslibFrontier.Grassmannian.Zoom`: subspaces of rank `ℓ` lying between `Q` and `W`.
* `CslibFrontier.Grassmannian.sideConditionExt`: unique linear extension on `L ⊔ H` for `L ⊓ H = ⊥`.
* `CslibFrontier.Grassmannian.IsSubspaceSunflower`: subspace sunflower predicate.

## Main results

* `CslibFrontier.Grassmannian.equivGrassmannQuot`,
  `CslibFrontier.Grassmannian.zoomEquivGrassmannQuot`: quotient bijections on Grassmannians.
* `CslibFrontier.Grassmannian.card_grassmann_mul_prod`,
  `CslibFrontier.Grassmannian.card_grassmann_hyperplane_div_le`: Grassmannian counting and
  Gaussian binomial ratio bounds.
* `CslibFrontier.Grassmannian.card_grassmann_disjoint_div_ge`: fraction of subspaces disjoint from
  a given subspace.
* `CslibFrontier.Grassmannian.exists_subspaceSunflower`: subspace sunflower lemma.
* `CslibFrontier.Grassmannian.exists_codimSunflower`: dual codimension-sunflower theorem.
-/

public section

namespace CslibFrontier.Grassmannian

open scoped BigOperators

section Definitions

variable (F : Type*) (V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]

/-- The **Grassmannian** of `k`-dimensional linear subspaces of `V` over `F`. -/
abbrev Grassmann (k : ℕ) : Type _ :=
  {L : Submodule F V // Module.finrank F L = k}

/-- The **zoom** (subspace interval) of `ℓ`-dimensional subspaces of `V` containing `Q` and
contained in `W`. -/
abbrev Zoom (Q W : Submodule F V) (ℓ : ℕ) : Type _ :=
  {L : Grassmann F V ℓ // Q ≤ L.1 ∧ L.1 ≤ W}

/-- A finite collection `S` of subspaces forms a **linear sunflower** if there exists a core
subspace `K` such that `A ⊓ B = K` for all distinct `A, B ∈ S`. -/
@[expose] def IsSubspaceSunflower {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (S : Finset (Submodule F V)) : Prop :=
  ∃ K : Submodule F V, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ⊓ B = K

/-- Characterization of `IsSubspaceSunflower`. -/
theorem isSubspaceSunflower_iff {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {S : Finset (Submodule F V)} :
    IsSubspaceSunflower S ↔ ∃ K : Submodule F V, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ⊓ B = K :=
  Iff.rfl

end Definitions

section SideCondition

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Linear isomorphism `L × H ≃ₗ[F] ↥(L ⊔ H)` when `L ⊓ H = ⊥`. -/
private noncomputable def prodEquivSup {L H : Submodule F V} (hdisj : L ⊓ H = ⊥) :
    (L × H) ≃ₗ[F] ↥(L ⊔ H) :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (L ⊔ H) (L.subtype.coprod H.subtype) fun p ↦
      Submodule.add_mem_sup p.1.2 p.2.2)
    ⟨fun p₁ p₂ h ↦ by
      have hv : (p₁.1 : V) + (p₁.2 : V) = (p₂.1 : V) + (p₂.2 : V) :=
        congrArg Subtype.val h
      have hdiff : (p₁.1 : V) - (p₂.1 : V) = (p₂.2 : V) - (p₁.2 : V) := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (p₂.2 : V)]; exact hv
      have hmem : (p₁.1 : V) - (p₂.1 : V) ∈ L ⊓ H :=
        ⟨L.sub_mem p₁.1.2 p₂.1.2, hdiff ▸ H.sub_mem p₂.2.2 p₁.2.2⟩
      rw [hdisj, Submodule.mem_bot] at hmem
      have h1 : p₁.1 = p₂.1 := Subtype.ext (sub_eq_zero.mp hmem)
      have h2 : p₁.2 = p₂.2 := Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hmem)).symm
      exact Prod.ext h1 h2,
     fun ⟨z, hz⟩ ↦ by
      rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext rfl⟩⟩

/-- Given two subspaces `L, H ≤ V` with `L ⊓ H = ⊥` and linear maps `f : L →ₗ[F] W`,
`h : H →ₗ[F] W`, `sideConditionExt` is the unique linear extension on `L ⊔ H` agreeing with `f`
on `L` and `h` on `H`. -/
noncomputable def sideConditionExt {W : Type*} [AddCommGroup W] [Module F W]
    {L H : Submodule F V} (hdisj : L ⊓ H = ⊥) (f : L →ₗ[F] W) (h : H →ₗ[F] W) :
    ↥(L ⊔ H) →ₗ[F] W :=
  (f.coprod h).comp (prodEquivSup hdisj).symm.toLinearMap

/-- `sideConditionExt` evaluates as `f x + h y` on a sum `x + y` with `x ∈ L`, `y ∈ H`. -/
theorem sideConditionExt_add {W : Type*} [AddCommGroup W] [Module F W]
    {L H : Submodule F V} (hdisj : L ⊓ H = ⊥) (f : L →ₗ[F] W) (h : H →ₗ[F] W)
    (x : L) (y : H) :
    sideConditionExt hdisj f h ⟨(x : V) + y, Submodule.add_mem_sup x.2 y.2⟩ = f x + h y := by
  have heq : (prodEquivSup hdisj) (x, y) = ⟨(x : V) + y, Submodule.add_mem_sup x.2 y.2⟩ := rfl
  rw [sideConditionExt, LinearMap.comp_apply, ← heq, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  rfl

/-- `sideConditionExt` restricts to `f` on `L`. -/
theorem sideConditionExt_left {W : Type*} [AddCommGroup W] [Module F W]
    {L H : Submodule F V} (hdisj : L ⊓ H = ⊥) (f : L →ₗ[F] W) (h : H →ₗ[F] W) (x : L) :
    sideConditionExt hdisj f h ⟨x.1, Submodule.mem_sup_left x.2⟩ = f x := by
  have := sideConditionExt_add hdisj f h x 0
  simpa only [ZeroMemClass.coe_zero, add_zero, map_zero] using this

/-- `sideConditionExt` restricts to `h` on `H`. -/
theorem sideConditionExt_right {W : Type*} [AddCommGroup W] [Module F W]
    {L H : Submodule F V} (hdisj : L ⊓ H = ⊥) (f : L →ₗ[F] W) (h : H →ₗ[F] W) (y : H) :
    sideConditionExt hdisj f h ⟨y.1, Submodule.mem_sup_right y.2⟩ = h y := by
  have := sideConditionExt_add hdisj f h 0 y
  simpa only [ZeroMemClass.coe_zero, zero_add, map_zero] using this

/-- Uniqueness of the `(H, h)`-extension: any linear map on `L ⊔ H` agreeing with `f` on `L` and
with `h` on `H` equals `sideConditionExt hdisj f h`. -/
theorem sideConditionExt_unique {W : Type*} [AddCommGroup W] [Module F W]
    {L H : Submodule F V} (hdisj : L ⊓ H = ⊥) (f : L →ₗ[F] W) (h : H →ₗ[F] W)
    {g : ↥(L ⊔ H) →ₗ[F] W}
    (hgL : ∀ x : L, g ⟨x.1, Submodule.mem_sup_left x.2⟩ = f x)
    (hgH : ∀ y : H, g ⟨y.1, Submodule.mem_sup_right y.2⟩ = h y) :
    g = sideConditionExt hdisj f h := by
  ext ⟨z, hz⟩
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  have hsplit : (⟨x + y, Submodule.add_mem_sup hx hy⟩ : ↥(L ⊔ H)) =
      ⟨x, Submodule.mem_sup_left hx⟩ + ⟨y, Submodule.mem_sup_right hy⟩ := rfl
  rw [hsplit, map_add, hgL ⟨x, hx⟩, hgH ⟨y, hy⟩]
  exact (sideConditionExt_add hdisj f h ⟨x, hx⟩ ⟨y, hy⟩).symm

/-- Existence and uniqueness of the linear lift of `f : V →ₗ[F] W` to `V ⧸ Q` when `f` vanishes
on `Q`. -/
theorem existsUnique_quotLift {W : Type*} [AddCommGroup W] [Module F W]
    (Q : Submodule F V) (f : V →ₗ[F] W) (hf : ∀ x ∈ Q, f x = 0) :
    ∃! g : (V ⧸ Q) →ₗ[F] W, ∀ x : V, g (Q.mkQ x) = f x := by
  refine ⟨Q.liftQ f (fun x hx ↦ LinearMap.mem_ker.mpr (hf x hx)), fun _ ↦ rfl, fun g hg ↦ ?_⟩
  ext x
  exact hg x

end SideCondition

section QuotientBijections

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- For a subspace `Q ≤ V` and any `K : Submodule F (V ⧸ Q)`, the dimension of the preimage
`K.comap Q.mkQ` equals `finrank F K + finrank F Q`. -/
theorem finrank_comap_mkQ (Q : Submodule F V) (K : Submodule F (V ⧸ Q)) :
    Module.finrank F (K.comap Q.mkQ) = Module.finrank F K + Module.finrank F Q := by
  let f : ↥(K.comap Q.mkQ) →ₗ[F] K :=
    LinearMap.codRestrict K (Q.mkQ.comp (K.comap Q.mkQ).subtype) fun x ↦ x.2
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Q y
    exact ⟨⟨x, hy⟩, Subtype.ext rfl⟩
  have hker : LinearMap.ker f = Q.comap (K.comap Q.mkQ).subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, Subtype.ext_iff,
      ZeroMemClass.coe_zero]
    change Q.mkQ x = 0 ↔ x ∈ Q
    exact Submodule.Quotient.mk_eq_zero Q
  have hker_dim : Module.finrank F (LinearMap.ker f) = Module.finrank F Q := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe (Submodule.le_comap_mkQ Q K)).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, hker_dim] at hrn
  exact hrn.symm

/-- For `Q ≤ L ≤ V`, the image `L.map Q.mkQ` in `V ⧸ Q` has dimension
`finrank F L - finrank F Q`. -/
theorem finrank_map_mkQ {Q L : Submodule F V} (hQL : Q ≤ L) :
    Module.finrank F (L.map Q.mkQ) = Module.finrank F L - Module.finrank F Q := by
  have hcomap : (L.map Q.mkQ).comap Q.mkQ = L := by
    rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hQL]
  have h := finrank_comap_mkQ Q (L.map Q.mkQ)
  rw [hcomap] at h
  omega

/-- Canonical bijection between `{L : Grassmann F V ℓ // Q ≤ L.1}` and
`Grassmann F (V ⧸ Q) (ℓ - finrank F Q)` when `finrank F Q ≤ ℓ`. -/
@[expose] noncomputable def equivGrassmannQuot (Q : Submodule F V) {ℓ : ℕ}
    (hq : Module.finrank F Q ≤ ℓ) :
    {L : Grassmann F V ℓ // Q ≤ L.1} ≃ Grassmann F (V ⧸ Q) (ℓ - Module.finrank F Q) where
  toFun L := ⟨L.1.1.map Q.mkQ, by rw [finrank_map_mkQ L.2, L.1.2]⟩
  invFun K := ⟨⟨K.1.comap Q.mkQ, by rw [finrank_comap_mkQ, K.2]; omega⟩,
    Submodule.le_comap_mkQ Q K.1⟩
  left_inv L := Subtype.ext <| Subtype.ext <| by
    change (L.1.1.map Q.mkQ).comap Q.mkQ = L.1.1
    rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr L.2]
  right_inv K := Subtype.ext <| by
    change (K.1.comap Q.mkQ).map Q.mkQ = K.1
    exact Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective Q) K.1

/-- Canonical bijection between `Zoom F V Q W ℓ` and
`Grassmann F (W ⧸ Q.comap W.subtype) (ℓ - finrank F Q)` when `Q ≤ W` and `finrank F Q ≤ ℓ`. -/
@[expose] noncomputable def zoomEquivGrassmannQuot {Q W : Submodule F V} (hQW : Q ≤ W) {ℓ : ℕ}
    (hq : Module.finrank F Q ≤ ℓ) :
    Zoom F V Q W ℓ ≃ Grassmann F (W ⧸ Q.comap W.subtype) (ℓ - Module.finrank F Q) :=
  let e1 : Zoom F V Q W ℓ ≃ {L : Grassmann F W ℓ // Q.comap W.subtype ≤ L.1} :=
    { toFun := fun L ↦
        ⟨⟨L.1.1.comap W.subtype, by
          rw [(Submodule.comapSubtypeEquivOfLe L.2.2).finrank_eq, L.1.2]⟩,
         Submodule.comap_mono L.2.1⟩
      invFun := fun L ↦
        ⟨⟨L.1.1.map W.subtype, by
          rw [(Submodule.equivMapOfInjective W.subtype W.injective_subtype L.1.1).symm.finrank_eq,
            L.1.2]⟩,
         ⟨by
           have hm := Submodule.map_mono (f := W.subtype) L.2
           rwa [Submodule.map_comap_subtype, inf_eq_right.mpr hQW] at hm,
          Submodule.map_subtype_le W L.1.1⟩⟩
      left_inv := fun L ↦ Subtype.ext <| Subtype.ext <| by
        change (L.1.1.comap W.subtype).map W.subtype = L.1.1
        rw [Submodule.map_comap_subtype, inf_eq_right.mpr L.2.2]
      right_inv := fun L ↦ Subtype.ext <| Subtype.ext <| by
        change (L.1.1.map W.subtype).comap W.subtype = L.1.1
        exact Submodule.comap_map_eq_of_injective W.injective_subtype L.1.1 }
  have hQdim : Module.finrank F (Q.comap W.subtype) = Module.finrank F Q :=
    (Submodule.comapSubtypeEquivOfLe hQW).finrank_eq
  e1.trans <| (equivGrassmannQuot (Q.comap W.subtype) (hQdim.le.trans hq)).trans <|
    Equiv.subtypeEquivRight fun _ ↦ by rw [hQdim]

end QuotientBijections

section GrassmannCounting

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Ordered linearly independent `k`-tuples in `V` over `F`, disjoint from a subspace `H`. -/
private abbrev DisjointLITuple (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    (H : Submodule F V) (k : ℕ) : Type _ :=
  {v : Fin k → V // LinearIndependent F v ∧ Submodule.span F (Set.range v) ⊓ H = ⊥}

private theorem card_disjointLITuple (H : Submodule F V) (k : ℕ) :
    Nat.card (DisjointLITuple F V H k) =
      ∏ i : Fin k, (Nat.card F ^ Module.finrank F V - Nat.card F ^ (Module.finrank F H + i.1)) := by
  classical
  have : Finite V := Module.finite_of_finite F
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have : Unique (DisjointLITuple F V H 0) :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type, by simp⟩
        uniq := fun ⟨v, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0) }
    exact Nat.card_unique
  | succ k ih =>
    let step : DisjointLITuple F V H (k + 1) ≃
        Σ u : DisjointLITuple F V H k,
          {x : V // x ∉ Submodule.span F (Set.range u.1) ⊔ H} :=
      { toFun := fun ⟨v, hli, hdisj⟩ ↦
          let u : DisjointLITuple F V H k :=
            ⟨Fin.init v, hli.comp Fin.castSucc (Fin.castSucc_injective k), by
              refine le_antisymm ?_ bot_le
              calc Submodule.span F (Set.range (Fin.init v)) ⊓ H
                  ≤ Submodule.span F (Set.range v) ⊓ H :=
                    inf_le_inf_right H (Submodule.span_mono (by
                      rintro _ ⟨i, rfl⟩; exact ⟨Fin.castSucc i, rfl⟩))
                _ = ⊥ := hdisj⟩
          ⟨u, ⟨v (Fin.last k), fun hmem ↦ by
            rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
            have hsub : v (Fin.last k) - a ∈ Submodule.span F (Set.range v) ⊓ H :=
              ⟨Submodule.sub_mem _ (Submodule.subset_span ⟨Fin.last k, rfl⟩)
                (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Fin.castSucc i, rfl⟩) ha),
               by rw [← hab, add_sub_cancel_left]; exact hb⟩
            rw [hdisj, Submodule.mem_bot, sub_eq_zero] at hsub
            have hnot : v (Fin.last k) ∉ Submodule.span F (v '' {i | i ≠ Fin.last k}) :=
              hli.notMem_span_image (by simp)
            apply hnot
            rw [hsub]
            refine Submodule.span_mono ?_ ha
            rintro _ ⟨i, rfl⟩
            exact ⟨Fin.castSucc i, Fin.castSucc_ne_last i, rfl⟩⟩⟩
        invFun := fun ⟨u, x⟩ ↦
          ⟨Fin.snoc (α := fun _ ↦ V) u.1 x.1,
           ⟨by
             rw [linearIndependent_iff']
             intro s g hsum
             by_cases hlast : Fin.last k ∈ s
             · have hsplit := Finset.add_sum_erase s
                 (fun i ↦ g i • Fin.snoc (α := fun _ ↦ V) u.1 x.1 i) hlast
               rw [Fin.snoc_last] at hsplit
               have herase_mem :
                   ∑ i ∈ s.erase (Fin.last k), g i • Fin.snoc (α := fun _ ↦ V) u.1 x.1 i ∈
                     Submodule.span F (Set.range u.1) := by
                 refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
                 have hne : i ≠ Fin.last k := (Finset.mem_erase.mp hi).1
                 obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
                 rw [Fin.snoc_castSucc]
                 exact Submodule.subset_span ⟨j, rfl⟩
               have hgx : g (Fin.last k) = 0 := by
                 by_contra hne
                 have hxmem : x.1 ∈ Submodule.span F (Set.range u.1) := by
                   have h1 : g (Fin.last k) • x.1 =
                       -(∑ i ∈ s.erase (Fin.last k),
                         g i • Fin.snoc (α := fun _ ↦ V) u.1 x.1 i) :=
                     eq_neg_of_add_eq_zero_left (hsplit.symm ▸ hsum)
                   have h2 : x.1 = (g (Fin.last k))⁻¹ •
                       (-(∑ i ∈ s.erase (Fin.last k),
                         g i • Fin.snoc (α := fun _ ↦ V) u.1 x.1 i)) := by
                     rw [← h1, inv_smul_smul₀ hne]
                   rw [h2]
                   exact Submodule.smul_mem _ _ (Submodule.neg_mem _ herase_mem)
                 exact x.2 (Submodule.mem_sup_left hxmem)
               have hzero_of_notMem (t : Finset (Fin (k + 1))) (ht : Fin.last k ∉ t)
                   (ht_sum : ∑ i ∈ t, g i • Fin.snoc (α := fun _ ↦ V) u.1 x.1 i = 0) :
                   ∀ i ∈ t, g i = 0 := by
                 intro i hi
                 obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun h ↦ ht (h ▸ hi))
                 let s' : Finset (Fin k) :=
                   t.preimage Fin.castSucc (fun _ _ _ _ h ↦ Fin.castSucc_injective k h)
                 have hsum' : ∑ j' ∈ s', g (Fin.castSucc j') • u.1 j' = 0 := by
                   rw [← ht_sum]; symm
                   refine Finset.sum_bij (fun a ha ↦ ⟨a.1, Fin.val_lt_last (fun h ↦ ht (h ▸ ha))⟩)
                     (fun a ha ↦ Finset.mem_preimage.mpr (by simpa using ha))
                     (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                     (fun b hb ↦ ⟨Fin.castSucc b, Finset.mem_preimage.mp hb, Fin.ext rfl⟩)
                     (fun a ha ↦ by
                       obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (fun h ↦ ht (h ▸ ha))
                       simp [Fin.snoc_castSucc])
                 exact linearIndependent_iff'.mp u.2.1 s' (fun j' ↦ g (Fin.castSucc j')) hsum' j
                   (Finset.mem_preimage.mpr hi)
               intro i hi
               by_cases hil : i = Fin.last k
               · exact hil ▸ hgx
               · rw [hgx, zero_smul, zero_add] at hsplit
                 exact hzero_of_notMem (s.erase (Fin.last k)) (Finset.notMem_erase _ _)
                   (hsplit.trans hsum) i (Finset.mem_erase.mpr ⟨hil, hi⟩)
             · intro i hi
               obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun h ↦ hlast (h ▸ hi))
               let s' : Finset (Fin k) :=
                 s.preimage Fin.castSucc (fun _ _ _ _ h ↦ Fin.castSucc_injective k h)
               have hsum' : ∑ j' ∈ s', g (Fin.castSucc j') • u.1 j' = 0 := by
                 rw [← hsum]; symm
                 refine Finset.sum_bij (fun a ha ↦ ⟨a.1, Fin.val_lt_last (fun h ↦ hlast (h ▸ ha))⟩)
                   (fun a ha ↦ Finset.mem_preimage.mpr (by simpa using ha))
                   (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                   (fun b hb ↦ ⟨Fin.castSucc b, Finset.mem_preimage.mp hb, Fin.ext rfl⟩)
                   (fun a ha ↦ by
                     obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (fun h ↦ hlast (h ▸ ha))
                     simp [Fin.snoc_castSucc])
               exact linearIndependent_iff'.mp u.2.1 s' (fun j' ↦ g (Fin.castSucc j')) hsum' j
                 (Finset.mem_preimage.mpr hi),
            by
             have hrange : Set.range (Fin.snoc (α := fun _ ↦ V) u.1 x.1) =
                 insert x.1 (Set.range u.1) := by
               ext z
               simp only [Set.mem_range, Set.mem_insert_iff]
               constructor
               · rintro ⟨i, rfl⟩
                 refine Fin.lastCases (Or.inl (Fin.snoc_last _ _))
                   (fun j ↦ Or.inr ⟨j, by rw [Fin.snoc_castSucc]⟩) i
               · rintro (rfl | ⟨j, rfl⟩)
                 · exact ⟨Fin.last k, Fin.snoc_last _ _⟩
                 · exact ⟨Fin.castSucc j, Fin.snoc_castSucc _ _ _⟩
             rw [hrange, Submodule.span_insert]
             refine le_antisymm ?_ bot_le
             intro z ⟨hz1, hzH⟩
             rcases Submodule.mem_sup.mp hz1 with ⟨a, ha, b, hb, rfl⟩
             rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
             by_cases hc : c = 0
             · rw [hc, zero_smul, zero_add] at hzH ⊢
               have hmem : b ∈ Submodule.span F (Set.range u.1) ⊓ H := ⟨hb, hzH⟩
               rwa [u.2.2] at hmem
             · exfalso
               apply x.2
               have hx_eq : x.1 = c⁻¹ • ((-b) + (c • x.1 + b)) := by
                 rw [neg_add_cancel_comm_assoc, inv_smul_smul₀ hc]
               rw [hx_eq]
               exact Submodule.smul_mem _ _
                 (Submodule.add_mem_sup (Submodule.neg_mem _ hb) hzH)⟩⟩
        left_inv := fun ⟨v, _, _⟩ ↦ Subtype.ext (Fin.snoc_init_self v)
        right_inv := fun ⟨u, x⟩ ↦ by
          have hfst : Fin.init (Fin.snoc (α := fun _ ↦ V) u.1 x.1) = u.1 := by
            ext i; change Fin.snoc (α := fun _ ↦ V) u.1 x.1 i.castSucc = u.1 i
            rw [Fin.snoc_castSucc]
          refine Sigma.ext (Subtype.ext hfst) ?_
          have hsub_heq : ∀ {p q : V → Prop} {a : Subtype p} {b : Subtype q},
              p = q → a.1 = b.1 → HEq a b := by
            rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩ rfl h
            exact heq_of_eq (Subtype.ext h)
          exact hsub_heq (by ext z; simp [hfst]) (by dsimp only; exact Fin.snoc_last _ _) }
    let : Fintype V := Fintype.ofFinite V
    let : Fintype (DisjointLITuple F V H k) := Fintype.ofFinite _
    let (u : DisjointLITuple F V H k) :
        Fintype {x : V // x ∉ Submodule.span F (Set.range u.1) ⊔ H} := Fintype.ofFinite _
    have hfiber (u : DisjointLITuple F V H k) :
        Fintype.card {x : V // x ∉ Submodule.span F (Set.range u.1) ⊔ H} =
          Nat.card F ^ Module.finrank F V - Nat.card F ^ (Module.finrank F H + k) := by
      have : Module.Finite F ↥(Submodule.span F (Set.range u.1) ⊔ H) :=
        FiniteDimensional.finiteDimensional_submodule _
      have hdim_sup : Module.finrank F ↥(Submodule.span F (Set.range u.1) ⊔ H) =
          Module.finrank F H + k := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F (Set.range u.1)) H
        rw [u.2.2, finrank_bot, add_zero, finrank_span_eq_card u.2.1, Fintype.card_fin] at hmod
        omega
      have hcardV : Nat.card V = Nat.card F ^ Module.finrank F V := Module.natCard_eq_pow_finrank
      have hcardS : Nat.card ↥(Submodule.span F (Set.range u.1) ⊔ H) =
          Nat.card F ^ (Module.finrank F H + k) := by
        rw [Module.natCard_eq_pow_finrank (K := F), hdim_sup]
      have hpart : Fintype.card {x : V // x ∉ Submodule.span F (Set.range u.1) ⊔ H} +
          Nat.card ↥(Submodule.span F (Set.range u.1) ⊔ H) = Nat.card V := by
        let S : Finset V := Finset.univ.filter (fun x ↦ x ∈ Submodule.span F (Set.range u.1) ⊔ H)
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have h1 : Fintype.card {x : V // x ∉ Submodule.span F (Set.range u.1) ⊔ H} =
            (Finset.univ.filter (fun x : V ↦ x ∉ Submodule.span F (Set.range u.1) ⊔ H)).card :=
          Fintype.card_subtype _
        have h2 : Fintype.card ↥(Submodule.span F (Set.range u.1) ⊔ H) = S.card :=
          Fintype.card_subtype _
        rw [h1, h2]
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
          (p := fun x : V ↦ x ∈ Submodule.span F (Set.range u.1) ⊔ H)
        simpa only [S, Finset.card_univ, add_comm] using hsum
      omega
    rw [Nat.card_congr step, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      ih, Fin.prod_univ_castSucc, Fin.val_last, Fin.val_castSucc]

/-- Exact double-counting formula for the number of `k`-dimensional subspaces of `V` intersecting
a fixed subspace `H` trivially. -/
theorem card_grassmann_disjoint_mul_prod (H : Submodule F V) (k : ℕ) :
    Nat.card {L : Grassmann F V k // L.1 ⊓ H = ⊥} *
        ∏ i : Fin k, (Nat.card F ^ k - Nat.card F ^ i.1) =
      ∏ i : Fin k, (Nat.card F ^ Module.finrank F V - Nat.card F ^ (Module.finrank F H + i.1)) := by
  classical
  have : Finite V := Module.finite_of_finite F
  have : Finite (Submodule F V) := Finite.of_injective (fun L : Submodule F V ↦ (L : Set V))
    SetLike.coe_injective
  let proj : DisjointLITuple F V H k → {L : Grassmann F V k // L.1 ⊓ H = ⊥} := fun u ↦
    ⟨⟨Submodule.span F (Set.range u.1), by
      rw [finrank_span_eq_card u.2.1, Fintype.card_fin]⟩, u.2.2⟩
  have hfiber (L : {L : Grassmann F V k // L.1 ⊓ H = ⊥}) :
      Nat.card {u : DisjointLITuple F V H k // proj u = L} =
        ∏ i : Fin k, (Nat.card F ^ k - Nat.card F ^ i.1) := by
    let e : {u : DisjointLITuple F V H k // proj u = L} ≃ DisjointLITuple F L.1.1 ⊥ k :=
      { toFun := fun ⟨u, hu⟩ ↦
          let f : Fin k → L.1.1 := fun i ↦
            ⟨u.1 i, by
              have hL : Submodule.span F (Set.range u.1) = L.1.1 :=
                congrArg (fun x : {M : Grassmann F V k // M.1 ⊓ H = ⊥} ↦ x.1.1) hu
              rw [← hL]; exact Submodule.subset_span ⟨i, rfl⟩⟩
          ⟨f, ⟨(LinearIndependent.of_comp L.1.1.subtype u.2.1), inf_bot_eq _⟩⟩
        invFun := fun v ↦
          let u_fn : Fin k → V := fun i ↦ (v.1 i : V)
          have hli : LinearIndependent F u_fn :=
            v.2.1.map' L.1.1.subtype L.1.1.ker_subtype
          have hspan : Submodule.span F (Set.range u_fn) = L.1.1 := by
            refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
            · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (v.1 i).2)
            · rw [finrank_span_eq_card hli, Fintype.card_fin, L.1.2]
          ⟨⟨u_fn, hli, hspan ▸ L.2⟩, Subtype.ext (Subtype.ext hspan)⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext rfl }
    rw [Nat.card_congr e, card_disjointLITuple (V := L.1.1) ⊥ k, L.1.2, finrank_bot]
    simp only [zero_add]
  have hsigma : DisjointLITuple F V H k ≃
      Σ L : {L : Grassmann F V k // L.1 ⊓ H = ⊥}, {u : DisjointLITuple F V H k // proj u = L} :=
    (Equiv.sigmaFiberEquiv proj).symm
  let : Fintype {L : Grassmann F V k // L.1 ⊓ H = ⊥} := Fintype.ofFinite _
  let (L : {L : Grassmann F V k // L.1 ⊓ H = ⊥}) :
      Fintype {u : DisjointLITuple F V H k // proj u = L} := Fintype.ofFinite _
  rw [← card_disjointLITuple H k, Nat.card_congr hsigma,
    Nat.card_eq_fintype_card (α := Σ L : {L : Grassmann F V k // L.1 ⊓ H = ⊥},
      {u : DisjointLITuple F V H k // proj u = L}),
    Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card]

/-- Exact double-counting formula for `Nat.card (Grassmann F V k)`. -/
theorem card_grassmann_mul_prod (k : ℕ) :
    Nat.card (Grassmann F V k) * ∏ i : Fin k, (Nat.card F ^ k - Nat.card F ^ i.1) =
      ∏ i : Fin k, (Nat.card F ^ Module.finrank F V - Nat.card F ^ i.1) := by
  let e : Grassmann F V k ≃ {L : Grassmann F V k // L.1 ⊓ ⊥ = ⊥} :=
    { toFun := fun L ↦ ⟨L, inf_bot_eq _⟩
      invFun := fun L ↦ L.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e]
  simpa only [finrank_bot, zero_add] using card_grassmann_disjoint_mul_prod (F := F) (V := V) ⊥ k

/-- For any finite field `F`, `2 ≤ Nat.card F`. -/
private theorem two_le_natCard_field : 2 ≤ Nat.card F := by
  let : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

/-- Positivity of the denominator product `∏ i : Fin k, (|F|^k - |F|^i)`. -/
theorem prod_pow_sub_pow_pos (k : ℕ) :
    0 < ∏ i : Fin k, (Nat.card F ^ k - Nat.card F ^ i.1) := by
  refine Finset.prod_pos fun i _ ↦ Nat.sub_pos_of_lt ?_
  exact Nat.pow_lt_pow_right (by have := two_le_natCard_field (F := F); omega) i.2

/-- Exact number of `k`-dimensional complements to an `h`-dimensional subspace `H` when
`finrank F V = h + k`: there are precisely `|F| ^ (h * k)` such complements. -/
theorem card_grassmann_disjoint_eq_pow {H : Submodule F V} {k : ℕ}
    (hdim : Module.finrank F V = Module.finrank F H + k) :
    Nat.card {L : Grassmann F V k // L.1 ⊓ H = ⊥} = Nat.card F ^ (Module.finrank F H * k) := by
  have hmul := card_grassmann_disjoint_mul_prod (F := F) (V := V) H k
  have hrhs :
      ∏ i : Fin k, (Nat.card F ^ Module.finrank F V - Nat.card F ^ (Module.finrank F H + i.1)) =
        Nat.card F ^ (Module.finrank F H * k) *
          ∏ i : Fin k, (Nat.card F ^ k - Nat.card F ^ i.1) := by
    rw [hdim]
    calc ∏ i : Fin k, (Nat.card F ^ (Module.finrank F H + k) -
            Nat.card F ^ (Module.finrank F H + i.1))
        = ∏ i : Fin k, (Nat.card F ^ Module.finrank F H *
            (Nat.card F ^ k - Nat.card F ^ i.1)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [pow_add, pow_add, Nat.mul_sub_left_distrib]
      _ = (∏ _i : Fin k, Nat.card F ^ Module.finrank F H) *
            ∏ i : Fin k, (Nat.card F ^ k - Nat.card F ^ i.1) := Finset.prod_mul_distrib
      _ = Nat.card F ^ (Module.finrank F H * k) *
            ∏ i : Fin k, (Nat.card F ^ k - Nat.card F ^ i.1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [hrhs] at hmul
  exact Nat.eq_of_mul_eq_mul_right (prod_pow_sub_pow_pos (F := F) k) hmul

/-- Lower bound `|F| ^ (k * (n - k)) ≤ Nat.card (Grassmann F V k)` whenever `k ≤ finrank F V`. -/
theorem pow_le_card_grassmann {k : ℕ} (hk : k ≤ Module.finrank F V) :
    Nat.card F ^ (k * (Module.finrank F V - k)) ≤ Nat.card (Grassmann F V k) := by
  have hpos := prod_pow_sub_pow_pos (F := F) k
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [card_grassmann_mul_prod]
  have hq1 : 1 ≤ Nat.card F ^ (Module.finrank F V - k) :=
    Nat.one_le_pow _ _ (by have := two_le_natCard_field (F := F); omega)
  calc Nat.card F ^ (k * (Module.finrank F V - k)) *
        ∏ i : Fin k, (Nat.card F ^ k - Nat.card F ^ i.1)
      = (∏ _i : Fin k, Nat.card F ^ (Module.finrank F V - k)) *
          ∏ i : Fin k, (Nat.card F ^ k - Nat.card F ^ i.1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm k]
    _ = ∏ i : Fin k, (Nat.card F ^ (Module.finrank F V - k) *
          (Nat.card F ^ k - Nat.card F ^ i.1)) := Finset.prod_mul_distrib.symm
    _ ≤ ∏ i : Fin k, (Nat.card F ^ Module.finrank F V - Nat.card F ^ i.1) := by
        refine Finset.prod_le_prod fun i _ ↦ ?_
        rw [Nat.mul_sub_left_distrib, ← pow_add, Nat.sub_add_cancel hk]
        refine Nat.sub_le_sub_left ?_ _
        calc Nat.card F ^ i.1 = 1 * Nat.card F ^ i.1 := (one_mul _).symm
          _ ≤ Nat.card F ^ (Module.finrank F V - k) * Nat.card F ^ i.1 :=
            Nat.mul_le_mul_right _ hq1

/-- Positivity of `Nat.card (Grassmann F V k)` when `k ≤ finrank F V`. -/
theorem card_grassmann_pos {k : ℕ} (hk : k ≤ Module.finrank F V) :
    0 < Nat.card (Grassmann F V k) :=
  lt_of_lt_of_le (Nat.pow_pos (by have := two_le_natCard_field (F := F); omega))
    (pow_le_card_grassmann (F := F) (V := V) hk)

/-- Upper bound `Nat.card (Grassmann F V k) ≤ |F| ^ (k * finrank F V)`. -/
theorem card_grassmann_le_pow (k : ℕ) :
    Nat.card (Grassmann F V k) ≤ Nat.card F ^ (k * Module.finrank F V) := by
  have h1 : 1 ≤ ∏ i : Fin k, (Nat.card F ^ k - Nat.card F ^ i.1) :=
    prod_pow_sub_pow_pos (F := F) k
  calc Nat.card (Grassmann F V k)
      = Nat.card (Grassmann F V k) * 1 := (mul_one _).symm
    _ ≤ Nat.card (Grassmann F V k) * ∏ i : Fin k, (Nat.card F ^ k - Nat.card F ^ i.1) :=
        Nat.mul_le_mul_left _ h1
    _ = ∏ i : Fin k, (Nat.card F ^ Module.finrank F V - Nat.card F ^ i.1) :=
        card_grassmann_mul_prod (F := F) (V := V) k
    _ ≤ ∏ _i : Fin k, Nat.card F ^ Module.finrank F V :=
        Finset.prod_le_prod fun _ _ ↦ Nat.sub_le _ _
    _ = Nat.card F ^ (k * Module.finrank F V) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-- Exact Grassmannian containment ratio for a subspace `W ≤ V` of codimension `s`:
`Nat.card (Grassmann F W ℓ) / Nat.card (Grassmann F V ℓ) ≤ |F| ^ (-s * ℓ)`. -/
theorem card_grassmann_subspace_div_le {W : Submodule F V} {ℓ s : ℕ}
    (hW : Module.finrank F W + s = Module.finrank F V) (hℓ : ℓ ≤ Module.finrank F V) :
    (Nat.card (Grassmann F W ℓ) : ℝ) / (Nat.card (Grassmann F V ℓ) : ℝ) ≤
      (Nat.card F : ℝ)⁻¹ ^ (s * ℓ) := by
  have hq_nat : 2 ≤ Nat.card F := two_le_natCard_field (F := F)
  have hq : (0 : ℝ) < Nat.card F := by exact_mod_cast (by omega : 0 < Nat.card F)
  have hden_pos : (0 : ℝ) < Nat.card (Grassmann F V ℓ) := by
    exact_mod_cast card_grassmann_pos (F := F) (V := V) hℓ
  rw [div_le_iff₀ hden_pos, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have hprod_pos : (0 : ℝ) < ∏ i : Fin ℓ, ((Nat.card F ^ ℓ - Nat.card F ^ i.1 : ℕ) : ℝ) := by
    exact_mod_cast prod_pow_sub_pow_pos (F := F) ℓ
  rw [← mul_le_mul_iff_left₀ hprod_pos]
  have hW_eq : (Nat.card (Grassmann F W ℓ) : ℝ) *
      ∏ i : Fin ℓ, ((Nat.card F ^ ℓ - Nat.card F ^ i.1 : ℕ) : ℝ) =
      ∏ i : Fin ℓ, ((Nat.card F ^ Module.finrank F W - Nat.card F ^ i.1 : ℕ) : ℝ) := by
    exact_mod_cast card_grassmann_mul_prod (F := F) (V := W) ℓ
  have hV_eq : (Nat.card (Grassmann F V ℓ) : ℝ) *
      ∏ i : Fin ℓ, ((Nat.card F ^ ℓ - Nat.card F ^ i.1 : ℕ) : ℝ) =
      ∏ i : Fin ℓ, ((Nat.card F ^ Module.finrank F V - Nat.card F ^ i.1 : ℕ) : ℝ) := by
    exact_mod_cast card_grassmann_mul_prod (F := F) (V := V) ℓ
  calc (Nat.card (Grassmann F W ℓ) : ℝ) * (Nat.card F : ℝ) ^ (s * ℓ) *
        ∏ i : Fin ℓ, ((Nat.card F ^ ℓ - Nat.card F ^ i.1 : ℕ) : ℝ)
      = (Nat.card F : ℝ) ^ (s * ℓ) *
          ((Nat.card (Grassmann F W ℓ) : ℝ) *
            ∏ i : Fin ℓ, ((Nat.card F ^ ℓ - Nat.card F ^ i.1 : ℕ) : ℝ)) := by ring
    _ = (∏ _i : Fin ℓ, (Nat.card F : ℝ) ^ s) *
          ∏ i : Fin ℓ, ((Nat.card F ^ Module.finrank F W - Nat.card F ^ i.1 : ℕ) : ℝ) := by
        rw [hW_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    _ = ∏ i : Fin ℓ, ((Nat.card F : ℝ) ^ s *
          ((Nat.card F ^ Module.finrank F W - Nat.card F ^ i.1 : ℕ) : ℝ)) :=
        Finset.prod_mul_distrib.symm
    _ ≤ ∏ i : Fin ℓ, ((Nat.card F ^ Module.finrank F V - Nat.card F ^ i.1 : ℕ) : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        by_cases hi : i.1 ≤ Module.finrank F W
        · have hle1 : Nat.card F ^ i.1 ≤ Nat.card F ^ Module.finrank F W :=
            Nat.pow_le_pow_right (by omega) hi
          have hle2 : Nat.card F ^ i.1 ≤ Nat.card F ^ Module.finrank F V :=
            Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
          push_cast
          rw [mul_sub, ← pow_add, add_comm s, hW]
          have hpow1 : (1 : ℝ) ≤ (Nat.card F : ℝ) ^ s :=
            one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Nat.card F))
          nlinarith [pow_nonneg hq.le i.1]
        · have hzero : Nat.card F ^ Module.finrank F W - Nat.card F ^ i.1 = 0 :=
            Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right (by omega) (by omega))
          rw [hzero, Nat.cast_zero, mul_zero]
          positivity
    _ = (Nat.card (Grassmann F V ℓ) : ℝ) *
          ∏ i : Fin ℓ, ((Nat.card F ^ ℓ - Nat.card F ^ i.1 : ℕ) : ℝ) := hV_eq.symm

/-- Hyperplane specialization (`s = 1`): at most a `|F| ^ (-ℓ)` fraction of `ℓ`-dimensional
subspaces lie inside a fixed hyperplane `W`. -/
theorem card_grassmann_hyperplane_div_le {W : Submodule F V} {ℓ : ℕ}
    (hW : Module.finrank F W + 1 = Module.finrank F V) (hℓ : ℓ ≤ Module.finrank F V) :
    (Nat.card (Grassmann F W ℓ) : ℝ) / (Nat.card (Grassmann F V ℓ) : ℝ) ≤
      (Nat.card F : ℝ)⁻¹ ^ ℓ := by
  simpa only [one_mul] using card_grassmann_subspace_div_le (F := F) (V := V) hW hℓ

/-- Product lower bound `1 - ∑ i, a i ≤ ∏ i, (1 - a i)` for `a i ∈ [0, 1]`. -/
private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x t)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x t)
    have ht : 1 - ∑ i ∈ t, a i ≤ ∏ i ∈ t, (1 - a i) :=
      ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
    have hsum_nonneg : 0 ≤ ∑ i ∈ t, a i :=
      Finset.sum_nonneg fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    nlinarith

private theorem sum_inv_pow_sub_le_one {q : ℕ} (hq2 : 2 ≤ q) (m : ℕ) :
    ∑ i : Fin m, (q : ℝ)⁻¹ ^ (m - i.1) ≤ 1 := by
  have hgeom : ∑ i : Fin m, (q : ℝ)⁻¹ ^ (m - i.1) =
      ∑ j ∈ Finset.range m, (q : ℝ)⁻¹ ^ (j + 1) :=
    Finset.sum_bij (fun i _ ↦ m - 1 - i.1) (fun i _ ↦ Finset.mem_range.mpr (by omega))
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨m - 1 - j, by rw [Finset.mem_range] at hj; omega⟩,
        Finset.mem_univ _, by dsimp only; rw [Finset.mem_range] at hj; omega⟩)
      (fun i _ ↦ by congr 1; omega)
  rw [hgeom]
  have hq_inv_le : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two (by exact_mod_cast hq2)
  calc ∑ j ∈ Finset.range m, (q : ℝ)⁻¹ ^ (j + 1)
      ≤ ∑ j ∈ Finset.range m, ((2 : ℝ)⁻¹) ^ (j + 1) :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by positivity) hq_inv_le _
    _ = (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range m, ((2 : ℝ)⁻¹) ^ j := by
        simp_rw [pow_succ', ← Finset.mul_sum]
    _ = (2 : ℝ)⁻¹ * ((((2 : ℝ)⁻¹) ^ m - 1) / ((2 : ℝ)⁻¹ - 1)) := by
        rw [geom_sum_eq (by norm_num)]
    _ = 1 - ((2 : ℝ)⁻¹) ^ m := by ring
    _ ≤ 1 := by linarith [pow_nonneg (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) m]

/-- Lower bound on the fraction of `k`-dimensional subspaces disjoint from an `h`-dimensional
subspace `H`: at least `1 - |F| ^ (h + k - n)`. -/
theorem card_grassmann_disjoint_div_ge {H : Submodule F V} {k : ℕ}
    (hk : Module.finrank F H + k ≤ Module.finrank F V) :
    1 - ((Nat.card F : ℝ)⁻¹) ^ (Module.finrank F V - (Module.finrank F H + k)) ≤
      (Nat.card {L : Grassmann F V k // L.1 ⊓ H = ⊥} : ℝ) /
        (Nat.card (Grassmann F V k) : ℝ) := by
  set q : ℕ := Nat.card F
  set n : ℕ := Module.finrank F V
  set h : ℕ := Module.finrank F H
  have hq2 : 2 ≤ q := two_le_natCard_field (F := F)
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hV_pos : (0 : ℝ) < Nat.card (Grassmann F V k) := by
    exact_mod_cast card_grassmann_pos (F := F) (V := V) (by omega)
  have hprod_pos : (0 : ℝ) < ∏ i : Fin k, ((q ^ k - q ^ i.1 : ℕ) : ℝ) := by
    exact_mod_cast prod_pow_sub_pow_pos (F := F) k
  have hratio :
      (Nat.card {L : Grassmann F V k // L.1 ⊓ H = ⊥} : ℝ) / (Nat.card (Grassmann F V k) : ℝ) =
        ∏ i : Fin k, (((q ^ n - q ^ (h + i.1) : ℕ) : ℝ) / ((q ^ n - q ^ i.1 : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib]
    have hnum : (Nat.card {L : Grassmann F V k // L.1 ⊓ H = ⊥} : ℝ) *
        ∏ i : Fin k, ((q ^ k - q ^ i.1 : ℕ) : ℝ) =
        ∏ i : Fin k, ((q ^ n - q ^ (h + i.1) : ℕ) : ℝ) := by
      exact_mod_cast card_grassmann_disjoint_mul_prod (F := F) (V := V) H k
    have hden : (Nat.card (Grassmann F V k) : ℝ) *
        ∏ i : Fin k, ((q ^ k - q ^ i.1 : ℕ) : ℝ) =
        ∏ i : Fin k, ((q ^ n - q ^ i.1 : ℕ) : ℝ) := by
      exact_mod_cast card_grassmann_mul_prod (F := F) (V := V) k
    have hden_prod_pos : (0 : ℝ) < ∏ i : Fin k, ((q ^ n - q ^ i.1 : ℕ) : ℝ) := by
      rw [← hden]; positivity
    rw [div_eq_div_iff hV_pos.ne' hden_prod_pos.ne', ← hnum, ← hden]
    ring
  rw [hratio]
  have hterm (i : Fin k) :
      1 - (q : ℝ)⁻¹ ^ (n - (h + i.1)) ≤
        ((q ^ n - q ^ (h + i.1) : ℕ) : ℝ) / ((q ^ n - q ^ i.1 : ℕ) : ℝ) := by
    have hle1 : q ^ (h + i.1) ≤ q ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have hle2 : q ^ i.1 < q ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [Nat.cast_sub hle1, Nat.cast_sub hle2.le]
    push_cast
    have hd : (0 : ℝ) < (q : ℝ) ^ n - (q : ℝ) ^ i.1 := by
      have : (q : ℝ) ^ i.1 < (q : ℝ) ^ n := by exact_mod_cast hle2
      linarith
    rw [le_div_iff₀ hd]
    have hpow_eq : (q : ℝ)⁻¹ ^ (n - (h + i.1)) * (q : ℝ) ^ n = (q : ℝ) ^ (h + i.1) := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (pow_pos hq _).ne', ← pow_add,
        Nat.add_sub_of_le (by omega)]
    have hle_qi : (q : ℝ)⁻¹ ^ (n - (h + i.1)) * (q : ℝ) ^ i.1 ≤ (q : ℝ) ^ i.1 :=
      mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1.le))
    nlinarith
  have hprod_ge :
      1 - ∑ i : Fin k, (q : ℝ)⁻¹ ^ (n - (h + i.1)) ≤
        ∏ i : Fin k, (((q ^ n - q ^ (h + i.1) : ℕ) : ℝ) / ((q ^ n - q ^ i.1 : ℕ) : ℝ)) := by
    calc 1 - ∑ i : Fin k, (q : ℝ)⁻¹ ^ (n - (h + i.1))
        ≤ ∏ i : Fin k, (1 - (q : ℝ)⁻¹ ^ (n - (h + i.1))) :=
          one_sub_sum_le_prod_one_sub Finset.univ _
            (fun _ _ ↦ by positivity)
            (fun i _ ↦ pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1.le))
      _ ≤ ∏ i : Fin k, (((q ^ n - q ^ (h + i.1) : ℕ) : ℝ) / ((q ^ n - q ^ i.1 : ℕ) : ℝ)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr
            (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1.le)))
            (fun i _ ↦ hterm i)
  have hsum_le :
      ∑ i : Fin k, (q : ℝ)⁻¹ ^ (n - (h + i.1)) ≤ (q : ℝ)⁻¹ ^ (n - (h + k)) := by
    set d := n - (h + k)
    have hrew (i : Fin k) :
        (q : ℝ)⁻¹ ^ (n - (h + i.1)) = (q : ℝ)⁻¹ ^ d * (q : ℝ)⁻¹ ^ (k - i.1) := by
      rw [← pow_add]; congr 1; omega
    simp_rw [hrew, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity) (sum_inv_pow_sub_le_one hq2 k)
  linarith

/-- Lower bound on the containment ratio `Nat.card (Grassmann F W ℓ) / Nat.card (Grassmann F V ℓ)`
for a subspace `W ≤ V` of codimension `s`: at least `|F| ^ (-s * ℓ) * (1 - |F| ^ (s + ℓ - n))`. -/
theorem card_grassmann_subspace_div_ge {W : Submodule F V} {ℓ s : ℕ}
    (hW : Module.finrank F W + s = Module.finrank F V) (hℓ : s + ℓ ≤ Module.finrank F V) :
    (Nat.card F : ℝ)⁻¹ ^ (s * ℓ) *
        (1 - (Nat.card F : ℝ)⁻¹ ^ (Module.finrank F V - (s + ℓ))) ≤
      (Nat.card (Grassmann F W ℓ) : ℝ) / (Nat.card (Grassmann F V ℓ) : ℝ) := by
  set q : ℕ := Nat.card F
  set n : ℕ := Module.finrank F V
  have hq2 : 2 ≤ q := two_le_natCard_field (F := F)
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hV_pos : (0 : ℝ) < Nat.card (Grassmann F V ℓ) := by
    exact_mod_cast card_grassmann_pos (F := F) (V := V) (by omega)
  have hratio :
      (Nat.card (Grassmann F W ℓ) : ℝ) / (Nat.card (Grassmann F V ℓ) : ℝ) =
        ∏ i : Fin ℓ,
          (((q ^ Module.finrank F W - q ^ i.1 : ℕ) : ℝ) / ((q ^ n - q ^ i.1 : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib]
    have hnum : (Nat.card (Grassmann F W ℓ) : ℝ) *
        ∏ i : Fin ℓ, ((q ^ ℓ - q ^ i.1 : ℕ) : ℝ) =
        ∏ i : Fin ℓ, ((q ^ Module.finrank F W - q ^ i.1 : ℕ) : ℝ) := by
      exact_mod_cast card_grassmann_mul_prod (F := F) (V := W) ℓ
    have hden : (Nat.card (Grassmann F V ℓ) : ℝ) *
        ∏ i : Fin ℓ, ((q ^ ℓ - q ^ i.1 : ℕ) : ℝ) =
        ∏ i : Fin ℓ, ((q ^ n - q ^ i.1 : ℕ) : ℝ) := by
      exact_mod_cast card_grassmann_mul_prod (F := F) (V := V) ℓ
    have hprod_pos : (0 : ℝ) < ∏ i : Fin ℓ, ((q ^ ℓ - q ^ i.1 : ℕ) : ℝ) := by
      exact_mod_cast prod_pow_sub_pow_pos (F := F) ℓ
    have hden_prod_pos : (0 : ℝ) < ∏ i : Fin ℓ, ((q ^ n - q ^ i.1 : ℕ) : ℝ) := by
      rw [← hden]; positivity
    rw [div_eq_div_iff hV_pos.ne' hden_prod_pos.ne', ← hnum, ← hden]
    ring
  rw [hratio]
  have hterm (i : Fin ℓ) :
      (q : ℝ)⁻¹ ^ s * (1 - (q : ℝ)⁻¹ ^ (n - (s + i.1))) ≤
        ((q ^ Module.finrank F W - q ^ i.1 : ℕ) : ℝ) / ((q ^ n - q ^ i.1 : ℕ) : ℝ) := by
    have hle1 : q ^ i.1 ≤ q ^ Module.finrank F W := Nat.pow_le_pow_right (by omega) (by omega)
    have hle2 : q ^ i.1 < q ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [Nat.cast_sub hle1, Nat.cast_sub hle2.le]
    push_cast
    have hd : (0 : ℝ) < (q : ℝ) ^ n - (q : ℝ) ^ i.1 := by
      have : (q : ℝ) ^ i.1 < (q : ℝ) ^ n := by exact_mod_cast hle2
      linarith
    rw [le_div_iff₀ hd]
    have h1 : (q : ℝ)⁻¹ ^ s * (q : ℝ) ^ n = (q : ℝ) ^ Module.finrank F W := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (pow_pos hq s).ne', ← pow_add, hW]
    have h2 : (q : ℝ)⁻¹ ^ s * (q : ℝ)⁻¹ ^ (n - (s + i.1)) * (q : ℝ) ^ n = (q : ℝ) ^ i.1 := by
      rw [← pow_add, inv_pow, ← div_eq_inv_mul, div_eq_iff (pow_pos hq _).ne', ← pow_add]
      congr 1; omega
    have hnonneg : 0 ≤ (q : ℝ)⁻¹ ^ s * (1 - (q : ℝ)⁻¹ ^ (n - (s + i.1))) * (q : ℝ) ^ i.1 :=
      mul_nonneg (mul_nonneg (by positivity)
        (sub_nonneg.mpr (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1.le))))
        (by positivity)
    calc (q : ℝ)⁻¹ ^ s * (1 - (q : ℝ)⁻¹ ^ (n - (s + i.1))) * ((q : ℝ) ^ n - (q : ℝ) ^ i.1)
        ≤ (q : ℝ)⁻¹ ^ s * (1 - (q : ℝ)⁻¹ ^ (n - (s + i.1))) * (q : ℝ) ^ n := by linarith
      _ = (q : ℝ)⁻¹ ^ s * (q : ℝ) ^ n -
            (q : ℝ)⁻¹ ^ s * (q : ℝ)⁻¹ ^ (n - (s + i.1)) * (q : ℝ) ^ n := by ring
      _ = (q : ℝ) ^ Module.finrank F W - (q : ℝ) ^ i.1 := by rw [h1, h2]
  have hprod_ge :
      (q : ℝ)⁻¹ ^ (s * ℓ) * ∏ i : Fin ℓ, (1 - (q : ℝ)⁻¹ ^ (n - (s + i.1))) ≤
        ∏ i : Fin ℓ,
          (((q ^ Module.finrank F W - q ^ i.1 : ℕ) : ℝ) / ((q ^ n - q ^ i.1 : ℕ) : ℝ)) := by
    calc (q : ℝ)⁻¹ ^ (s * ℓ) * ∏ i : Fin ℓ, (1 - (q : ℝ)⁻¹ ^ (n - (s + i.1)))
        = (∏ _i : Fin ℓ, (q : ℝ)⁻¹ ^ s) * ∏ i : Fin ℓ, (1 - (q : ℝ)⁻¹ ^ (n - (s + i.1))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      _ = ∏ i : Fin ℓ, ((q : ℝ)⁻¹ ^ s * (1 - (q : ℝ)⁻¹ ^ (n - (s + i.1)))) :=
          Finset.prod_mul_distrib.symm
      _ ≤ ∏ i : Fin ℓ, (((q ^ Module.finrank F W - q ^ i.1 : ℕ) : ℝ) /
            ((q ^ n - q ^ i.1 : ℕ) : ℝ)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (by positivity)
            (sub_nonneg.mpr (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1.le))))
            (fun i _ ↦ hterm i)
  have hsum_le :
      ∑ i : Fin ℓ, (q : ℝ)⁻¹ ^ (n - (s + i.1)) ≤ (q : ℝ)⁻¹ ^ (n - (s + ℓ)) := by
    set d := n - (s + ℓ)
    have hrew (i : Fin ℓ) :
        (q : ℝ)⁻¹ ^ (n - (s + i.1)) = (q : ℝ)⁻¹ ^ d * (q : ℝ)⁻¹ ^ (ℓ - i.1) := by
      rw [← pow_add]; congr 1; omega
    simp_rw [hrew, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity) (sum_inv_pow_sub_le_one hq2 ℓ)
  have hone := one_sub_sum_le_prod_one_sub Finset.univ
    (fun i : Fin ℓ ↦ (q : ℝ)⁻¹ ^ (n - (s + i.1)))
    (fun _ _ ↦ by positivity)
    (fun _ _ ↦ pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1.le))
  exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hprod_ge

/-- Inside a `(2 * ℓ - b)`-dimensional vector space `R` over a finite field `F`, for any fixed
`ℓ`-dimensional subspace `L ≤ R`, the fraction of `ℓ`-dimensional subspaces `L' ≤ R` whose
intersection `L ⊓ L'` has dimension exactly `b` is at least `1 - |F| ^ (-b)`. -/
theorem card_grassmann_inter_dim_div_ge {b ℓ : ℕ} (hbℓ : b ≤ ℓ)
    (hdim : Module.finrank F V = 2 * ℓ - b) (L : Grassmann F V ℓ) :
    1 - (Nat.card F : ℝ)⁻¹ ^ b ≤
      (Nat.card {L' : Grassmann F V ℓ // Module.finrank F ↥(L.1 ⊓ L'.1) = b} : ℝ) /
        (Nat.card (Grassmann F V ℓ) : ℝ) := by
  classical
  have : Finite V := Module.finite_of_finite F
  have : Finite (Submodule F V) := Finite.of_injective (fun M : Submodule F V ↦ (M : Set V))
    SetLike.coe_injective
  set q : ℕ := Nat.card F
  have hq2 : 2 ≤ q := two_le_natCard_field (F := F)
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  let proj : {L' : Grassmann F V ℓ // Module.finrank F ↥(L.1 ⊓ L'.1) = b} →
      Grassmann F L.1 b := fun L' ↦
    ⟨(L.1 ⊓ L'.1.1).comap L.1.subtype, by
      rw [(Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq, L'.2]⟩
  have hfiber (B : Grassmann F L.1 b) :
      Nat.card {L' : {L' : Grassmann F V ℓ // Module.finrank F ↥(L.1 ⊓ L'.1) = b} // proj L' = B} =
        q ^ ((ℓ - b) * (ℓ - b)) := by
    let Bv : Submodule F V := B.1.map L.1.subtype
    have hBv_le : Bv ≤ L.1 := Submodule.map_subtype_le L.1 B.1
    have hBv_dim : Module.finrank F Bv = b := by
      rw [(Submodule.equivMapOfInjective L.1.subtype L.1.injective_subtype B.1).symm.finrank_eq,
        B.2]
    let Hq : Submodule F (V ⧸ Bv) := L.1.map Bv.mkQ
    have hHq_dim : Module.finrank F Hq = ℓ - b := by
      rw [finrank_map_mkQ hBv_le, L.2, hBv_dim]
    have hQ_dim : Module.finrank F (V ⧸ Bv) = Module.finrank F Hq + (ℓ - b) := by
      have hr := Submodule.finrank_quotient_add_finrank Bv
      rw [hdim, hBv_dim] at hr
      omega
    let e : {L' : {L' : Grassmann F V ℓ // Module.finrank F ↥(L.1 ⊓ L'.1) = b} // proj L' = B} ≃
        {K : Grassmann F (V ⧸ Bv) (ℓ - b) // K.1 ⊓ Hq = ⊥} :=
      { toFun := fun ⟨⟨L', hL'⟩, hproj⟩ ↦
          have hinf : L.1 ⊓ L'.1 = Bv := by
            have hsub : (L.1 ⊓ L'.1).comap L.1.subtype = B.1 := congrArg Subtype.val hproj
            change L.1 ⊓ L'.1 = B.1.map L.1.subtype
            rw [← hsub, Submodule.map_comap_subtype, inf_eq_right.mpr inf_le_left]
          have hBv_L' : Bv ≤ L'.1 := hinf ▸ inf_le_right
          ⟨⟨L'.1.map Bv.mkQ, by rw [finrank_map_mkQ hBv_L', L'.2, hBv_dim]⟩, by
            refine le_antisymm ?_ bot_le
            intro y ⟨hy1, hy2⟩
            obtain ⟨x, hxL', rfl⟩ := Submodule.mem_map.mp hy1
            obtain ⟨z, hzL, hxz⟩ := Submodule.mem_map.mp hy2
            have hdiff : x - z ∈ Bv := by
              rw [← Submodule.Quotient.mk_eq_zero Bv]
              change Bv.mkQ (x - z) = 0
              rw [map_sub, sub_eq_zero]; exact hxz.symm
            have hxL : x ∈ L.1 := by
              have := L.1.add_mem (hBv_le hdiff) hzL
              rwa [sub_add_cancel] at this
            have hxBv : x ∈ Bv := hinf ▸ ⟨hxL, hxL'⟩
            simp only [Submodule.mem_bot]
            exact (Submodule.Quotient.mk_eq_zero Bv).mpr hxBv⟩
        invFun := fun ⟨K, hK⟩ ↦
          let L' : Grassmann F V ℓ :=
            ⟨K.1.comap Bv.mkQ, by rw [finrank_comap_mkQ, K.2, hBv_dim]; omega⟩
          have hinf : L.1 ⊓ L'.1 = Bv := by
            refine le_antisymm ?_ (le_inf hBv_le (Submodule.le_comap_mkQ Bv K.1))
            intro x ⟨hxL, hxL'⟩
            have hq_mem : Bv.mkQ x ∈ K.1 ⊓ Hq := ⟨hxL', Submodule.mem_map_of_mem hxL⟩
            rw [hK, Submodule.mem_bot] at hq_mem
            exact (Submodule.Quotient.mk_eq_zero Bv).mp hq_mem
          ⟨⟨L', by rw [hinf, hBv_dim]⟩, Subtype.ext <| by
            change (L.1 ⊓ L'.1).comap L.1.subtype = B.1
            rw [hinf]
            exact Submodule.comap_map_eq_of_injective L.1.injective_subtype B.1⟩
        left_inv := fun ⟨⟨L', hL'⟩, hproj⟩ ↦ Subtype.ext <| Subtype.ext <| Subtype.ext <| by
          have hinf : L.1 ⊓ L'.1 = Bv := by
            have hsub : (L.1 ⊓ L'.1).comap L.1.subtype = B.1 := congrArg Subtype.val hproj
            change L.1 ⊓ L'.1 = B.1.map L.1.subtype
            rw [← hsub, Submodule.map_comap_subtype, inf_eq_right.mpr inf_le_left]
          change (L'.1.map Bv.mkQ).comap Bv.mkQ = L'.1
          rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr (hinf ▸ inf_le_right)]
        right_inv := fun ⟨K, _⟩ ↦ Subtype.ext <| Subtype.ext <| by
          change (K.1.comap Bv.mkQ).map Bv.mkQ = K.1
          exact Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective Bv) K.1 }
    rw [Nat.card_congr e, card_grassmann_disjoint_eq_pow hQ_dim, hHq_dim]
  have hcount :
      Nat.card {L' : Grassmann F V ℓ // Module.finrank F ↥(L.1 ⊓ L'.1) = b} =
        Nat.card (Grassmann F L.1 b) * q ^ ((ℓ - b) * (ℓ - b)) := by
    have : Finite (Submodule F L.1) := Finite.of_injective (fun M : Submodule F L.1 ↦ (M : Set L.1))
      SetLike.coe_injective
    let : Fintype (Grassmann F L.1 b) := Fintype.ofFinite _
    let (B : Grassmann F L.1 b) :
        Fintype {L' : {L' : Grassmann F V ℓ // Module.finrank F ↥(L.1 ⊓ L'.1) = b} // proj L' =
          B} :=
      Fintype.ofFinite _
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv proj).symm, Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
  rw [hcount]
  have hV_pos : (0 : ℝ) < Nat.card (Grassmann F V ℓ) := by
    exact_mod_cast card_grassmann_pos (F := F) (V := V) (by omega)
  have hprod_b : (Nat.card (Grassmann F L.1 b) : ℝ) *
      ∏ i : Fin b, ((q ^ b - q ^ i.1 : ℕ) : ℝ) =
      ∏ i : Fin b, ((q ^ ℓ - q ^ i.1 : ℕ) : ℝ) := by
    have := card_grassmann_mul_prod (F := F) (V := L.1) b
    rw [L.2] at this
    exact_mod_cast this
  have hprod_V : (Nat.card (Grassmann F V ℓ) : ℝ) *
      ∏ i : Fin ℓ, ((q ^ ℓ - q ^ i.1 : ℕ) : ℝ) =
      ∏ i : Fin ℓ, ((q ^ (2 * ℓ - b) - q ^ i.1 : ℕ) : ℝ) := by
    have := card_grassmann_mul_prod (F := F) (V := V) ℓ
    rw [hdim] at this
    exact_mod_cast this
  have hfactor (m k : ℕ) (hkm : k ≤ m) :
      ∏ i : Fin k, ((q ^ m - q ^ i.1 : ℕ) : ℝ) =
        (q : ℝ) ^ (∑ i : Fin k, i.1) * ∏ j : Fin k, ((q : ℝ) ^ (m - j.1) - 1) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hle : q ^ i.1 ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.cast_sub hle]
    push_cast
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (by omega)]
  set k := ℓ - b
  have hIcc (m d : ℕ) (hdm : d ≤ m) :
      ∏ j : Fin d, ((q : ℝ) ^ (m - j.1) - 1) =
        ∏ r ∈ Finset.Icc (m - d + 1) m, ((q : ℝ) ^ r - 1) :=
    Finset.prod_bij (fun j _ ↦ m - j.1) (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun r hr ↦ ⟨⟨m - r, by rw [Finset.mem_Icc] at hr; omega⟩, Finset.mem_univ _,
        by dsimp only; rw [Finset.mem_Icc] at hr; omega⟩)
      (fun _ _ ↦ rfl)
  have hratio_exact :
      ((Nat.card (Grassmann F L.1 b) * q ^ (k * k) : ℕ) : ℝ) /
        (Nat.card (Grassmann F V ℓ) : ℝ) =
      ∏ j : Fin k, (((q : ℝ) ^ (b + j.1 + 1) - 1) * (q : ℝ) ^ k /
        ((q : ℝ) ^ (ℓ + j.1 + 1) - 1)) := by
    have hPb := hprod_b; have hPV := hprod_V
    rw [hfactor b b le_rfl, hfactor ℓ b hbℓ] at hPb
    rw [hfactor ℓ ℓ le_rfl, hfactor (2 * ℓ - b) ℓ (by omega)] at hPV
    have hqb : (0 : ℝ) < (q : ℝ) ^ (∑ i : Fin b, i.1) := by positivity
    have hqℓ : (0 : ℝ) < (q : ℝ) ^ (∑ i : Fin ℓ, i.1) := by positivity
    have hGr_b : (Nat.card (Grassmann F L.1 b) : ℝ) * ∏ r ∈ Finset.Icc 1 b, ((q : ℝ) ^ r - 1) =
        ∏ r ∈ Finset.Icc (ℓ - b + 1) ℓ, ((q : ℝ) ^ r - 1) := by
      have := mul_left_cancel₀ hqb.ne' (by linarith :
        (q : ℝ) ^ (∑ i : Fin b, i.1) * ((Nat.card (Grassmann F L.1 b) : ℝ) *
          ∏ j : Fin b, ((q : ℝ) ^ (b - j.1) - 1)) =
        (q : ℝ) ^ (∑ i : Fin b, i.1) * ∏ j : Fin b, ((q : ℝ) ^ (ℓ - j.1) - 1))
      rwa [hIcc b b le_rfl, hIcc ℓ b hbℓ, Nat.sub_self, zero_add] at this
    have hGr_V : (Nat.card (Grassmann F V ℓ) : ℝ) * ∏ r ∈ Finset.Icc 1 ℓ, ((q : ℝ) ^ r - 1) =
        ∏ r ∈ Finset.Icc (ℓ - b + 1) (2 * ℓ - b), ((q : ℝ) ^ r - 1) := by
      have := mul_left_cancel₀ hqℓ.ne' (by linarith :
        (q : ℝ) ^ (∑ i : Fin ℓ, i.1) * ((Nat.card (Grassmann F V ℓ) : ℝ) *
          ∏ j : Fin ℓ, ((q : ℝ) ^ (ℓ - j.1) - 1)) =
        (q : ℝ) ^ (∑ i : Fin ℓ, i.1) * ∏ j : Fin ℓ, ((q : ℝ) ^ (2 * ℓ - b - j.1) - 1))
      have hsub : 2 * ℓ - b - ℓ = ℓ - b := by omega
      rwa [hIcc ℓ ℓ le_rfl, hIcc (2 * ℓ - b) ℓ (by omega), Nat.sub_self, zero_add, hsub] at this
    have hsplit (a c d : ℕ) (hac : a ≤ c + 1) (hcd : c ≤ d) :
        ∏ r ∈ Finset.Icc a d, ((q : ℝ) ^ r - 1) =
        (∏ r ∈ Finset.Icc a c, ((q : ℝ) ^ r - 1)) *
        (∏ r ∈ Finset.Icc (c + 1) d, ((q : ℝ) ^ r - 1)) := by
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
      congr 1; ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hP (m : ℕ) : ∏ j : Fin k, ((q : ℝ) ^ (m + j.1 + 1) - 1) =
        ∏ r ∈ Finset.Icc (m + 1) (m + k), ((q : ℝ) ^ r - 1) :=
      Finset.prod_bij (fun j _ ↦ m + j.1 + 1) (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun r hr ↦ ⟨⟨r - m - 1, by rw [Finset.mem_Icc] at hr; omega⟩, Finset.mem_univ _,
          by dsimp only; rw [Finset.mem_Icc] at hr; omega⟩)
        (fun _ _ ↦ rfl)
    have hP1 : ∏ j : Fin k, ((q : ℝ) ^ (b + j.1 + 1) - 1) =
        ∏ r ∈ Finset.Icc (b + 1) ℓ, ((q : ℝ) ^ r - 1) := by
      simpa only [show b + k = ℓ by omega] using hP b
    have hP2 : ∏ j : Fin k, ((q : ℝ) ^ (ℓ + j.1 + 1) - 1) =
        ∏ r ∈ Finset.Icc (ℓ + 1) (2 * ℓ - b), ((q : ℝ) ^ r - 1) := by
      simpa only [show ℓ + k = 2 * ℓ - b by omega] using hP ℓ
    have hP2_pos : (0 : ℝ) < ∏ r ∈ Finset.Icc (ℓ + 1) (2 * ℓ - b), ((q : ℝ) ^ r - 1) :=
      Finset.prod_pos fun r hr ↦ sub_pos.mpr (one_lt_pow₀ hq1 (by rw [Finset.mem_Icc] at hr; omega))
    have hP0_pos : (0 : ℝ) < ∏ r ∈ Finset.Icc 1 b, ((q : ℝ) ^ r - 1) :=
      Finset.prod_pos fun r hr ↦ sub_pos.mpr (one_lt_pow₀ hq1 (by rw [Finset.mem_Icc] at hr; omega))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, hP1, hP2, div_eq_div_iff hV_pos.ne' hP2_pos.ne']
    rw [hsplit 1 b ℓ (by omega) hbℓ, hsplit (ℓ - b +
      1) ℓ (2 * ℓ - b) (by omega) (by omega)] at hGr_V
    push_cast
    have hkey : (Nat.card (Grassmann F L.1 b) : ℝ) *
        (∏ r ∈ Finset.Icc (ℓ + 1) (2 * ℓ - b), ((q : ℝ) ^ r - 1)) *
        (∏ r ∈ Finset.Icc 1 b, ((q : ℝ) ^ r - 1)) =
        (Nat.card (Grassmann F V ℓ) : ℝ) *
        (∏ r ∈ Finset.Icc (b + 1) ℓ, ((q : ℝ) ^ r - 1)) *
        (∏ r ∈ Finset.Icc 1 b, ((q : ℝ) ^ r - 1)) := by
      have h1 : (Nat.card (Grassmann F L.1 b) : ℝ) * (∏ r ∈ Finset.Icc 1 b, ((q : ℝ) ^ r - 1)) *
          (∏ r ∈ Finset.Icc (ℓ + 1) (2 * ℓ - b), ((q : ℝ) ^ r - 1)) =
          (Nat.card (Grassmann F V ℓ) : ℝ) * ((∏ r ∈ Finset.Icc 1 b, ((q : ℝ) ^ r - 1)) *
            (∏ r ∈ Finset.Icc (b + 1) ℓ, ((q : ℝ) ^ r - 1))) := by
        rw [hGr_b, ← hGr_V]
      linarith
    have := congrArg (· * (q : ℝ) ^ (k * k)) (mul_right_cancel₀ hP0_pos.ne' hkey)
    linarith
  rw [hratio_exact]
  have hterm (j : Fin k) :
      1 - (q : ℝ)⁻¹ ^ (b + j.1 + 1) ≤
        ((q : ℝ) ^ (b + j.1 + 1) - 1) * (q : ℝ) ^ k / ((q : ℝ) ^ (ℓ + j.1 + 1) - 1) := by
    have hd : (0 : ℝ) < (q : ℝ) ^ (ℓ + j.1 + 1) - 1 :=
      sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
    rw [le_div_iff₀ hd]
    have hmul1 : (q : ℝ) ^ (b + j.1 + 1) * (q : ℝ) ^ k = (q : ℝ) ^ (ℓ + j.1 + 1) := by
      rw [← pow_add]; congr 1; omega
    have hmul2 : (q : ℝ)⁻¹ ^ (b + j.1 + 1) * (q : ℝ) ^ (ℓ + j.1 + 1) = (q : ℝ) ^ k := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (pow_pos hq _).ne', ← pow_add]
      congr 1; omega
    have hnonneg : 0 ≤ (1 - (q : ℝ)⁻¹ ^ (b + j.1 + 1)) :=
      sub_nonneg.mpr (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1.le))
    nlinarith
  have hprod_ge :
      1 - ∑ j : Fin k, (q : ℝ)⁻¹ ^ (b + j.1 + 1) ≤
        ∏ j : Fin k, (((q : ℝ) ^ (b + j.1 + 1) - 1) * (q : ℝ) ^ k /
          ((q : ℝ) ^ (ℓ + j.1 + 1) - 1)) := by
    calc 1 - ∑ j : Fin k, (q : ℝ)⁻¹ ^ (b + j.1 + 1)
        ≤ ∏ j : Fin k, (1 - (q : ℝ)⁻¹ ^ (b + j.1 + 1)) :=
          one_sub_sum_le_prod_one_sub Finset.univ _
            (fun _ _ ↦ by positivity)
            (fun _ _ ↦ pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1.le))
      _ ≤ ∏ j : Fin k, (((q : ℝ) ^ (b + j.1 + 1) - 1) * (q : ℝ) ^ k /
            ((q : ℝ) ^ (ℓ + j.1 + 1) - 1)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr
            (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1.le)))
            (fun j _ ↦ hterm j)
  have hsum_le : ∑ j : Fin k, (q : ℝ)⁻¹ ^ (b + j.1 + 1) ≤ (q : ℝ)⁻¹ ^ b := by
    have hrew (j : Fin k) :
        (q : ℝ)⁻¹ ^ (b + j.1 + 1) = (q : ℝ)⁻¹ ^ b * (q : ℝ)⁻¹ ^ (j.1 + 1) := by
      rw [← pow_add, add_assoc]
    simp_rw [hrew, ← Finset.mul_sum]
    refine mul_le_of_le_one_right (by positivity) ?_
    have hq_inv_le : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ zero_lt_two (by exact_mod_cast hq2)
    calc ∑ j : Fin k, (q : ℝ)⁻¹ ^ (j.1 + 1)
        = ∑ j ∈ Finset.range k, (q : ℝ)⁻¹ ^ (j + 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ (q : ℝ)⁻¹ ^ (j + 1))]
      _ ≤ ∑ j ∈ Finset.range k, ((2 : ℝ)⁻¹) ^ (j + 1) :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by positivity) hq_inv_le _
      _ = (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range k, ((2 : ℝ)⁻¹) ^ j := by
          simp_rw [pow_succ', ← Finset.mul_sum]
      _ = (2 : ℝ)⁻¹ * ((((2 : ℝ)⁻¹) ^ k - 1) / ((2 : ℝ)⁻¹ - 1)) := by
          rw [geom_sum_eq (by norm_num)]
      _ = 1 - ((2 : ℝ)⁻¹) ^ k := by ring
      _ ≤ 1 := by linarith [pow_nonneg (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) k]
  linarith

end GrassmannCounting

section SubspaceSunflower

variable {F : Type*} [Field F] [Fintype F]

/-- **Sunflower Lemma for Linear Subspaces**: let `Y` be a finite collection of `r`-dimensional
subspaces (`r ≥ 1`) of a finite-dimensional vector space `V` over a finite field `F` with
`q = |F|`. If `(m * q ^ r) ^ r ≤ Y.card`, then `Y` contains `m` subspaces forming a linear
sunflower. -/
theorem exists_subspaceSunflower :
    ∀ {r : ℕ}, 1 ≤ r →
      ∀ {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (Y : Finset (Submodule F V)) (m : ℕ),
        (∀ A ∈ Y, Module.finrank F A = r) →
        (m * Fintype.card F ^ r) ^ r ≤ Y.card →
        ∃ S ⊆ Y, S.card = m ∧ IsSubspaceSunflower S := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r' ih =>
    intro _ V _ _ _ Y m hdim hcard
    classical
    by_cases hm : m ≤ 1
    · rcases Nat.eq_zero_or_pos m with rfl | hm1
      · exact ⟨∅, Finset.empty_subset Y, rfl, ⟨⊥, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩⟩
      · have hm_eq : m = 1 := by omega
        subst hm_eq
        have hYne : Y.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hcard)
        obtain ⟨A, hA⟩ := hYne
        exact ⟨{A}, Finset.singleton_subset_iff.mpr hA, Finset.card_singleton A,
          ⟨⊥, fun B hB C hC hne ↦ by
            rw [Finset.mem_singleton] at hB hC
            exact absurd (hB.trans hC.symm) hne⟩⟩
    push Not at hm
    rcases Nat.eq_zero_or_pos r' with rfl | hr'
    · -- Base case `r = 1`: any two distinct 1-dimensional subspaces intersect in `⊥`.
      have hm_le : m ≤ Y.card := by
        have hq : 1 ≤ Fintype.card F := Fintype.card_pos
        have : m ≤ (m * Fintype.card F ^ 1) ^ 1 := by
          rw [pow_one, pow_one]
          exact Nat.le_mul_of_pos_right m hq
        exact this.trans hcard
      obtain ⟨S, hSY, hScard⟩ := Finset.exists_subset_card_eq hm_le
      refine ⟨S, hSY, hScard, ⟨⊥, fun A hA B hB hne ↦ ?_⟩⟩
      have hAdim : Module.finrank F A = 1 := hdim A (hSY hA)
      have hBdim : Module.finrank F B = 1 := hdim B (hSY hB)
      have hle : Module.finrank F ↥(A ⊓ B) ≤ 1 :=
        (Submodule.finrank_mono (inf_le_left : A ⊓ B ≤ A)).trans_eq hAdim
      have hlt : Module.finrank F ↥(A ⊓ B) < 1 := by
        by_contra hge
        have heq1 : Module.finrank F ↥(A ⊓ B) = 1 := by omega
        have h1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left : A ⊓ B ≤
          A) (heq1.trans hAdim.symm)
        have h2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right : A ⊓ B ≤
          B) (heq1.trans hBdim.symm)
        exact hne (h1.symm.trans h2)
      exact Submodule.finrank_eq_zero.mp (by omega)
    · -- Inductive step `r = r' + 1 ≥ 2`.
      set r := r' + 1
      set q := Fintype.card F
      have hq2 : 2 ≤ q := Fintype.one_lt_card
      have : Finite V := Module.finite_of_finite F
      let : Fintype V := Fintype.ofFinite V
      -- Choose a maximal pairwise-disjoint subfamily `Z ⊆ Y`.
      let Disj := Y.powerset.filter fun Z ↦
        ∀ A ∈ Z, ∀ B ∈ Z, A ≠ B → A ⊓ B = ⊥
      have hDisj_ne : Disj.Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset Y),
          fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩⟩
      obtain ⟨Z, hZmem, hZmax⟩ := Finset.exists_max_image Disj Finset.card hDisj_ne
      obtain ⟨hZY_pow, hZdisj⟩ := Finset.mem_filter.mp hZmem
      have hZY : Z ⊆ Y := Finset.mem_powerset.mp hZY_pow
      by_cases hZm : m ≤ Z.card
      · obtain ⟨S, hSZ, hScard⟩ := Finset.exists_subset_card_eq hZm
        exact ⟨S, hSZ.trans hZY, hScard,
          ⟨⊥, fun A hA B hB hne ↦ hZdisj A (hSZ hA) B (hSZ hB) hne⟩⟩
      push Not at hZm
      -- Every `A ∈ Y \ Z` meets some nonzero vector in `S = ⋃_{B ∈ Z} (B \ {0})`.
      let S : Finset V := Z.biUnion fun B ↦ Finset.univ.filter fun x : V ↦ x ∈ B ∧ x ≠ 0
      have hZ_card_pos : 0 < Z.card := by
        by_contra h0
        have hZempty : Z = ∅ := Finset.card_eq_zero.mp (by omega)
        have hYne : Y.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hcard)
        obtain ⟨A, hA⟩ := hYne
        have hA_in : {A} ∈ Disj := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hA),
           fun B hB C hC hne ↦ by
             rw [Finset.mem_singleton] at hB hC; exact absurd (hB.trans hC.symm) hne⟩
        have := hZmax {A} hA_in
        rw [hZempty, Finset.card_empty, Finset.card_singleton] at this
        omega
      have hS_le : S.card ≤ Z.card * (q ^ r - 1) := by
        calc S.card
            ≤ ∑ B ∈ Z, (Finset.univ.filter fun x : V ↦ x ∈ B ∧ x ≠ 0).card :=
              Finset.card_biUnion_le
          _ = ∑ _B ∈ Z, (q ^ r - 1) := by
              refine Finset.sum_congr rfl fun B hB ↦ ?_
              have hcardB : (Finset.univ.filter fun x : V ↦ x ∈ B).card = q ^ r := by
                have h1 : (Finset.univ.filter fun x : V ↦ x ∈ B).card = Fintype.card B :=
                  (Fintype.card_subtype _).symm
                rw [h1, Module.card_eq_pow_finrank (K := F) (V := B), hdim B (hZY hB)]
              have h0in : (0 : V) ∈ Finset.univ.filter fun x : V ↦ x ∈ B :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ 0, B.zero_mem⟩
              have herase : (Finset.univ.filter fun x : V ↦ x ∈ B ∧ x ≠ 0) =
                  (Finset.univ.filter fun x : V ↦ x ∈ B).erase 0 := by
                ext x; simp [and_comm]
              rw [herase, Finset.card_erase_of_mem h0in, hcardB]
          _ = Z.card * (q ^ r - 1) := by rw [Finset.sum_const, smul_eq_mul]
      have hcover (A : Submodule F V) (hA : A ∈ Y \ Z) : ∃ x ∈ S, x ∈ A := by
        obtain ⟨hAY, hAZ⟩ := Finset.mem_sdiff.mp hA
        by_contra hno
        push Not at hno
        have hdisj_ins : insert A Z ∈ Disj := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset hAY hZY), ?_⟩
          intro B hB C hC hne
          rcases Finset.mem_insert.mp hB with rfl | hBZ <;>
            rcases Finset.mem_insert.mp hC with rfl | hCZ
          · exact absurd rfl hne
          · refine le_antisymm ?_ bot_le
            intro x ⟨hxA, hxC⟩
            by_contra hx0
            exact hno x (Finset.mem_biUnion.mpr ⟨C, hCZ, Finset.mem_filter.mpr
              ⟨Finset.mem_univ x, hxC, hx0⟩⟩) hxA
          · refine le_antisymm ?_ bot_le
            intro x ⟨hxB, hxA⟩
            by_contra hx0
            exact hno x (Finset.mem_biUnion.mpr ⟨B, hBZ, Finset.mem_filter.mpr
              ⟨Finset.mem_univ x, hxB, hx0⟩⟩) hxA
          · exact hZdisj B hBZ C hCZ hne
        have hle := hZmax (insert A Z) hdisj_ins
        rw [Finset.card_insert_of_notMem hAZ] at hle
        omega
      -- Pigeonhole over `x ∈ S`.
      have hsum_ge : (Y \ Z).card ≤ ∑ x ∈ S, (Y.filter fun A ↦ x ∈ A).card := by
        calc (Y \ Z).card
            = ∑ A ∈ Y \ Z, 1 := by simp
          _ ≤ ∑ A ∈ Y \ Z, (S.filter fun x ↦ x ∈ A).card := by
              refine Finset.sum_le_sum fun A hA ↦ Finset.card_pos.mpr ?_
              obtain ⟨x, hxS, hxA⟩ := hcover A hA
              exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hxA⟩⟩
          _ = ∑ x ∈ S, ((Y \ Z).filter fun A ↦ x ∈ A).card := by
              simp_rw [Finset.card_filter]
              exact Finset.sum_comm
          _ ≤ ∑ x ∈ S, (Y.filter fun A ↦ x ∈ A).card :=
              Finset.sum_le_sum fun x _ ↦ Finset.card_le_card
                (Finset.filter_subset_filter _ Finset.sdiff_subset)
      have hS_ne : S.Nonempty := by
        obtain ⟨B, hB⟩ := Finset.card_pos.mp hZ_card_pos
        have hBne : B ≠ ⊥ := fun h ↦ by
          have := hdim B (hZY hB); rw [h, finrank_bot] at this; omega
        obtain ⟨x, hxB, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBne
        exact ⟨x, Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, hxB, hx0⟩⟩⟩
      obtain ⟨x, hxS, hxmax⟩ :=
        Finset.exists_max_image S (fun x ↦ (Y.filter fun A ↦ x ∈ A).card) hS_ne
      have hx0 : x ≠ 0 := by
        obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hxS
        exact (Finset.mem_filter.mp hmem).2.2
      have hmul_bound : (Y \ Z).card ≤ S.card * (Y.filter fun A ↦ x ∈ A).card := by
        calc (Y \ Z).card
            ≤ ∑ y ∈ S, (Y.filter fun A ↦ y ∈ A).card := hsum_ge
          _ ≤ ∑ _y ∈ S, (Y.filter fun A ↦ x ∈ A).card := Finset.sum_le_sum fun y hy ↦ hxmax y hy
          _ = S.card * (Y.filter fun A ↦ x ∈ A).card := by rw [Finset.sum_const, smul_eq_mul]
      -- Arithmetic check: `(m * q ^ r') ^ r' ≤ (Y.filter (x ∈ ·)).card`.
      have hx_count : (m * q ^ r') ^ r' ≤ (Y.filter fun A ↦ x ∈ A).card := by
        have hS_lt : S.card < (m - 1) * q ^ r := by
          calc S.card ≤ Z.card * (q ^ r - 1) := hS_le
            _ ≤ (m - 1) * (q ^ r - 1) := Nat.mul_le_mul_right _ (by omega)
            _ < (m - 1) * q ^ r := Nat.mul_lt_mul_of_pos_left
                (Nat.sub_lt (Nat.pow_pos (by omega)) zero_lt_one) (by omega)
        have hdiff_ge : (m * q ^ r) ^ r - (m - 1) ≤ (Y \ Z).card := by
          rw [Finset.card_sdiff_of_subset hZY]
          omega
        have hpow_step : (m - 1) * q ^ r * (m * q ^ r') ^ r' + (m - 1) ≤ (m * q ^ r) ^ r := by
          have h1 : (m * q ^ r') ^ r' = m ^ r' * q ^ (r' * r') := by rw [mul_pow, ← pow_mul]
          have h2 : (m * q ^ r) ^ r = m ^ r * q ^ (r * r) := by rw [mul_pow, ← pow_mul]
          rw [h1, h2]
          have hq_exp : r' * r' + r + r' = r * r := by
            have : r = r' + 1 := rfl
            nlinarith
          have hq_split : q ^ (r * r) = q ^ r' * q ^ (r' * r' + r) := by
            rw [← pow_add, add_comm, hq_exp]
          have h2_le_qr' : 2 ≤ q ^ r' :=
            hq2.trans (Nat.le_self_pow (by omega) q)
          have hm_pow : m - 1 ≤ m ^ r :=
            (Nat.sub_le m 1).trans (Nat.le_self_pow (by omega) m)
          have hterm1 : (m - 1) * q ^ r * (m ^ r' * q ^ (r' * r')) ≤
              m ^ r * q ^ (r' * r' + r) := by
            have hq_mul : q ^ r * q ^ (r' * r') = q ^ (r' * r' + r) := by
              rw [← pow_add, add_comm]
            have hmul : (m - 1) * m ^ r' ≤ m ^ r := by
              rw [show m ^ r = m * m ^ r' from pow_succ' m r']
              exact Nat.mul_le_mul_right _ (Nat.sub_le m 1)
            calc (m - 1) * q ^ r * (m ^ r' * q ^ (r' * r'))
                = (m - 1) * m ^ r' * (q ^ r * q ^ (r' * r')) := by ring
              _ = (m - 1) * m ^ r' * q ^ (r' * r' + r) := by rw [hq_mul]
              _ ≤ m ^ r * q ^ (r' * r' + r) := Nat.mul_le_mul_right _ hmul
          have hterm2 : m - 1 ≤ m ^ r * q ^ (r' * r' + r) := by
            calc m - 1 ≤ m ^ r := hm_pow
              _ = m ^ r * 1 := (mul_one _).symm
              _ ≤ m ^ r * q ^ (r' * r' + r) :=
                Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
          calc (m - 1) * q ^ r * (m ^ r' * q ^ (r' * r')) + (m - 1)
              ≤ m ^ r * q ^ (r' * r' + r) + m ^ r * q ^ (r' * r' + r) :=
                Nat.add_le_add hterm1 hterm2
            _ = 2 * (m ^ r * q ^ (r' * r' + r)) := by ring
            _ ≤ q ^ r' * (m ^ r * q ^ (r' * r' + r)) := Nat.mul_le_mul_right _ h2_le_qr'
            _ = m ^ r * (q ^ r' * q ^ (r' * r' + r)) := by ring
            _ = m ^ r * q ^ (r * r) := by rw [← hq_split]
        by_contra hlt
        push Not at hlt
        have hpos_rhs : 0 < (m * q ^ r') ^ r' := by positivity
        have hlt_prod : S.card * (Y.filter fun A ↦ x ∈ A).card <
            (m - 1) * q ^ r * (m * q ^ r') ^ r' :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ hlt.le) (Nat.mul_lt_mul_of_pos_right hS_lt hpos_rhs)
        omega
      -- Pass to the quotient `V ⧸ (F ∙ x)`.
      let Q : Submodule F V := F ∙ x
      have hQdim : Module.finrank F Q = 1 := finrank_span_singleton hx0
      let Yx : Finset (Submodule F V) := Y.filter fun A ↦ x ∈ A
      let Y' : Finset (Submodule F (V ⧸ Q)) := Yx.image fun A ↦ A.map Q.mkQ
      have hinj : Set.InjOn (fun A : Submodule F V ↦ A.map Q.mkQ) (Yx : Set (Submodule F V)) := by
        intro A hA B hB hab
        have hQA : Q ≤ A :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hA).2)
        have hQB : Q ≤ B :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hB).2)
        have := congrArg (Submodule.comap Q.mkQ) hab
        simpa only [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hQA,
          sup_eq_left.mpr hQB] using this
      have hY'_card : Y'.card = Yx.card := Finset.card_image_of_injOn hinj
      have hY'_dim : ∀ A' ∈ Y', Module.finrank F A' = r' := by
        intro A' hA'
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
        have hQA : Q ≤ A :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hA).2)
        rw [finrank_map_mkQ hQA, hdim A (Finset.mem_filter.mp hA).1, hQdim]
        omega
      obtain ⟨S', hS'Y', hS'card, ⟨K', hK'⟩⟩ :=
        ih hr' Y' m hY'_dim (hY'_card ▸ hx_count)
      let S_res : Finset (Submodule F V) := S'.image (Submodule.comap Q.mkQ)
      have hinj_comap : Function.Injective (Submodule.comap Q.mkQ) :=
        fun A B h ↦ by
          have := congrArg (Submodule.map Q.mkQ) h
          simpa only [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective Q)] using this
      refine ⟨S_res, ?_, ?_, ⟨K'.comap Q.mkQ, ?_⟩⟩
      · intro A hA
        obtain ⟨A', hA'S', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B, hBYx, hBA'⟩ := Finset.mem_image.mp (hS'Y' hA'S')
        have hQB : Q ≤ B :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hBYx).2)
        have hEq : A'.comap Q.mkQ = B := by
          rw [← hBA', Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hQB]
        rw [hEq]
        exact (Finset.mem_filter.mp hBYx).1
      · rw [Finset.card_image_of_injective S' hinj_comap, hS'card]
      · intro A hA B hB hne
        obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
        have hne' : A' ≠ B' := fun h ↦ hne (congrArg _ h)
        rw [← Submodule.comap_inf, hK' A' hA' B' hB' hne']

omit [Fintype F] in
private theorem finrank_dualAnnihilator_add_finrank {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (U : Submodule F E) :
    Module.finrank F U.dualAnnihilator + Module.finrank F U = Module.finrank F E := by
  have hq := Submodule.finrank_quotient_add_finrank U.dualAnnihilator
  rw [(Subspace.quotAnnihilatorEquiv U).finrank_eq, Subspace.dual_finrank_eq,
    Subspace.dual_finrank_eq] at hq
  omega

/-- **Dual Codimension-`r` Sunflower Theorem**: let `WList` be a finite collection of
codimension-`r` subspaces (`r ≥ 1`) of a finite-dimensional vector space `V` over a finite field
`F`. If `2 ≤ m` and `(m * |F| ^ r) ^ r ≤ WList.card`, then there exist a subspace `W ≤ V` of
codimension `r - s < r` (`1 ≤ s ≤ r`) and a subfamily `S ⊆ WList` of size `m` such that every
`Wᵢ ∈ S` is contained in `W` and for all distinct `Wᵢ, Wⱼ ∈ S`, `Wᵢ ⊓ Wⱼ` has codimension
`2 * s` in `W`. -/
theorem exists_codimSunflower {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m)
    (WList : Finset (Submodule F V))
    (hcodim : ∀ W ∈ WList, Module.finrank F W + r = Module.finrank F V)
    (hcard : (m * Fintype.card F ^ r) ^ r ≤ WList.card) :
    ∃ (W : Submodule F V) (s : ℕ) (S : Finset (Submodule F V)),
      1 ≤ s ∧ s ≤ r ∧
      Module.finrank F W + (r - s) = Module.finrank F V ∧
      S ⊆ WList ∧ S.card = m ∧
      (∀ U ∈ S, U ≤ W) ∧
      (∀ U₁ ∈ S, ∀ U₂ ∈ S, U₁ ≠ U₂ → Module.finrank F ↥(U₁ ⊓ U₂) + 2 * s = Module.finrank F W) := by
  classical
  let Y : Finset (Submodule F (Module.Dual F V)) := WList.image Submodule.dualAnnihilator
  have hinj : Function.Injective (Submodule.dualAnnihilator : Submodule F V → _) :=
    fun _ _ h ↦ Subspace.dualAnnihilator_inj.mp h
  have hYcard : Y.card = WList.card := Finset.card_image_of_injective WList hinj
  have hYdim : ∀ A ∈ Y, Module.finrank F A = r := by
    intro A hA
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hA
    have := finrank_dualAnnihilator_add_finrank (F := F) U; have := hcodim U hU; omega
  obtain ⟨SY, hSY_sub, hSY_card, ⟨K, hK⟩⟩ :=
    exists_subspaceSunflower (F := F) hr Y m hYdim (hYcard ▸ hcard)
  let W : Submodule F V := K.dualCoannihilator
  obtain ⟨A₁, hA₁, A₂, hA₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < SY.card)
  have hK_eq : A₁ ⊓ A₂ = K := hK A₁ hA₁ A₂ hA₂ hne12
  have hK_le : ∀ A ∈ SY, K ≤ A := fun A hA ↦ by
    by_cases hA1 : A = A₁
    · exact hA1 ▸ hK_eq ▸ inf_le_left
    · exact (hK A hA A₁ hA₁ hA1) ▸ inf_le_left
  have hK_dim_lt : Module.finrank F K < r := by
    have hA1dim := hYdim A₁ (hSY_sub hA₁)
    have hA2dim := hYdim A₂ (hSY_sub hA₂)
    have hle : Module.finrank F K ≤ r :=
      (Submodule.finrank_mono (hK_eq ▸ inf_le_left : K ≤ A₁)).trans_eq hA1dim
    by_contra hge
    have heq : Module.finrank F K = r := by omega
    exact hne12
      ((Submodule.eq_of_le_of_finrank_eq (hK_eq ▸ inf_le_left : K ≤ A₁)
          (heq.trans hA1dim.symm)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq (hK_eq ▸ inf_le_right : K ≤ A₂)
          (heq.trans hA2dim.symm)))
  have hW_ann : W.dualAnnihilator = K := Subspace.dualCoannihilator_dualAnnihilator_eq
  let S : Finset (Submodule F V) := SY.image Submodule.dualCoannihilator
  have hS_sub : S ⊆ WList := by
    intro U hU
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.mp (hSY_sub hA)
    rwa [Subspace.dualAnnihilator_dualCoannihilator_eq]
  have hinj_co : Set.InjOn Submodule.dualCoannihilator
      (SY : Set (Submodule F (Module.Dual F V))) := by
    intro A hA B hB hab
    obtain ⟨U₁, _, rfl⟩ := Finset.mem_image.mp (hSY_sub hA)
    obtain ⟨U₂, _, rfl⟩ := Finset.mem_image.mp (hSY_sub hB)
    rw [Subspace.dualAnnihilator_dualCoannihilator_eq,
      Subspace.dualAnnihilator_dualCoannihilator_eq] at hab
    rw [hab]
  set s := r - Module.finrank F K
  refine ⟨W, s, S, by omega, by omega, ?_, hS_sub, ?_, ?_, ?_⟩
  · have := finrank_dualAnnihilator_add_finrank (F := F) W; rw [hW_ann] at this; omega
  · rw [Finset.card_image_of_injOn hinj_co, hSY_card]
  · intro U hU
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨U₀, _, rfl⟩ := Finset.mem_image.mp (hSY_sub hA)
    rw [Subspace.dualAnnihilator_dualCoannihilator_eq,
      ← Subspace.dualAnnihilator_le_dualAnnihilator_iff, hW_ann]
    exact hK_le U₀.dualAnnihilator hA
  · intro U₁ hU₁ U₂ hU₂ hne
    obtain ⟨A₁', hA₁', rfl⟩ := Finset.mem_image.mp hU₁
    obtain ⟨A₂', hA₂', rfl⟩ := Finset.mem_image.mp hU₂
    obtain ⟨V₁, hV₁, rfl⟩ := Finset.mem_image.mp (hSY_sub hA₁')
    obtain ⟨V₂, hV₂, rfl⟩ := Finset.mem_image.mp (hSY_sub hA₂')
    rw [Subspace.dualAnnihilator_dualCoannihilator_eq,
      Subspace.dualAnnihilator_dualCoannihilator_eq] at hne ⊢
    have hneA : V₁.dualAnnihilator ≠ V₂.dualAnnihilator :=
      fun h ↦ hne (Subspace.dualAnnihilator_inj.mp h)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq V₁.dualAnnihilator V₂.dualAnnihilator
    rw [hK _ hA₁' _ hA₂' hneA, hYdim _ (hSY_sub hA₁'), hYdim _ (hSY_sub hA₂')] at hmod
    have h1 := finrank_dualAnnihilator_add_finrank (F := F) (V₁ ⊓ V₂)
    have h2 := finrank_dualAnnihilator_add_finrank (F := F) W
    rw [Subspace.dualAnnihilator_inf_eq V₁ V₂] at h1
    rw [hW_ann] at h2
    omega

end SubspaceSunflower

end CslibFrontier.Grassmannian
