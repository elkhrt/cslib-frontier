/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Rado's Theorem and Matroid Augmentation for Finite-Dimensional Subspaces

This module formalizes Rado's transversal condition and the matroid exchange/augmentation
property for families of finite-dimensional subspaces `W : ι → Submodule K E` over a
division ring `K`:

* `CslibFrontier.IsSubspaceCoverable`: predicate asserting that a finite index set `A`
  admits a linearly independent transversal `v a ∈ W a`.
* `CslibFrontier.IsSubspaceCoverable.mono`: downward closure under subset inclusion.
* `CslibFrontier.IsSubspaceCoverable.rado_necessary`: necessity of the rank condition
  `T.card ≤ Module.finrank K (T.sup W)` for all `T ⊆ A`.
* `CslibFrontier.isSubspaceCoverable_iff_rado`: full equivalence between existence of a
  linearly independent transversal and Rado's rank condition for subspace families.
* `CslibFrontier.IsSubspaceCoverable.augment`: matroid augmentation property for
  subspace-coverable finite sets.
-/

public section

namespace CslibFrontier

section SubspaceTransversal

variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]

/-- A finite subset `A` is subspace-coverable with respect to `W : ι → Submodule K E` if we can
pick one vector from each `W a` so that the resulting family is linearly independent. -/
@[expose] def IsSubspaceCoverable {ι : Type*} (A : Finset ι) (W : ι → Submodule K E) : Prop :=
  ∃ v : A → E, (∀ a : A, v a ∈ W a.1) ∧ LinearIndependent K v

theorem IsSubspaceCoverable.mono {ι : Type*} {A B : Finset ι} {W : ι → Submodule K E}
    (hAB : A ⊆ B) (hB : IsSubspaceCoverable B W) : IsSubspaceCoverable A W := by
  obtain ⟨v, hv_mem, hv_ind⟩ := hB
  refine ⟨fun a => v ⟨a.1, hAB a.2⟩, fun a => hv_mem ⟨a.1, hAB a.2⟩, ?_⟩
  exact hv_ind.comp (fun a : A => (⟨a.1, hAB a.2⟩ : B)) fun _ _ h =>
    Subtype.ext (congrArg (Subtype.val : B → ι) h)

theorem IsSubspaceCoverable.rado_necessary {ι : Type*} {A : Finset ι}
    {W : ι → Submodule K E} [FiniteDimensional K E] (h : IsSubspaceCoverable A W) :
    ∀ T ⊆ A, T.card ≤ Module.finrank K ↥(T.sup W) := by
  intro T hTA
  obtain ⟨v, hv_mem, hv_ind⟩ := h.mono hTA
  have hle : Submodule.span K (Set.range v) ≤ T.sup W := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact Finset.le_sup (f := W) t.2 (hv_mem t)
  calc T.card = Fintype.card T := (Fintype.card_coe T).symm
    _ = Module.finrank K (Submodule.span K (Set.range v)) := by
      simpa using (finrank_span_eq_card hv_ind).symm
    _ ≤ Module.finrank K ↥(T.sup W) := Submodule.finrank_mono hle

private theorem finrank_congr {S T : Submodule K E} (h : S = T) :
    Module.finrank K ↥S = Module.finrank K ↥T := by
  subst h; rfl

private theorem finrank_sup_le_sum {ι : Type*} (T : Finset ι)
    (W : ι → Submodule K E) [FiniteDimensional K E] :
    Module.finrank K ↥(T.sup W) ≤ ∑ t ∈ T, Module.finrank K (W t) := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W a) (s.sup W)
    omega

private theorem isSubspaceCoverable_of_le_one {ι : Type*}
    {A : Finset ι} {W : ι → Submodule K E} [FiniteDimensional K E]
    (hrado : ∀ T ⊆ A, T.card ≤ Module.finrank K ↥(T.sup W))
    (hle1 : ∀ a ∈ A, Module.finrank K (W a) ≤ 1) :
    IsSubspaceCoverable A W := by
  classical
  have hex : ∀ a : A, ∃ x : E, x ∈ W a.1 ∧ x ≠ 0 := by
    intro a
    have hpos : 0 < Module.finrank K (W a.1) := by
      have h1 := hrado {a.1} (Finset.singleton_subset_iff.2 a.2)
      rw [Finset.card_singleton, Finset.sup_singleton] at h1
      omega
    have hne : W a.1 ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hpos; omega
    exact Submodule.exists_mem_ne_zero_of_ne_bot hne
  choose v hv_mem hv_ne using hex
  refine ⟨v, hv_mem, ?_⟩
  rw [linearIndependent_iff']
  intro s g hrel a ha
  by_contra hga
  let sA : Finset ι := s.image Subtype.val
  let S' : Submodule K E := (sA.erase a.1).sup W
  have hva_in : v a ∈ S' := by
    have hsum := congrArg ((g a)⁻¹ • ·) hrel
    rw [smul_zero, Finset.smul_sum] at hsum
    have ha_eq : v a = - ∑ b ∈ s.erase a, ((g a)⁻¹ * g b) • v b := by
      rw [← Finset.add_sum_erase s (fun b => (g a)⁻¹ • (g b • v b)) ha] at hsum
      rw [smul_smul, inv_mul_cancel₀ hga, one_smul] at hsum
      have := eq_neg_of_add_eq_zero_left hsum
      simpa [smul_smul] using this
    rw [ha_eq]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun b hb => ?_)
    refine Submodule.smul_mem _ _ ?_
    have hbmem : b.1 ∈ sA.erase a.1 := Finset.mem_erase.2
      ⟨fun heq => (Finset.mem_erase.1 hb).1 (Subtype.ext heq),
        Finset.mem_image.2 ⟨b, (Finset.mem_erase.1 hb).2, rfl⟩⟩
    exact Finset.le_sup (f := W) hbmem (hv_mem b)
  have hWa_le : W a.1 ≤ S' := by
    have hspan_eq : Submodule.span K {v a} = W a.1 := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.2 (Set.singleton_subset_iff.2 (hv_mem a))) ?_
      rw [finrank_span_singleton (hv_ne a)]
      have h1 := hle1 a.1 a.2
      have h2 := hrado {a.1} (Finset.singleton_subset_iff.2 a.2)
      rw [Finset.card_singleton, Finset.sup_singleton] at h2
      omega
    rw [← hspan_eq, Submodule.span_le, Set.singleton_subset_iff]
    exact hva_in
  have hsA_sub : sA ⊆ A := Finset.image_subset_iff.2 fun b _ => b.2
  have hr : sA.card ≤ Module.finrank K ↥(sA.sup W) := hrado sA hsA_sub
  have ha_in_sA : a.1 ∈ sA := Finset.mem_image.2 ⟨a, ha, rfl⟩
  have hsup_eq : sA.sup W = S' := by
    refine le_antisymm ?_ (Finset.sup_mono (Finset.erase_subset _ _))
    rw [Finset.sup_le_iff]
    intro t ht
    by_cases hta : t = a.1
    · subst hta; exact hWa_le
    · exact Finset.le_sup (Finset.mem_erase.2 ⟨hta, ht⟩)
  have hle_sum : Module.finrank K S' ≤ (sA.erase a.1).card := by
    refine (finrank_sup_le_sum (sA.erase a.1) W).trans ?_
    calc ∑ t ∈ sA.erase a.1, Module.finrank K (W t)
        ≤ ∑ _ ∈ sA.erase a.1, 1 := Finset.sum_le_sum fun t ht =>
          hle1 t (hsA_sub (Finset.mem_erase.1 ht).2)
      _ = (sA.erase a.1).card := by simp
  have hlt : (sA.erase a.1).card < sA.card := Finset.card_erase_lt_of_mem ha_in_sA
  rw [hsup_eq] at hr
  omega

private theorem isSubspaceCoverable_aux {ι : Type*} [FiniteDimensional K E]
    (A : Finset ι) :
    ∀ (N : ℕ) (W : ι → Submodule K E),
      (∑ a ∈ A, Module.finrank K (W a)) = N →
      (∀ T ⊆ A, T.card ≤ Module.finrank K ↥(T.sup W)) →
      IsSubspaceCoverable A W := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro W hN hrado
    by_cases hle1 : ∀ a ∈ A, Module.finrank K (W a) ≤ 1
    · exact isSubspaceCoverable_of_le_one hrado hle1
    · push Not at hle1
      obtain ⟨a₀, ha₀, hgt1⟩ := hle1
      let B := Module.finBasis K (W a₀)
      have hBpos : 0 < Module.finrank K (W a₀) := by omega
      let i0 : Fin (Module.finrank K (W a₀)) := ⟨0, hBpos⟩
      let U₁ : Submodule K E := Submodule.span K {((B i0 : W a₀) : E)}
      let U₂ : Submodule K E :=
        Submodule.span K ((fun i => ((B i : W a₀) : E)) '' {i | i ≠ i0})
      have hU₁_le : U₁ ≤ W a₀ := by
        rw [Submodule.span_le, Set.singleton_subset_iff]
        exact (B i0).2
      have hU₂_le : U₂ ≤ W a₀ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, _, rfl⟩
        exact (B i).2
      have hU_sup : U₁ ⊔ U₂ = W a₀ := by
        refine le_antisymm (sup_le hU₁_le hU₂_le) ?_
        intro x hx
        have hx' : (⟨x, hx⟩ : W a₀) ∈ Submodule.span K (Set.range B) := by
          rw [B.span_eq]; trivial
        have hmap := Submodule.mem_map_of_mem (f := (W a₀).subtype) hx'
        rw [Submodule.map_span, ← Set.range_comp] at hmap
        refine Submodule.span_le.2 ?_ hmap
        rintro _ ⟨i, rfl⟩
        by_cases hi : i = i0
        · subst hi
          exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩)
      have hU₁_rank : Module.finrank K U₁ = 1 :=
        finrank_span_singleton (by simpa using B.ne_zero i0)
      have hU₂_rank_lt : Module.finrank K U₂ < Module.finrank K (W a₀) := by
        refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hU₂_le ?_)
        intro heq
        have hmem : ((B i0 : W a₀) : E) ∈ U₂ := by rw [heq]; exact (B i0).2
        have hb : B i0 ∈ Submodule.span K (B '' {i | i ≠ i0}) := by
          have hm : ((W a₀).subtype) (B i0) ∈
              (Submodule.span K (B '' {i | i ≠ i0})).map (W a₀).subtype := by
            rw [Submodule.map_span, Set.image_image]
            exact hmem
          rcases hm with ⟨y, hy, hy_eq⟩
          rwa [← Subtype.ext hy_eq]
        exact B.linearIndependent.notMem_span_image (by simp) hb
      let W₁ := Function.update W a₀ U₁
      let W₂ := Function.update W a₀ U₂
      have hN₁ : ∑ a ∈ A, Module.finrank K (W₁ a) < N := by
        rw [← hN]
        have heq₁ := Finset.add_sum_erase A (fun a => Module.finrank K (W₁ a)) ha₀
        have heq := Finset.add_sum_erase A (fun a => Module.finrank K (W a)) ha₀
        have hrest : ∑ a ∈ A.erase a₀, Module.finrank K (W₁ a) =
            ∑ a ∈ A.erase a₀, Module.finrank K (W a) := Finset.sum_congr rfl fun a ha =>
          finrank_congr (Function.update_of_ne (Finset.mem_erase.1 ha).1 U₁ W)
        have ha₀1 : Module.finrank K ↥(W₁ a₀) = 1 :=
          (finrank_congr (Function.update_self a₀ U₁ W)).trans hU₁_rank
        omega
      have hN₂ : ∑ a ∈ A, Module.finrank K (W₂ a) < N := by
        rw [← hN]
        have heq₂ := Finset.add_sum_erase A (fun a => Module.finrank K (W₂ a)) ha₀
        have heq := Finset.add_sum_erase A (fun a => Module.finrank K (W a)) ha₀
        have hrest : ∑ a ∈ A.erase a₀, Module.finrank K (W₂ a) =
            ∑ a ∈ A.erase a₀, Module.finrank K (W a) := Finset.sum_congr rfl fun a ha =>
          finrank_congr (Function.update_of_ne (Finset.mem_erase.1 ha).1 U₂ W)
        have ha₀2 : Module.finrank K ↥(W₂ a₀) = Module.finrank K ↥U₂ :=
          finrank_congr (Function.update_self a₀ U₂ W)
        omega
      have lift₁ : IsSubspaceCoverable A W₁ → IsSubspaceCoverable A W := fun ⟨v, hvm, hvi⟩ =>
        ⟨v, fun a => by
          have := hvm a
          dsimp only [W₁] at this
          by_cases ha : a.1 = a₀
          · rw [ha] at this ⊢
            rw [Function.update_self] at this
            exact hU₁_le this
          · rwa [Function.update_of_ne ha] at this, hvi⟩
      have lift₂ : IsSubspaceCoverable A W₂ → IsSubspaceCoverable A W := fun ⟨v, hvm, hvi⟩ =>
        ⟨v, fun a => by
          have := hvm a
          dsimp only [W₂] at this
          by_cases ha : a.1 = a₀
          · rw [ha] at this ⊢
            rw [Function.update_self] at this
            exact hU₂_le this
          · rwa [Function.update_of_ne ha] at this, hvi⟩
      by_cases hr₁ : ∀ T ⊆ A, T.card ≤ Module.finrank K ↥(T.sup W₁)
      · exact lift₁ (ih _ hN₁ W₁ rfl hr₁)
      · by_cases hr₂ : ∀ T ⊆ A, T.card ≤ Module.finrank K ↥(T.sup W₂)
        · exact lift₂ (ih _ hN₂ W₂ rfl hr₂)
        · push Not at hr₁ hr₂
          obtain ⟨T₁, hT₁A, hT₁lt⟩ := hr₁
          obtain ⟨T₂, hT₂A, hT₂lt⟩ := hr₂
          have haT₁ : a₀ ∈ T₁ := by
            by_contra hnot
            have hT₁eq : T₁.sup W₁ = T₁.sup W := Finset.sup_congr rfl fun t ht => by
              dsimp only [W₁]
              exact Function.update_of_ne (by rintro rfl; exact hnot ht) _ _
            have := hrado T₁ hT₁A
            rw [hT₁eq] at hT₁lt
            omega
          have haT₂ : a₀ ∈ T₂ := by
            by_contra hnot
            have hT₂eq : T₂.sup W₂ = T₂.sup W := Finset.sup_congr rfl fun t ht => by
              dsimp only [W₂]
              exact Function.update_of_ne (by rintro rfl; exact hnot ht) _ _
            have := hrado T₂ hT₂A
            rw [hT₂eq] at hT₂lt
            omega
          let T₁' := T₁.erase a₀
          let T₂' := T₂.erase a₀
          let S₁ : Submodule K E := T₁'.sup W
          let S₂ : Submodule K E := T₂'.sup W
          have hS₁_eq : T₁.sup W₁ = U₁ ⊔ S₁ := by
            have hsplit : T₁ = insert a₀ T₁' := (Finset.insert_erase haT₁).symm
            conv_lhs => rw [hsplit, Finset.sup_insert]
            dsimp only [W₁]
            rw [Function.update_self]
            congr 1
            exact Finset.sup_congr rfl fun t ht =>
              Function.update_of_ne (Finset.mem_erase.1 ht).1 _ _
          have hS₂_eq : T₂.sup W₂ = U₂ ⊔ S₂ := by
            have hsplit : T₂ = insert a₀ T₂' := (Finset.insert_erase haT₂).symm
            conv_lhs => rw [hsplit, Finset.sup_insert]
            dsimp only [W₂]
            rw [Function.update_self]
            congr 1
            exact Finset.sup_congr rfl fun t ht =>
              Function.update_of_ne (Finset.mem_erase.1 ht).1 _ _
          have hrT₁' := hrado T₁' ((Finset.erase_subset _ _).trans hT₁A)
          have hrT₂' := hrado T₂' ((Finset.erase_subset _ _).trans hT₂A)
          have hcard₁ : T₁.card = T₁'.card + 1 := (Finset.card_erase_add_one haT₁).symm
          have hcard₂ : T₂.card = T₂'.card + 1 := (Finset.card_erase_add_one haT₂).symm
          have hfin₁ : Module.finrank K ↥(U₁ ⊔ S₁) = Module.finrank K S₁ := by
            have h1 := Submodule.finrank_mono (le_sup_right : S₁ ≤ U₁ ⊔ S₁)
            dsimp only [S₁] at hrT₁' h1 hS₁_eq ⊢
            rw [hS₁_eq] at hT₁lt
            omega
          have hfin₂ : Module.finrank K ↥(U₂ ⊔ S₂) = Module.finrank K S₂ := by
            have h2 := Submodule.finrank_mono (le_sup_right : S₂ ≤ U₂ ⊔ S₂)
            dsimp only [S₂] at hrT₂' h2 hS₂_eq ⊢
            rw [hS₂_eq] at hT₂lt
            omega
          have hU₁_le_S₁ : U₁ ≤ S₁ := by
            have hsup : U₁ ⊔ S₁ = S₁ :=
              (Submodule.eq_of_le_of_finrank_eq le_sup_right hfin₁.symm).symm
            exact hsup ▸ le_sup_left
          have hU₂_le_S₂ : U₂ ≤ S₂ := by
            have hsup : U₂ ⊔ S₂ = S₂ :=
              (Submodule.eq_of_le_of_finrank_eq le_sup_right hfin₂.symm).symm
            exact hsup ▸ le_sup_left
          have hWa₀_le : W a₀ ≤ S₁ ⊔ S₂ := by
            rw [← hU_sup]
            exact sup_le (hU₁_le_S₁.trans le_sup_left) (hU₂_le_S₂.trans le_sup_right)
          have hS₁₂_eq : (T₁ ∪ T₂).sup W = S₁ ⊔ S₂ := by
            refine le_antisymm ?_ ?_
            · rw [Finset.sup_le_iff]
              intro t ht
              by_cases hta : t = a₀
              · subst hta; exact hWa₀_le
              · rcases Finset.mem_union.1 ht with h | h
                · exact le_sup_of_le_left (Finset.le_sup (Finset.mem_erase.2 ⟨hta, h⟩))
                · exact le_sup_of_le_right (Finset.le_sup (Finset.mem_erase.2 ⟨hta, h⟩))
            · rw [sup_le_iff, Finset.sup_le_iff, Finset.sup_le_iff]
              exact ⟨fun t ht => Finset.le_sup (Finset.mem_union_left _ (Finset.mem_erase.1 ht).2),
                fun t ht => Finset.le_sup (Finset.mem_union_right _ (Finset.mem_erase.1 ht).2)⟩
          have hinf : T₁' ∩ T₂' ⊆ A :=
            (Finset.inter_subset_left.trans (Finset.erase_subset _ _)).trans hT₁A
          have hinf_le : (T₁' ∩ T₂').sup W ≤ S₁ ⊓ S₂ := le_inf
            (Finset.sup_mono Finset.inter_subset_left)
            (Finset.sup_mono Finset.inter_subset_right)
          have hrank_inf : (T₁' ∩ T₂').card ≤ Module.finrank K ↥(S₁ ⊓ S₂) :=
            (hrado _ hinf).trans (Submodule.finrank_mono hinf_le)
          have hsubmod := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
          have hrU := hrado (T₁ ∪ T₂) (Finset.union_subset hT₁A hT₂A)
          rw [hS₁₂_eq] at hrU
          have hcard_union : (T₁' ∪ T₂').card + (T₁' ∩ T₂').card = T₁'.card + T₂'.card :=
            Finset.card_union_add_card_inter T₁' T₂'
          have ha_in_union : a₀ ∈ T₁ ∪ T₂ := Finset.mem_union_left _ haT₁
          have hU_erase : (T₁ ∪ T₂).erase a₀ = T₁' ∪ T₂' := Finset.erase_union_distrib _ _ _
          have hcard_lt : (T₁' ∪ T₂').card < (T₁ ∪ T₂).card := by
            rw [← hU_erase]
            exact Finset.card_erase_lt_of_mem ha_in_union
          rw [hS₁_eq] at hT₁lt
          rw [hS₂_eq] at hT₂lt
          omega

/-- **Rado's Theorem** for finite-dimensional subspaces: a finite set `A` admits a linearly
independent choice `v a ∈ W a` iff `T.card ≤ Module.finrank K ↥(T.sup W)` for all `T ⊆ A`. -/
theorem isSubspaceCoverable_iff_rado {ι : Type*} {A : Finset ι}
    {W : ι → Submodule K E} [FiniteDimensional K E] :
    IsSubspaceCoverable A W ↔ ∀ T ⊆ A, T.card ≤ Module.finrank K ↥(T.sup W) :=
  ⟨IsSubspaceCoverable.rado_necessary,
    fun h => isSubspaceCoverable_aux A (∑ a ∈ A, Module.finrank K (W a)) W rfl h⟩

private theorem finrank_sup_mono_union {ι : Type*} [DecidableEq ι] [FiniteDimensional K E]
    (W : ι → Submodule K E) {I : Finset ι} (hI : IsSubspaceCoverable I W)
    {S₁ S₂ : Finset ι} (hS₁I : S₁ ⊆ I) (hS₂I : S₂ ⊆ I)
    (h1 : Module.finrank K ↥(S₁.sup W) = S₁.card)
    (h2 : Module.finrank K ↥(S₂.sup W) = S₂.card) :
    Module.finrank K ↥((S₁ ∪ S₂).sup W) = (S₁ ∪ S₂).card := by
  have hsup : (S₁ ∪ S₂).sup W = S₁.sup W ⊔ S₂.sup W := Finset.sup_union
  have hinf_le : (S₁ ∩ S₂).sup W ≤ S₁.sup W ⊓ S₂.sup W := le_inf
    (Finset.sup_mono Finset.inter_subset_left)
    (Finset.sup_mono Finset.inter_subset_right)
  have hinf_r : (S₁ ∩ S₂).card ≤ Module.finrank K ↥(S₁.sup W ⊓ S₂.sup W) :=
    (hI.rado_necessary (S₁ ∩ S₂) (Finset.inter_subset_left.trans hS₁I)).trans
      (Submodule.finrank_mono hinf_le)
  have hsubmod := Submodule.finrank_sup_add_finrank_inf_eq (S₁.sup W) (S₂.sup W)
  have hcard_u := Finset.card_union_add_card_inter S₁ S₂
  have hrado_u := hI.rado_necessary (S₁ ∪ S₂) (Finset.union_subset hS₁I hS₂I)
  rw [hsup] at hrado_u ⊢
  omega

/-- **Matroid augmentation** for `IsSubspaceCoverable`. -/
theorem IsSubspaceCoverable.augment {ι : Type*} [DecidableEq ι] {A B : Finset ι}
    {W : ι → Submodule K E} [FiniteDimensional K E]
    (hA : IsSubspaceCoverable A W) (hB : IsSubspaceCoverable B W) (hcard : A.card < B.card) :
    ∃ x ∈ B \ A, IsSubspaceCoverable (insert x A) W := by
  by_contra hno
  push Not at hno
  have htight : ∀ x ∈ B \ A, ∃ T ⊆ A,
      Module.finrank K ↥(T.sup W) = T.card ∧ W x ≤ T.sup W := by
    intro x hx
    have hnot : ¬ IsSubspaceCoverable (insert x A) W := hno x hx
    rw [isSubspaceCoverable_iff_rado] at hnot
    push Not at hnot
    obtain ⟨T, hTA, hTlt⟩ := hnot
    have hxT : x ∈ T := by
      by_contra hxn
      have hsub : T ⊆ A := fun y hy => by
        rcases Finset.mem_insert.1 (hTA hy) with rfl | hy'
        · exact absurd hy hxn
        · exact hy'
      have := hA.rado_necessary T hsub
      omega
    let T' := T.erase x
    have hT'A : T' ⊆ A := fun y hy => by
      have hyT := Finset.mem_erase.1 hy
      rcases Finset.mem_insert.1 (hTA hyT.2) with rfl | hyA
      · exact absurd rfl hyT.1
      · exact hyA
    have hrT' := hA.rado_necessary T' hT'A
    have hTsplit : T = insert x T' := (Finset.insert_erase hxT).symm
    have hcardT : T.card = T'.card + 1 := (Finset.card_erase_add_one hxT).symm
    have hsup_eq : T.sup W = W x ⊔ T'.sup W := by
      conv_lhs => rw [hTsplit, Finset.sup_insert]
    have hle_right : T'.sup W ≤ T.sup W := by rw [hsup_eq]; exact le_sup_right
    have hfin_eq : Module.finrank K ↥(T.sup W) = Module.finrank K ↥(T'.sup W) := by
      have hm := Submodule.finrank_mono hle_right
      omega
    have hsub_eq : T.sup W = T'.sup W :=
      (Submodule.eq_of_le_of_finrank_eq hle_right hfin_eq.symm).symm
    have hWx_le : W x ≤ T'.sup W := by rw [← hsub_eq, hsup_eq]; exact le_sup_left
    exact ⟨T', hT'A, by omega, hWx_le⟩
  choose Tfn hT_sub hT_rank hT_Wx using htight
  let Tstar : Finset ι := (B \ A).attach.biUnion fun x => Tfn x.1 x.2
  have hTstar_sub : Tstar ⊆ A := by
    rw [Finset.biUnion_subset]
    intro x _
    exact hT_sub x.1 x.2
  have hTstar_rank : Module.finrank K ↥(Tstar.sup W) = Tstar.card := by
    have hgen : ∀ S : Finset {x : ι // x ∈ B \ A},
        Module.finrank K ↥((S.biUnion fun x => Tfn x.1 x.2).sup W) =
          (S.biUnion fun x => Tfn x.1 x.2).card := by
      intro S
      induction S using Finset.induction with
      | empty =>
        exact (finrank_congr (by rw [Finset.biUnion_empty, Finset.sup_empty])).trans
          ((finrank_bot K E).trans (by simp))
      | @insert x S hx ih =>
        rw [Finset.biUnion_insert]
        refine finrank_sup_mono_union W hA (hT_sub x.1 x.2) ?_ (hT_rank x.1 x.2) ih
        rw [Finset.biUnion_subset]
        intro y _
        exact hT_sub y.1 y.2
    simpa [Tstar] using hgen (B \ A).attach
  obtain ⟨v, hv_mem, hv_ind⟩ := hB
  let S_sub : Finset B := Finset.univ.filter fun b : B => b.1 ∈ (B \ A) ∪ (B ∩ Tstar)
  have hspan_le : Submodule.span K (Set.range fun b : S_sub => v b.1) ≤ Tstar.sup W := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    have hbmem := (Finset.mem_filter.1 b.2).2
    rcases Finset.mem_union.1 hbmem with hba | hbt
    · have hle : (Tfn b.1.1 hba).sup W ≤ Tstar.sup W :=
        Finset.sup_mono fun t ht => Finset.mem_biUnion.2 ⟨⟨b.1.1, hba⟩, Finset.mem_attach _ _, ht⟩
      exact hle (hT_Wx b.1.1 hba (hv_mem b.1))
    · exact Finset.le_sup (f := W) (Finset.mem_inter.1 hbt).2 (hv_mem b.1)
  have hind_sub : LinearIndependent K (fun b : S_sub => v b.1) :=
    hv_ind.comp (fun b : S_sub => b.1) fun _ _ h => Subtype.ext h
  have hcard_le_S : S_sub.card ≤ Module.finrank K ↥(Tstar.sup W) := by
    calc S_sub.card = Fintype.card S_sub := (Fintype.card_coe S_sub).symm
      _ = Module.finrank K (Submodule.span K (Set.range fun b : S_sub => v b.1)) := by
        simpa using (finrank_span_eq_card hind_sub).symm
      _ ≤ Module.finrank K ↥(Tstar.sup W) := Submodule.finrank_mono hspan_le
  have hS_card : S_sub.card = ((B \ A) ∪ (B ∩ Tstar)).card := by
    rw [← Finset.card_image_of_injective S_sub Subtype.coe_injective]
    congr 1
    ext z
    simp only [S_sub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.exists, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨a, -, h, rfl⟩; exact h
    · intro h
      refine ⟨z, ?_, h, rfl⟩
      rcases h with ⟨hz, -⟩ | ⟨hz, -⟩ <;> exact hz
  have hdisj : Disjoint (B \ A) (B ∩ Tstar) := Finset.disjoint_left.2 fun x h1 h2 =>
    (Finset.mem_sdiff.1 h1).2 (hTstar_sub (Finset.mem_inter.1 h2).2)
  have hcard_disj : ((B \ A) ∪ (B ∩ Tstar)).card = (B \ A).card + (B ∩ Tstar).card :=
    Finset.card_union_of_disjoint hdisj
  have hB_decomp : B.card = (B \ A).card + (B ∩ A).card :=
    (Finset.card_sdiff_add_card_inter B A).symm
  have hA_decomp : A.card = Tstar.card + (A \ Tstar).card := by
    have h := Finset.card_sdiff_add_card_inter A Tstar
    rw [Finset.inter_eq_right.2 hTstar_sub] at h
    omega
  have hBA_inter : (B ∩ A).card ≤ (B ∩ Tstar).card + (A \ Tstar).card := by
    have hsub : B ∩ A ⊆ (B ∩ Tstar) ∪ (A \ Tstar) := fun z hz => by
      rcases Finset.mem_inter.1 hz with ⟨hb, ha⟩
      by_cases hzt : z ∈ Tstar
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hb, hzt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨ha, hzt⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

end SubspaceTransversal

end CslibFrontier
