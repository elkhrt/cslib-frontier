/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ResLin.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith

/-!
# Rado's Matroid Theorem, Safe Subspaces, and Block Closure

This module develops the linear-algebraic and matroidal core for block-structured `𝔽₂`-vector
spaces `(ι × κ → ZMod 2)`:

- **Rado's matroid transversal and min-max rank theorems** (`rado_transversal`,
  `rado_exists_subset_of_le_min`), proved from first principles over `𝔽₂`.
- **Block support, safe subspaces, and acceptable block sets** (`IsSafeSubspace`, `IsSafeAffine`,
  `IsAcceptable`, `isSafeSubspace_iff_exists_acceptable`,
  `isSafeSet_depends_only_on_span`).
- **Deviolators and block closure `Cl`** (`IsDeviolator`, `closureSubspace`, `closureAffine`,
  `closureSubspace_subset_of_isDeviolator`, `closureAffine_mono`,
  `restrictAffine_isSafe_of_extendable`).
-/

public section

namespace CslibFrontier.Logics.Propositional.ResLin

open Finset

private local instance instFactTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open scoped Matrix

/-! ### 1. Rado's Transversal and Min-Max Theorems -/

section Rado

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Rado's transversal theorem** for finite families of finite subsets in a finite-dimensional
vector space over a field `K`: if for every `T ⊆ Q`, `#T ≤ dim (∑_{i ∈ T} span (A i))`, then
there exists a linearly independent transversal `f: Q → V` with `f i ∈ A i`. -/
theorem rado_transversal {ι : Type*}
    (Q : Finset ι) (A : ι → Finset V)
    (hRado : ∀ T ⊆ Q, #T ≤ Module.finrank K ↥(⨆ i ∈ T, Submodule.span K (A i : Set V))) :
    ∃ f : Q → V, (∀ i : Q, f i ∈ A i.1) ∧ LinearIndependent K f := by
  classical
  have hmain : ∀ m : ℕ, ∀ B : ι → Finset V, ∑ i ∈ Q, #(B i) = m →
      (∀ T ⊆ Q, #T ≤ Module.finrank K ↥(⨆ i ∈ T, Submodule.span K (B i : Set V))) →
      ∃ f : Q → V, (∀ i : Q, f i ∈ B i.1) ∧ LinearIndependent K f := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro B hm hB
      by_cases hall : ∀ i ∈ Q, #(B i) ≤ 1
      · have hex : ∀ i : Q, ∃ v, B i.1 = {v} := by
          intro i
          have h1 := hB {i.1} (Finset.singleton_subset_iff.mpr i.2)
          simp only [Finset.card_singleton] at h1
          have hne : (B i.1).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            simp [hempty] at h1
          exact Finset.card_eq_one.mp (le_antisymm (hall i.1 i.2) hne.card_pos)
        choose f hf using hex
        refine ⟨f, fun i ↦ by rw [hf i]; exact Finset.mem_singleton_self _, ?_⟩
        have hspan : (⨆ i ∈ Q, Submodule.span K (B i : Set V)) =
            Submodule.span K (Set.range f) := by
          apply le_antisymm
          · refine iSup₂_le fun i hi ↦ Submodule.span_le.mpr fun v hv ↦ ?_
            rw [Finset.mem_coe, hf ⟨i, hi⟩, Finset.mem_singleton] at hv
            exact hv ▸ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
          · refine Submodule.span_le.mpr ?_
            rintro _ ⟨i, rfl⟩
            refine Submodule.mem_iSup_of_mem i.1 (Submodule.mem_iSup_of_mem i.2 ?_)
            exact Submodule.subset_span
              (by rw [Finset.mem_coe, hf i]; exact Finset.mem_singleton_self _)
        have hQ := hB Q (Subset.refl Q)
        rw [hspan] at hQ
        have hcard : Fintype.card Q = #Q := Fintype.card_coe Q
        have hker : LinearMap.ker (Fintype.linearCombination K f) = ⊥ := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination K f)
          rw [Fintype.range_linearCombination, Module.finrank_pi, hcard] at hrn
          have hker0 : Module.finrank K (LinearMap.ker (Fintype.linearCombination K f)) = 0 := by
            omega
          exact Submodule.finrank_eq_zero.mp hker0
        exact Fintype.linearIndependent_iff.mpr fun g hg ↦ by
          have hmem : g ∈ LinearMap.ker (Fintype.linearCombination K f) := by
            simpa [LinearMap.mem_ker, Fintype.linearCombination_apply] using hg
          rw [hker, Submodule.mem_bot] at hmem
          intro i; exact congrFun hmem i
      · push Not at hall
        obtain ⟨j, hjQ, hj2⟩ := hall
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hj2
        let B₁ : ι → Finset V := Function.update B j ((B j).erase a)
        let B₂ : ι → Finset V := Function.update B j ((B j).erase b)
        have hm₁ : ∑ i ∈ Q, #(B₁ i) < m := by
          rw [← hm, ← Finset.add_sum_erase _ _ hjQ, ← Finset.add_sum_erase _ _ hjQ]
          have hrest : ∑ i ∈ Q.erase j, #(B₁ i) = ∑ i ∈ Q.erase j, #(B i) :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [B₁, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hrest]
          simp only [B₁, Function.update_self]
          have := Finset.card_erase_lt_of_mem ha
          omega
        have hm₂ : ∑ i ∈ Q, #(B₂ i) < m := by
          rw [← hm, ← Finset.add_sum_erase _ _ hjQ, ← Finset.add_sum_erase _ _ hjQ]
          have hrest : ∑ i ∈ Q.erase j, #(B₂ i) = ∑ i ∈ Q.erase j, #(B i) :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [B₂, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hrest]
          simp only [B₂, Function.update_self]
          have := Finset.card_erase_lt_of_mem hb
          omega
        by_cases h1 : ∀ T ⊆ Q, #T ≤ Module.finrank K ↥(⨆ i ∈ T, Submodule.span K (B₁ i : Set V))
        · obtain ⟨f, hf, hind⟩ := ih _ hm₁ B₁ rfl h1
          refine ⟨f, fun i ↦ ?_, hind⟩
          by_cases hij : i.1 = j
          · have := hf i
            simp only [B₁, hij, Function.update_self] at this
            rw [hij]; exact Finset.mem_of_mem_erase this
          · have := hf i
            simpa [B₁, Function.update_of_ne hij] using this
        · by_cases h2 : ∀ T ⊆ Q, #T ≤ Module.finrank K ↥(⨆ i ∈ T, Submodule.span K (B₂ i : Set V))
          · obtain ⟨f, hf, hind⟩ := ih _ hm₂ B₂ rfl h2
            refine ⟨f, fun i ↦ ?_, hind⟩
            by_cases hij : i.1 = j
            · have := hf i
              simp only [B₂, hij, Function.update_self] at this
              rw [hij]; exact Finset.mem_of_mem_erase this
            · have := hf i
              simpa [B₂, Function.update_of_ne hij] using this
          · exfalso
            push Not at h1 h2
            obtain ⟨T₁, hT₁Q, hT₁lt⟩ := h1
            obtain ⟨T₂, hT₂Q, hT₂lt⟩ := h2
            have hjT₁ : j ∈ T₁ := by
              by_contra hnj
              have heq : (⨆ i ∈ T₁, Submodule.span K (B₁ i : Set V)) =
                  (⨆ i ∈ T₁, Submodule.span K (B i : Set V)) :=
                iSup_congr fun i ↦ iSup_congr fun hi ↦ by
                  have hne : i ≠ j := fun h ↦ hnj (h ▸ hi)
                  simp [B₁, Function.update_of_ne hne]
              rw [heq] at hT₁lt
              exact absurd (hB T₁ hT₁Q) (not_le_of_gt hT₁lt)
            have hjT₂ : j ∈ T₂ := by
              by_contra hnj
              have heq : (⨆ i ∈ T₂, Submodule.span K (B₂ i : Set V)) =
                  (⨆ i ∈ T₂, Submodule.span K (B i : Set V)) :=
                iSup_congr fun i ↦ iSup_congr fun hi ↦ by
                  have hne : i ≠ j := fun h ↦ hnj (h ▸ hi)
                  simp [B₂, Function.update_of_ne hne]
              rw [heq] at hT₂lt
              exact absurd (hB T₂ hT₂Q) (not_le_of_gt hT₂lt)
            let U₁ : Submodule K V := ⨆ i ∈ T₁, Submodule.span K (B₁ i : Set V)
            let U₂ : Submodule K V := ⨆ i ∈ T₂, Submodule.span K (B₂ i : Set V)
            have hsup : (⨆ i ∈ T₁ ∪ T₂, Submodule.span K (B i : Set V)) ≤ U₁ ⊔ U₂ := by
              refine iSup₂_le fun i hi ↦ ?_
              by_cases hij : i = j
              · subst hij
                refine Submodule.span_le.mpr fun v hv ↦ ?_
                have hmem : v ∈ B i := hv
                by_cases hva : v = a
                · subst hva
                  have hv₂ : v ∈ B₂ i := by simp [B₂, Finset.mem_erase, hab, hmem]
                  exact Submodule.mem_sup_right
                    (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hjT₂
                      (Submodule.subset_span hv₂)))
                · have hv₁ : v ∈ B₁ i := by simp [B₁, Finset.mem_erase, hva, hmem]
                  exact Submodule.mem_sup_left
                    (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hjT₁
                      (Submodule.subset_span hv₁)))
              · rcases Finset.mem_union.mp hi with hi₁ | hi₂
                · have : B₁ i = B i := Function.update_of_ne hij _ _
                  exact le_sup_of_le_left (this ▸ le_iSup₂_of_le i hi₁ le_rfl)
                · have : B₂ i = B i := Function.update_of_ne hij _ _
                  exact le_sup_of_le_right (this ▸ le_iSup₂_of_le i hi₂ le_rfl)
            have hinf : (⨆ i ∈ (T₁ ∩ T₂).erase j, Submodule.span K (B i : Set V)) ≤ U₁ ⊓ U₂ := by
              refine iSup₂_le fun i hi ↦ ?_
              obtain ⟨hij, hi12⟩ := Finset.mem_erase.mp hi
              obtain ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi12
              refine le_inf ?_ ?_
              · have : B₁ i = B i := Function.update_of_ne hij _ _
                exact this ▸ le_iSup₂_of_le i hi₁ le_rfl
              · have : B₂ i = B i := Function.update_of_ne hij _ _
                exact this ▸ le_iSup₂_of_le i hi₂ le_rfl
            have hgr := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
            have hle_sup := Submodule.finrank_mono hsup
            have hle_inf := Submodule.finrank_mono hinf
            have hUnion := hB (T₁ ∪ T₂) (Finset.union_subset hT₁Q hT₂Q)
            have hInter := hB ((T₁ ∩ T₂).erase j)
              ((Finset.erase_subset j _).trans (Finset.inter_subset_left.trans hT₁Q))
            have hcard_inter : #((T₁ ∩ T₂).erase j) + 1 = #(T₁ ∩ T₂) :=
              Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hjT₁, hjT₂⟩)
            have hcard_ui := Finset.card_union_add_card_inter T₁ T₂
            change Module.finrank K U₁ < #T₁ at hT₁lt
            change Module.finrank K U₂ < #T₂ at hT₂lt
            omega
  exact hmain (∑ i ∈ Q, #(A i)) A rfl hRado

/-- **Rado's min-max / deficit theorem**: if `r ≤ dim (∑_{i ∈ T} span (A i)) + #(Q \ T)` for
every `T ⊆ Q`, then there is a subset `S ⊆ Q` of size `r` admitting a linearly independent
transversal from `A`. -/
theorem rado_exists_subset_of_le_min {ι : Type*} [DecidableEq ι]
    (Q : Finset ι) (A : ι → Finset V) (r : ℕ)
    (hmin : ∀ T ⊆ Q,
      r ≤ Module.finrank K ↥(⨆ i ∈ T, Submodule.span K (A i : Set V)) + #(Q \ T)) :
    ∃ S ⊆ Q, #S = r ∧ ∃ f : S → V, (∀ i : S, f i ∈ A i.1) ∧ LinearIndependent K f := by
  classical
  have hrQ : r ≤ #Q := by
    have h0 := hmin ∅ (Finset.empty_subset Q)
    have hbot : (⨆ i ∈ (∅ : Finset ι), Submodule.span K (A i : Set V)) = ⊥ := by simp
    rw [hbot, finrank_bot, zero_add, Finset.sdiff_empty] at h0
    exact h0
  let k : ℕ := #Q - r
  let stdDummy : Finset (V × (Fin k → K)) :=
    Finset.univ.image fun t : Fin k ↦ ((0 : V), Pi.single t (1 : K))
  let A' : ι → Finset (V × (Fin k → K)) := fun i ↦
    (A i).image (fun v ↦ (v, (0 : Fin k → K))) ∪ stdDummy
  have hRado' : ∀ T ⊆ Q,
      #T ≤ Module.finrank K ↥(⨆ i ∈ T, Submodule.span K (A' i : Set (V × (Fin k → K)))) := by
    intro T hTQ
    by_cases hTe : T = ∅
    · subst hTe; simp
    · obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
      let W₀ : Submodule K V := ⨆ i ∈ T, Submodule.span K (A i : Set V)
      have hprod_le : W₀.prod (⊤ : Submodule K (Fin k → K)) ≤
          ⨆ i ∈ T, Submodule.span K (A' i : Set (V × (Fin k → K))) := by
        intro ⟨v, w⟩ ⟨hv, _⟩
        have hv_mem : (v, (0 : Fin k → K)) ∈
            ⨆ i ∈ T, Submodule.span K (A' i : Set (V × (Fin k → K))) := by
          have hmap : W₀.map (LinearMap.inl K V (Fin k → K)) ≤
              ⨆ i ∈ T, Submodule.span K (A' i : Set (V × (Fin k → K))) := by
            simp only [W₀, Submodule.map_iSup, Submodule.map_span]
            refine iSup₂_le fun i hi ↦ Submodule.span_le.mpr ?_
            rintro _ ⟨x, hx, rfl⟩
            exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (Submodule.subset_span
              (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)))))
          exact hmap ⟨v, hv, rfl⟩
        have hw_mem : ((0 : V), w) ∈
            ⨆ i ∈ T, Submodule.span K (A' i : Set (V × (Fin k → K))) := by
          have hw_eq : ((0 : V), w) = ∑ t : Fin k, w t • ((0 : V), Pi.single t (1 : K)) := by
            apply Prod.ext
            · rw [Prod.fst_sum]; simp
            · rw [Prod.snd_sum]; ext s; simp [Finset.sum_apply, Pi.single_apply]
          rw [hw_eq]
          refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ ?_
          exact Submodule.mem_iSup_of_mem t₀ (Submodule.mem_iSup_of_mem ht₀ (Submodule.subset_span
            (Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)))))
        have hvw : (v, w) = (v, (0 : Fin k → K)) + ((0 : V), w) := by ext <;> simp
        rw [hvw]
        exact Submodule.add_mem _ hv_mem hw_mem
      have hdim_prod : Module.finrank K (W₀.prod (⊤ : Submodule K (Fin k → K))) =
          Module.finrank K W₀ + k := by
        let e : (W₀.prod (⊤ : Submodule K (Fin k → K))) ≃ₗ[K] (W₀ × (Fin k → K)) :=
          { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, x.1.2)
            invFun := fun y ↦ ⟨(y.1.1, y.2), y.1.2, trivial⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        rw [LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
      have hle := Submodule.finrank_mono hprod_le
      rw [hdim_prod] at hle
      have hminT : r ≤ Module.finrank K W₀ + #(Q \ T) := hmin T hTQ
      have hcard_sdiff : #(Q \ T) + #T = #Q := Finset.card_sdiff_add_card_eq_card hTQ
      omega
  obtain ⟨g, hgA', hgind⟩ := rado_transversal Q A' hRado'
  let S₀ : Finset ι := Q.filter fun i ↦ ∃ h : i ∈ Q, (g ⟨i, h⟩).2 = 0
  have hS₀Q : S₀ ⊆ Q := Finset.filter_subset _ Q
  have hcompl_le : #(Q \ S₀) ≤ k := by
    let g' : {i : ι // i ∈ Q \ S₀} → (Fin k → K) :=
      fun i ↦ (g ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩).2
    have hg'_ind : LinearIndependent K g' := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let c_full : Q → K := fun q ↦ if h : q.1 ∈ Q \ S₀ then c ⟨q.1, h⟩ else 0
      have hsum_full : ∑ q : Q, c_full q • g q = 0 := by
        have hfst : (∑ q : Q, c_full q • g q).1 = 0 := by
          rw [Prod.fst_sum]
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          by_cases hq : q.1 ∈ Q \ S₀
          · have hgmem := hgA' q
            simp only [A', stdDummy, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
              true_and] at hgmem
            rcases hgmem with ⟨v, _, hv⟩ | ⟨t, ht⟩
            · exfalso
              have hnot := (Finset.mem_sdiff.mp hq).2
              exact hnot (Finset.mem_filter.mpr ⟨q.2, q.2, by rw [← hv]⟩)
            · simp [← ht]
          · have h0 : c_full q = 0 := by dsimp only [c_full]; split_ifs; rfl
            rw [h0, zero_smul]; rfl
        have hsnd : (∑ q : Q, c_full q • g q).2 = 0 := by
          rw [Prod.snd_sum]
          have hconv : ∑ q : Q, (c_full q • g q).2 =
              ∑ i : {i : ι // i ∈ Q \ S₀}, c i • g' i := by
            rw [← Finset.sum_subset
              (Finset.subset_univ (Finset.univ.filter fun q : Q ↦ q.1 ∈ Q \ S₀))]
            · refine Finset.sum_bij (fun q hq ↦ ⟨q.1, (Finset.mem_filter.mp hq).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
                (fun i _ ↦ ⟨⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
                (fun q hq ↦ by
                  dsimp only [c_full, g']; split_ifs with h
                  · rfl
                  · exact absurd (Finset.mem_filter.mp hq).2 h)
            · intro q _ hq
              have hns : q.1 ∉ Q \ S₀ :=
                fun h ↦ hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have h0 : c_full q = 0 := by dsimp only [c_full]; split_ifs; rfl
              rw [h0, zero_smul]; rfl
          rw [hconv, hc]
        exact Prod.ext hfst hsnd
      have hzero := Fintype.linearIndependent_iff.mp hgind c_full hsum_full
      intro i
      have hi := hzero ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩
      dsimp only [c_full] at hi
      split_ifs at hi with h
      · exact hi
      · exact absurd i.2 h
    have hcard_le := hg'_ind.fintype_card_le_finrank
    simpa [Module.finrank_pi] using hcard_le
  have hrS₀ : r ≤ #S₀ := by
    have := Finset.card_sdiff_add_card_eq_card hS₀Q
    omega
  obtain ⟨S, hSS₀, hScard⟩ := Finset.exists_subset_card_eq hrS₀
  have hSQ : S ⊆ Q := hSS₀.trans hS₀Q
  refine ⟨S, hSQ, hScard, fun i ↦ (g ⟨i.1, hSQ i.2⟩).1, ?_, ?_⟩
  · intro i
    have hiS₀ : i.1 ∈ S₀ := hSS₀ i.2
    obtain ⟨_, _, h2zero⟩ := Finset.mem_filter.mp hiS₀
    have hmem := hgA' ⟨i.1, hSQ i.2⟩
    simp only [A', stdDummy, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨v, hvA, hv⟩ | ⟨t, ht⟩
    · dsimp only; rw [← hv]; exact hvA
    · exfalso
      have ht0 : Pi.single t (1 : K) = (0 : Fin k → K) := by
        rw [← h2zero]; exact congrArg Prod.snd ht
      have := congrFun ht0 t
      simp at this
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    let c_full : Q → K := fun q ↦ if h : q.1 ∈ S then c ⟨q.1, h⟩ else 0
    have hsum_full : ∑ q : Q, c_full q • g q = 0 := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        have hconv : ∑ q : Q, (c_full q • g q).1 = ∑ i : S, c i • (g ⟨i.1, hSQ i.2⟩).1 := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun q : Q ↦ q.1 ∈ S))]
          · refine Finset.sum_bij (fun q hq ↦ ⟨q.1, (Finset.mem_filter.mp hq).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
              (fun i _ ↦ ⟨⟨i.1, hSQ i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
              (fun q hq ↦ by
                dsimp only [c_full]; split_ifs with h
                · rfl
                · exact absurd (Finset.mem_filter.mp hq).2 h)
          · intro q _ hq
            have hns : q.1 ∉ S := fun h ↦ hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have h0 : c_full q = 0 := by dsimp only [c_full]; split_ifs; rfl
            rw [h0, zero_smul]; rfl
        rw [hconv, hc]; rfl
      · rw [Prod.snd_sum]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        by_cases hqs : q.1 ∈ S
        · have h2 : (g q).2 = 0 := (Finset.mem_filter.mp (hSS₀ hqs)).2.2
          simp [h2]
        · have h0 : c_full q = 0 := by dsimp only [c_full]; split_ifs; rfl
          rw [h0, zero_smul]; rfl
    have hzero := Fintype.linearIndependent_iff.mp hgind c_full hsum_full
    intro i
    have hi := hzero ⟨i.1, hSQ i.2⟩
    dsimp only [c_full] at hi
    split_ifs at hi with h
    · exact hi
    · exact absurd i.2 h

end Rado

/-! ### 2. Block Support, Safe Subspaces, and Acceptable Block Sets -/

section SafeAndAcceptable

variable {ι κ : Type*}

/-- The set of blocks `i ∈ ι` on which `w: ι × κ → ZMod 2` has at least one nonzero entry. -/
noncomputable def blockSupp [Fintype ι] (w : ι × κ → ZMod 2) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ j : κ, w (i, j) ≠ 0

@[simp] theorem mem_blockSupp [Fintype ι] {w : ι × κ → ZMod 2} {i : ι} :
    i ∈ blockSupp w ↔ ∃ j : κ, w (i, j) ≠ 0 := by
  classical
  simp [blockSupp]

/-- The set of blocks touched by at least one vector in a subspace `U ≤ (ι × κ → ZMod 2)`. -/
noncomputable def subspaceBlockSupp [Fintype ι] (U : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ w ∈ U, i ∈ blockSupp w

theorem mem_subspaceBlockSupp [Fintype ι] {U : Submodule (ZMod 2) (ι × κ → ZMod 2)} {i : ι} :
    i ∈ subspaceBlockSupp U ↔ ∃ w ∈ U, ∃ j : κ, w (i, j) ≠ 0 := by
  classical
  simp [subspaceBlockSupp]

/-- Coordinate evaluation functional `w ↦ w (i, j)` restricted to a subspace `W`. -/
def evalFunctional (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (p : ι × κ) :
    Module.Dual (ZMod 2) W where
  toFun w := w.1 p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evalFunctional_apply (W : Submodule (ZMod 2) (ι × κ → ZMod 2))
    (p : ι × κ) (w : W) : evalFunctional W p w = w.1 p := by
  rw [evalFunctional]; rfl

/-- The dual subspace of `W^*` spanned by all coordinate evaluations in block `i`. -/
def blockDualSpace (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (i : ι) :
    Submodule (ZMod 2) (Module.Dual (ZMod 2) W) :=
  Submodule.span (ZMod 2) (Set.range fun j : κ ↦ evalFunctional W (i, j))

/-- The subspace `U_R = {w ∈ W | blockSupp w ⊆ R}` of vectors in `W` supported within `R`. -/
def supportedIn (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (R : Finset ι) :
    Submodule (ZMod 2) (ι × κ → ZMod 2) where
  carrier := {w | w ∈ W ∧ ∀ i ∉ R, ∀ j : κ, w (i, j) = 0}
  add_mem' {a b} ha hb := ⟨W.add_mem ha.1 hb.1, fun i hi j ↦ by simp [ha.2 i hi j, hb.2 i hi j]⟩
  zero_mem' := ⟨W.zero_mem, fun _ _ _ ↦ rfl⟩
  smul_mem' c {a} ha := ⟨W.smul_mem c ha.1, fun i hi j ↦ by simp [ha.2 i hi j]⟩

@[simp] theorem mem_supportedIn {W : Submodule (ZMod 2) (ι × κ → ZMod 2)}
    {R : Finset ι} {w : ι × κ → ZMod 2} :
    w ∈ supportedIn W R ↔ w ∈ W ∧ ∀ i ∉ R, ∀ j : κ, w (i, j) = 0 := Iff.rfl

theorem supportedIn_mono {W₁ W₂ : Submodule (ZMod 2) (ι × κ → ZMod 2)} (hW : W₁ ≤ W₂)
    {R₁ R₂ : Finset ι} (hR : R₁ ⊆ R₂) :
    supportedIn W₁ R₁ ≤ supportedIn W₂ R₂ :=
  fun _ ⟨hw, hsupp⟩ ↦ ⟨hW hw, fun i hi j ↦ hsupp i (fun h ↦ hi (hR h)) j⟩

theorem supportedIn_inf_right [DecidableEq ι] (W : Submodule (ZMod 2) (ι × κ → ZMod 2))
    (R₁ R₂ : Finset ι) :
    supportedIn W R₁ ⊓ supportedIn W R₂ = supportedIn W (R₁ ∩ R₂) := by
  ext w
  simp only [Submodule.mem_inf, mem_supportedIn, Finset.mem_inter, not_and_or]
  constructor
  · rintro ⟨⟨hw, h1⟩, ⟨_, h2⟩⟩
    refine ⟨hw, fun i hi j ↦ ?_⟩
    rcases hi with h | h
    · exact h1 i h j
    · exact h2 i h j
  · rintro ⟨hw, h⟩
    exact ⟨⟨hw, fun i hi j ↦ h i (Or.inl hi) j⟩, ⟨hw, fun i hi j ↦ h i (Or.inr hi) j⟩⟩

theorem supportedIn_sup_le [DecidableEq ι] (W : Submodule (ZMod 2) (ι × κ → ZMod 2))
    (R₁ R₂ : Finset ι) :
    supportedIn W R₁ ⊔ supportedIn W R₂ ≤ supportedIn W (R₁ ∪ R₂) :=
  sup_le (supportedIn_mono le_rfl Finset.subset_union_left)
    (supportedIn_mono le_rfl Finset.subset_union_right)

/-- Rank-nullity duality between block dual spaces on `T` and vectors in `W` supported on `Tᶜ`. -/
theorem finrank_iSup_blockDualSpace_add_finrank_supportedIn [Fintype ι] [Finite κ] [DecidableEq ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (T : Finset ι) :
    Module.finrank (ZMod 2) ↥(⨆ i ∈ T, blockDualSpace W i) +
      Module.finrank (ZMod 2) (supportedIn W Tᶜ) = Module.finrank (ZMod 2) W := by
  classical
  cases nonempty_fintype κ
  let res : W →ₗ[ZMod 2] (T × κ → ZMod 2) :=
    { toFun := fun w p ↦ w.1 (p.1.1, p.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrange_dual : LinearMap.range res.dualMap = ⨆ i ∈ T, blockDualSpace W i := by
    apply le_antisymm
    · rintro _ ⟨φ, rfl⟩
      have hφ : φ = ∑ p : T × κ, φ (Pi.single p 1) • dotLinearMap (Pi.single p 1) := by
        apply LinearMap.ext
        intro x
        have hx : x = ∑ p : T × κ, x p • Pi.single p (1 : ZMod 2) := by
          ext q; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hx]
        simp [map_sum, mul_comm]
      rw [hφ, map_sum]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hcomp : res.dualMap (dotLinearMap (Pi.single p 1)) = evalFunctional W (p.1.1, p.2) := by
        ext w; simp [res, dotLinearMap_apply, single_dotProduct]
      rw [hcomp]
      exact Submodule.mem_iSup_of_mem p.1.1 (Submodule.mem_iSup_of_mem p.1.2
        (Submodule.subset_span ⟨p.2, rfl⟩))
    · refine iSup₂_le fun i hi ↦ Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨dotLinearMap (Pi.single (⟨i, hi⟩, j) 1), ?_⟩
      ext w; simp [res, dotLinearMap_apply, single_dotProduct]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker res) =
      Module.finrank (ZMod 2) (supportedIn W Tᶜ) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun w ↦ ⟨w.1.1, w.1.2, fun i hi j ↦ by
          have hiT : i ∈ T := by simpa using hi
          have h0 := congrFun w.2 (⟨i, hiT⟩, j)
          exact h0⟩
        invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, by
          ext ⟨⟨i, hiT⟩, j⟩
          exact w.2.2 i (by simpa using hiT) j⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hdual_rank : Module.finrank (ZMod 2) (LinearMap.range res.dualMap) =
      Module.finrank (ZMod 2) (LinearMap.range res) := by
    have hker_dual : Module.finrank (ZMod 2) (LinearMap.ker res.dualMap) +
        Module.finrank (ZMod 2) (LinearMap.range res) =
        Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (T × κ → ZMod 2)) := by
      have hker_eq : LinearMap.ker res.dualMap = (LinearMap.range res).dualAnnihilator := by
        ext φ
        simp only [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.ext_iff,
          LinearMap.dualMap_apply, LinearMap.zero_apply]
        constructor
        · intro h y hy; obtain ⟨w, rfl⟩ := hy; exact h w
        · intro h w; exact h (res w) ⟨w, rfl⟩
      rw [hker_eq]
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range res)
      rw [add_comm] at this
      simpa [Subspace.dual_finrank_eq] using this
    have hrn_dual := LinearMap.finrank_range_add_finrank_ker res.dualMap
    omega
  rw [← hrange_dual, hdual_rank, ← hker_dim]
  exact LinearMap.finrank_range_add_finrank_ker res

/-- A subspace `W ≤ (ι × κ → ZMod 2)` is **safe** if every subspace `U ≤ W` touches at least
`dim U` distinct blocks. -/
def IsSafeSubspace [Fintype ι] (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) : Prop :=
  ∀ U : Submodule (ZMod 2) (ι × κ → ZMod 2), U ≤ W →
    Module.finrank (ZMod 2) U ≤ #(subspaceBlockSupp U)

/-- A set of vectors `V ⊆ (ι × κ → ZMod 2)` is **safe** if its linear span is safe. -/
def IsSafeSet [Fintype ι] (V : Set (ι × κ → ZMod 2)) : Prop :=
  IsSafeSubspace (Submodule.span (ZMod 2) V)

/-- Safety of a set of vectors depends only on its linear span. -/
theorem isSafeSet_depends_only_on_span [Fintype ι] {V₁ V₂ : Set (ι × κ → ZMod 2)}
    (h : Submodule.span (ZMod 2) V₁ = Submodule.span (ZMod 2) V₂) :
    IsSafeSet V₁ ↔ IsSafeSet V₂ := by
  simp [IsSafeSet, h]

/-- An affine subspace `A ⊆ (ι × κ → ZMod 2)` is **safe** if its defining equations subspace
is safe. -/
def IsSafeAffine [Fintype ι] [Fintype κ] (A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)) : Prop :=
  IsSafeSubspace (affineEquations A)

theorem isSafeAffine_iff [Fintype ι] [Fintype κ] (A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)) :
    IsSafeAffine A ↔ IsSafeSubspace (affineEquations A) :=
  Iff.rfl

theorem isSafeSubspace_iff_forall_supportedIn [Fintype ι] [Finite κ]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    IsSafeSubspace W ↔ ∀ R : Finset ι, Module.finrank (ZMod 2) (supportedIn W R) ≤ #R := by
  cases nonempty_fintype κ
  constructor
  · intro h R
    have h1 := h (supportedIn W R) (fun _ hw ↦ hw.1)
    have hsub : subspaceBlockSupp (supportedIn W R) ⊆ R := by
      intro i hi
      rw [mem_subspaceBlockSupp] at hi
      obtain ⟨w, hw, j, hj⟩ := hi
      by_contra hni
      exact hj (hw.2 i hni j)
    exact h1.trans (Finset.card_le_card hsub)
  · intro h U hUW
    have hle : U ≤ supportedIn W (subspaceBlockSupp U) := by
      intro w hw
      refine ⟨hUW hw, fun i hi j ↦ ?_⟩
      by_contra hne
      exact hi (mem_subspaceBlockSupp.mpr ⟨w, hw, j, hne⟩)
    exact (Submodule.finrank_mono hle).trans (h (subspaceBlockSupp U))

theorem isSafeSubspace_mono [Fintype ι] {W₁ W₂ : Submodule (ZMod 2) (ι × κ → ZMod 2)}
    (hle : W₁ ≤ W₂) (h₂ : IsSafeSubspace W₂) : IsSafeSubspace W₁ :=
  fun U hU ↦ h₂ U (hU.trans hle)

/-- A set of blocks `S ⊆ ι` is **acceptable** for a subspace `W` if one can pick a column
`c s ∈ κ` in each block `s ∈ S` such that the coordinate functionals `evalFunctional W (s, c s)`
are linearly independent in `W^*`. -/
def IsAcceptable (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (S : Finset ι) : Prop :=
  ∃ c : S → κ, LinearIndependent (ZMod 2) (fun s : S ↦ evalFunctional W (s.1, c s))

theorem isAcceptable_iff (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (S : Finset ι) :
    IsAcceptable W S ↔
      ∃ c : S → κ, LinearIndependent (ZMod 2) (fun s : S ↦ evalFunctional W (s.1, c s)) := by
  rw [IsAcceptable]

theorem isAcceptable_subset {W : Submodule (ZMod 2) (ι × κ → ZMod 2)} {S₁ S₂ : Finset ι}
    (h : S₁ ⊆ S₂) (h₂ : IsAcceptable W S₂) : IsAcceptable W S₁ := by
  obtain ⟨c, hc⟩ := h₂
  refine ⟨fun s ↦ c ⟨s.1, h s.2⟩, ?_⟩
  exact hc.comp (fun s : S₁ ↦ (⟨s.1, h s.2⟩ : S₂)) (fun _ _ heq ↦
    Subtype.ext (Subtype.mk.inj heq))

theorem isAcceptable_mono {W₁ W₂ : Submodule (ZMod 2) (ι × κ → ZMod 2)} (hW : W₁ ≤ W₂)
    {S : Finset ι} (h₁ : IsAcceptable W₁ S) : IsAcceptable W₂ S := by
  obtain ⟨c, hc⟩ := h₁
  refine ⟨c, ?_⟩
  rw [Fintype.linearIndependent_iff] at hc ⊢
  intro g hg
  apply hc g
  ext ⟨w, hw₁⟩
  have h := LinearMap.congr_fun hg ⟨w, hW hw₁⟩
  simpa [LinearMap.sum_apply, evalFunctional] using h

theorem isAcceptable_iff_rado [Finite ι] [Finite κ]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (S : Finset ι) :
    IsAcceptable W S ↔
      ∀ T ⊆ S, #T ≤ Module.finrank (ZMod 2) ↥(⨆ i ∈ T, blockDualSpace W i) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  let A : ι → Finset (Module.Dual (ZMod 2) W) :=
    fun i ↦ Finset.univ.image fun j : κ ↦ evalFunctional W (i, j)
  have hspanA : ∀ i : ι, Submodule.span (ZMod 2) (A i : Set (Module.Dual (ZMod 2) W)) =
      blockDualSpace W i := by
    intro i
    simp [A, blockDualSpace, Finset.coe_image]
  constructor
  · rintro ⟨c, hc⟩ T hTS
    have hcT : LinearIndependent (ZMod 2) (fun t : T ↦ evalFunctional W (t.1, c ⟨t.1, hTS t.2⟩)) :=
      hc.comp (fun t : T ↦ (⟨t.1, hTS t.2⟩ : S)) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    have hle : Submodule.span (ZMod 2)
        (Set.range fun t : T ↦ evalFunctional W (t.1, c ⟨t.1, hTS t.2⟩)) ≤
        ⨆ i ∈ T, blockDualSpace W i := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨t, rfl⟩
      exact Submodule.mem_iSup_of_mem t.1 (Submodule.mem_iSup_of_mem t.2
        (Submodule.subset_span ⟨c ⟨t.1, hTS t.2⟩, rfl⟩))
    have hdim := finrank_span_eq_card hcT
    have hmono := Submodule.finrank_mono hle
    rw [Fintype.card_coe] at hdim
    omega
  · intro hRado
    have hRado' : ∀ T ⊆ S,
        #T ≤ Module.finrank (ZMod 2)
          ↥(⨆ i ∈ T, Submodule.span (ZMod 2) (A i : Set (Module.Dual (ZMod 2) W))) := by
      intro T hTS
      have heq : (⨆ i ∈ T, Submodule.span (ZMod 2) (A i : Set (Module.Dual (ZMod 2) W))) =
          (⨆ i ∈ T, blockDualSpace W i) :=
        iSup_congr fun i ↦ iSup_congr fun _ ↦ hspanA i
      rw [heq]
      exact hRado T hTS
    obtain ⟨f, hfA, hfind⟩ := rado_transversal S A hRado'
    have hex : ∀ s : S, ∃ j : κ, evalFunctional W (s.1, j) = f s := by
      intro s
      have := hfA s
      simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at this
      exact this
    choose c hc using hex
    refine ⟨c, ?_⟩
    have hfun : (fun s : S ↦ evalFunctional W (s.1, c s)) = f := funext hc
    rw [hfun]
    exact hfind

/-- Maximum cardinality of an acceptable subset of `Q ⊆ ι` for `W` (matroid rank function). -/
noncomputable def acceptableRank (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (Q : Finset ι) : ℕ := by
  classical
  exact (Q.powerset.filter (IsAcceptable W)).sup Finset.card

@[simp] theorem acceptableRank_empty (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    acceptableRank W ∅ = 0 := by
  classical
  simp [acceptableRank]

theorem card_le_acceptableRank {W : Submodule (ZMod 2) (ι × κ → ZMod 2)} {Q S : Finset ι}
    (hSQ : S ⊆ Q) (hacc : IsAcceptable W S) : #S ≤ acceptableRank W Q := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSQ, hacc⟩)

theorem exists_acceptable_card_eq_acceptableRank (W : Submodule (ZMod 2) (ι × κ → ZMod 2))
    (Q : Finset ι) : ∃ S ⊆ Q, IsAcceptable W S ∧ #S = acceptableRank W Q := by
  classical
  have hne : (Q.powerset.filter (IsAcceptable W)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset Q), ?_⟩⟩
    exact ⟨fun s ↦ (Finset.notMem_empty s.1 s.2).elim, linearIndependent_empty_type⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  obtain ⟨hSQ, hacc⟩ := Finset.mem_filter.mp hSmem
  exact ⟨S, Finset.mem_powerset.mp hSQ, hacc, hSmax.symm⟩

theorem acceptableRank_le_min [Finite ι] [Finite κ] [DecidableEq ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2))
    (Q T : Finset ι) (_hTQ : T ⊆ Q) :
    acceptableRank W Q ≤ Module.finrank (ZMod 2) ↥(⨆ i ∈ T, blockDualSpace W i) + #(Q \ T) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨S, hSQ, hacc, hcard⟩ := exists_acceptable_card_eq_acceptableRank W Q
  have hST := (isAcceptable_iff_rado W S).mp hacc (S ∩ T) Finset.inter_subset_left
  have hmono : (⨆ i ∈ S ∩ T, blockDualSpace W i) ≤ ⨆ i ∈ T, blockDualSpace W i :=
    iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_inter.mp hi).2 le_rfl
  have hdim := Submodule.finrank_mono hmono
  have hsdiff : #(S \ T) ≤ #(Q \ T) :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hSQ Subset.rfl)
  have hsplit : #(S ∩ T) + #(S \ T) = #S := Finset.card_inter_add_card_sdiff S T
  omega

/-- **Rado min-max characterization of `acceptableRank`**: `acceptableRank W Q` is attained by
some `T ⊆ Q` in `dim (∑_{i ∈ T} F_i) + #(Q \ T)`. -/
theorem exists_subset_acceptableRank_eq [Finite ι] [Finite κ] [DecidableEq ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (Q : Finset ι) :
    ∃ T ⊆ Q, acceptableRank W Q =
      Module.finrank (ZMod 2) ↥(⨆ i ∈ T, blockDualSpace W i) + #(Q \ T) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  let A : ι → Finset (Module.Dual (ZMod 2) W) :=
    fun i ↦ Finset.univ.image fun j : κ ↦ evalFunctional W (i, j)
  have hspanA : ∀ i : ι, Submodule.span (ZMod 2) (A i : Set (Module.Dual (ZMod 2) W)) =
      blockDualSpace W i := by
    intro i; simp [A, blockDualSpace, Finset.coe_image]
  by_contra hnot
  push Not at hnot
  have hmin : ∀ T ⊆ Q, acceptableRank W Q + 1 ≤
      Module.finrank (ZMod 2)
        ↥(⨆ i ∈ T, Submodule.span (ZMod 2) (A i : Set (Module.Dual (ZMod 2) W))) + #(Q \ T) := by
    intro T hTQ
    have heq : (⨆ i ∈ T, Submodule.span (ZMod 2) (A i : Set (Module.Dual (ZMod 2) W))) =
        (⨆ i ∈ T, blockDualSpace W i) :=
      iSup_congr fun i ↦ iSup_congr fun _ ↦ hspanA i
    rw [heq]
    have hle := acceptableRank_le_min W Q T hTQ
    have hne := hnot T hTQ
    omega
  obtain ⟨S, hSQ, hScard, f, hfA, hfind⟩ :=
    rado_exists_subset_of_le_min Q A (acceptableRank W Q + 1) hmin
  have hacc : IsAcceptable W S := by
    have hex : ∀ s : S, ∃ j : κ, evalFunctional W (s.1, j) = f s := by
      intro s
      have := hfA s
      simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at this
      exact this
    choose c hc using hex
    refine ⟨c, ?_⟩
    have hfun : (fun s : S ↦ evalFunctional W (s.1, c s)) = f := funext hc
    rw [hfun]; exact hfind
  have hle := card_le_acceptableRank hSQ hacc
  omega

/-- **Equivalence of safety definitions**:
`W` is safe iff there exists an acceptable set of blocks of cardinality `dim W`. -/
theorem isSafeSubspace_iff_exists_acceptable [Fintype ι] [Finite κ]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    IsSafeSubspace W ↔
      ∃ S : Finset ι, #S = Module.finrank (ZMod 2) W ∧ IsAcceptable W S := by
  classical
  cases nonempty_fintype κ
  rw [isSafeSubspace_iff_forall_supportedIn]
  constructor
  · intro hsafe
    obtain ⟨T, -, hT⟩ := exists_subset_acceptableRank_eq W Finset.univ
    have hdual := finrank_iSup_blockDualSpace_add_finrank_supportedIn W T
    have hs := hsafe Tᶜ
    have hcompl : #(Finset.univ \ T) = #Tᶜ := by
      rw [← Finset.compl_eq_univ_sdiff]
    have hge : Module.finrank (ZMod 2) W ≤ acceptableRank W Finset.univ := by omega
    obtain ⟨S, -, hacc, hScard⟩ := exists_acceptable_card_eq_acceptableRank W Finset.univ
    have hle : #S ≤ Module.finrank (ZMod 2) W := by
      obtain ⟨c, hc⟩ := hacc
      have := hc.fintype_card_le_finrank
      simpa [Subspace.dual_finrank_eq] using this
    exact ⟨S, by omega, hacc⟩
  · rintro ⟨S, hScard, hacc⟩ R
    have hrank := card_le_acceptableRank (Finset.subset_univ S) hacc
    have hmin := acceptableRank_le_min W Finset.univ Rᶜ (Finset.subset_univ Rᶜ)
    have hdual := finrank_iSup_blockDualSpace_add_finrank_supportedIn W Rᶜ
    rw [compl_compl] at hdual
    have hcompl : #(Finset.univ \ Rᶜ) = #R := by
      rw [← Finset.compl_eq_univ_sdiff, compl_compl]
    omega

end SafeAndAcceptable

/-! ### 3. Deviolators and Closure -/

section DeviolatorAndClosure

variable {ι κ : Type*}

/-- Projection `v ↦ v[\ S]` of a lifted vector `v: ι × κ → ZMod 2` onto blocks outside `S`. -/
def projectOutside (S : Finset ι) :
    (ι × κ → ZMod 2) →ₗ[ZMod 2] ({i : ι // i ∉ S} × κ → ZMod 2) where
  toFun v p := v (p.1.1, p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem projectOutside_apply (S : Finset ι) (v : ι × κ → ZMod 2)
    (p : {i : ι // i ∉ S} × κ) : projectOutside S v p = v (p.1.1, p.2) := by
  rw [projectOutside]; rfl

/-- A set of blocks `S ⊆ ι` is a **deviator / deviolator** for `W` if projecting `W` onto
blocks outside `S` yields a safe subspace. -/
def IsDeviolator [Fintype ι] [DecidableEq ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (S : Finset ι) : Prop :=
  IsSafeSubspace (W.map (projectOutside S))

theorem isDeviolator_iff_isSafeSubspace [Fintype ι] [DecidableEq ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (S : Finset ι) :
    IsDeviolator W S ↔ IsSafeSubspace (W.map (projectOutside S)) :=
  Iff.rfl

/-- Deficiency `δ_W(R) = dim(supportedIn W R) - |R|` of a block set `R` with respect to `W`. -/
noncomputable def deficiency (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (R : Finset ι) : ℤ :=
  (Module.finrank (ZMod 2) (supportedIn W R) : ℤ) - (#R : ℤ)

theorem deficiency_eq_sub (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (R : Finset ι) :
    deficiency W R = (Module.finrank (ZMod 2) (supportedIn W R) : ℤ) - (#R : ℤ) := by
  rw [deficiency]

theorem deficiency_empty (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    deficiency W ∅ = 0 := by
  have hbot : supportedIn W ∅ = ⊥ := by
    ext w; simp only [mem_supportedIn, Finset.notMem_empty, not_false_eq_true, forall_const,
      Submodule.mem_bot]
    constructor
    · rintro ⟨_, h⟩; ext ⟨i, j⟩; exact h i j
    · rintro rfl; exact ⟨W.zero_mem, fun _ _ ↦ rfl⟩
  rw [deficiency, hbot, finrank_bot]
  simp

/-- Supermodularity of `deficiency W`: `δ(R₁ ∪ R₂) + δ(R₁ ∩ R₂) ≥ δ(R₁) + δ(R₂)`. -/
theorem deficiency_supermodular [Finite ι] [Finite κ] [DecidableEq ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (R₁ R₂ : Finset ι) :
    deficiency W R₁ + deficiency W R₂ ≤ deficiency W (R₁ ∪ R₂) + deficiency W (R₁ ∩ R₂) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq (supportedIn W R₁) (supportedIn W R₂)
  rw [supportedIn_inf_right] at hgr
  have hsup := Submodule.finrank_mono (supportedIn_sup_le W R₁ R₂)
  have hcard := Finset.card_union_add_card_inter R₁ R₂
  simp only [deficiency]
  omega

/-- Maximum deficiency `M(W) = max_{R ⊆ ι} δ_W(R)`. -/
noncomputable def maxDeficiency [Fintype ι] (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) : ℤ :=
  (Finset.univ : Finset (Finset ι)).sup' Finset.univ_nonempty (deficiency W)

theorem deficiency_le_maxDeficiency [Fintype ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (R : Finset ι) :
    deficiency W R ≤ maxDeficiency W :=
  Finset.le_sup' (deficiency W) (Finset.mem_univ R)

theorem maxDeficiency_nonneg [Fintype ι] (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    0 ≤ maxDeficiency W := by
  rw [← deficiency_empty W]
  exact deficiency_le_maxDeficiency W ∅

theorem exists_deficiency_eq_maxDeficiency [Fintype ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    ∃ R : Finset ι, deficiency W R = maxDeficiency W := by
  obtain ⟨R, _, hR⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (deficiency W)
  exact ⟨R, hR.symm⟩

/-- `S` is a deviolator of `W` iff no superset of `S` has strictly larger deficiency. -/
theorem isDeviolator_iff_forall_superset [Fintype ι] [Finite κ] [DecidableEq ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (S : Finset ι) :
    IsDeviolator W S ↔ ∀ S' : Finset ι, S ⊆ S' → deficiency W S' ≤ deficiency W S := by
  cases nonempty_fintype κ
  rw [IsDeviolator, isSafeSubspace_iff_forall_supportedIn]
  have hdim_proj : ∀ R : Finset {i : ι // i ∉ S},
      Module.finrank (ZMod 2) (supportedIn (W.map (projectOutside S)) R) +
        Module.finrank (ZMod 2) (supportedIn W S) =
      Module.finrank (ZMod 2) (supportedIn W (S ∪ R.map (Function.Embedding.subtype _))) := by
    intro R
    let R' : Finset ι := R.map (Function.Embedding.subtype _)
    let U : Submodule (ZMod 2) (ι × κ → ZMod 2) := supportedIn W (S ∪ R')
    let φ : U →ₗ[ZMod 2] ({i : ι // i ∉ S} × κ → ZMod 2) := (projectOutside S).comp U.subtype
    have hker : Module.finrank (ZMod 2) (LinearMap.ker φ) =
        Module.finrank (ZMod 2) (supportedIn W S) := by
      refine LinearEquiv.finrank_eq
        { toFun := fun w ↦ ⟨w.1.1, w.1.2.1, fun i hi j ↦ congrFun w.2 (⟨i, hi⟩, j)⟩
          invFun := fun w ↦ ⟨⟨w.1, w.2.1, fun i hi j ↦
              w.2.2 i (fun h ↦ hi (Finset.mem_union_left _ h)) j⟩,
            by ext ⟨⟨i, hi⟩, j⟩; exact w.2.2 i hi j⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hrange : LinearMap.range φ = supportedIn (W.map (projectOutside S)) R := by
      ext v
      simp only [LinearMap.mem_range, mem_supportedIn, Submodule.mem_map, Subtype.exists]
      constructor
      · rintro ⟨w, ⟨hwW, hwsupp⟩, rfl⟩
        refine ⟨⟨w, hwW, rfl⟩, fun ⟨i, hiS⟩ hiR j ↦ ?_⟩
        apply hwsupp i _ j
        simp only [Finset.mem_union, R', Finset.mem_map, Function.Embedding.coe_subtype,
          not_or, not_exists, not_and]
        exact ⟨hiS, fun x hx heq ↦ hiR (by cases heq; exact hx)⟩
      · rintro ⟨⟨w, hwW, rfl⟩, hsupp⟩
        refine ⟨w, ⟨hwW, fun i hi j ↦ ?_⟩, rfl⟩
        simp only [Finset.mem_union, R', Finset.mem_map, Function.Embedding.coe_subtype,
          not_or, not_exists, not_and] at hi
        exact hsupp ⟨i, hi.1⟩ (fun h ↦ hi.2 ⟨i, hi.1⟩ h rfl) j
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, hker] at hrn
    exact hrn
  constructor
  · intro h S' hSS'
    let R : Finset {i : ι // i ∉ S} := Finset.univ.filter fun i ↦ i.1 ∈ S'
    have hSR : S ∪ R.map (Function.Embedding.subtype _) = S' := by
      ext i
      simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
        R, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      constructor
      · rintro (hi | ⟨a, _, ha, rfl⟩)
        · exact hSS' hi
        · exact ha
      · intro hi
        by_cases hS : i ∈ S
        · exact Or.inl hS
        · exact Or.inr ⟨i, hS, hi, rfl⟩
    have hdisj : Disjoint S (R.map (Function.Embedding.subtype _)) := by
      rw [Finset.disjoint_left]
      intro i hiS hiR
      obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_map.mp hiR
      exact ha hiS
    have hcard : #S' = #S + #R := by
      rw [← hSR, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    have hd := hdim_proj R
    rw [hSR] at hd
    have hR := h R
    simp only [deficiency]
    omega
  · intro h R
    let R' : Finset ι := R.map (Function.Embedding.subtype _)
    have hdisj : Disjoint S R' := by
      rw [Finset.disjoint_left]
      intro i hiS hiR
      obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_map.mp hiR
      exact ha hiS
    have hcard : #(S ∪ R') = #S + #R := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
    have hdef := h (S ∪ R') Finset.subset_union_left
    have hd := hdim_proj R
    simp only [deficiency] at hdef
    dsimp only [R'] at hdef hcard
    omega

/-- The **closure** `Cl(W)` of a subspace `W ≤ (ι × κ → ZMod 2)`: the intersection of all
deficiency-maximizing block sets, proved below to be the unique minimal deviolator of `W`. -/
noncomputable def closureSubspace [Fintype ι] (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    Finset ι := by
  classical
  let maxers := (Finset.univ : Finset (Finset ι)).filter fun R ↦ deficiency W R = maxDeficiency W
  have hne : maxers.Nonempty := by
    obtain ⟨R, hR⟩ := exists_deficiency_eq_maxDeficiency W
    exact ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_univ R, hR⟩⟩
  exact maxers.inf' hne id

theorem deficiency_closureSubspace [Fintype ι] [Finite κ]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    deficiency W (closureSubspace W) = maxDeficiency W := by
  classical
  have hinter : ∀ R₁ R₂ : Finset ι,
      deficiency W R₁ = maxDeficiency W → deficiency W R₂ = maxDeficiency W →
      deficiency W (R₁ ∩ R₂) = maxDeficiency W := by
    intro R₁ R₂ h1 h2
    have hsup := deficiency_supermodular W R₁ R₂
    have hle1 := deficiency_le_maxDeficiency W (R₁ ∪ R₂)
    have hle2 := deficiency_le_maxDeficiency W (R₁ ∩ R₂)
    omega
  have hfold : ∀ (s : Finset (Finset ι)) (hs : s.Nonempty),
      (∀ R ∈ s, deficiency W R = maxDeficiency W) →
      deficiency W (s.inf' hs id) = maxDeficiency W := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | insert a t ha ih =>
      intro hs hall
      by_cases ht : t.Nonempty
      · rw [Finset.inf'_insert ht]
        exact hinter a (t.inf' ht id) (hall a (Finset.mem_insert_self a t))
          (ih ht fun R hR ↦ hall R (Finset.mem_insert_of_mem hR))
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        simpa using hall a (Finset.mem_singleton_self a)
  unfold closureSubspace
  exact hfold _ _ fun R hR ↦ (Finset.mem_filter.mp hR).2

theorem closureSubspace_subset_of_deficiency_eq [Fintype ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2))
    {R : Finset ι} (hR : deficiency W R = maxDeficiency W) :
    closureSubspace W ⊆ R := by
  classical
  exact Finset.inf'_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ R, hR⟩)

/-- `Cl(W)` is a deviolator of `W`. -/
theorem closureSubspace_isDeviolator [Fintype ι] [Finite κ] [DecidableEq ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    IsDeviolator W (closureSubspace W) := by
  rw [isDeviolator_iff_forall_superset]
  intro S' _
  rw [deficiency_closureSubspace]
  exact deficiency_le_maxDeficiency W S'

/-- **Minimality and uniqueness of closure**:
every deviolator of `W` contains `Cl(W)`. -/
theorem closureSubspace_subset_of_isDeviolator [Fintype ι] [Finite κ] [DecidableEq ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2))
    {S : Finset ι} (hS : IsDeviolator W S) :
    closureSubspace W ⊆ S := by
  have hsup := deficiency_supermodular W S (closureSubspace W)
  have hdev := (isDeviolator_iff_forall_superset W S).mp hS (S ∪ closureSubspace W)
    Finset.subset_union_left
  have hcl := deficiency_closureSubspace W
  have hle := deficiency_le_maxDeficiency W (S ∩ closureSubspace W)
  have hmax : deficiency W (S ∩ closureSubspace W) = maxDeficiency W := by omega
  exact (closureSubspace_subset_of_deficiency_eq W hmax).trans Finset.inter_subset_left

theorem closureSubspace_mono [Fintype ι] [Finite κ]
    {W₁ W₂ : Submodule (ZMod 2) (ι × κ → ZMod 2)} (hW : W₁ ≤ W₂) :
    closureSubspace W₁ ⊆ closureSubspace W₂ := by
  classical
  apply closureSubspace_subset_of_isDeviolator
  exact isSafeSubspace_mono (Submodule.map_mono hW) (closureSubspace_isDeviolator W₂)

/-- Closure `Cl(A)` of an affine subspace `A ⊆ (ι × κ → ZMod 2)`. -/
noncomputable def closureAffine [Fintype ι] [Fintype κ]
    (A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)) : Finset ι :=
  closureSubspace (affineEquations A)

theorem closureAffine_eq_closureSubspace [Fintype ι] [Fintype κ]
    (A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)) :
    closureAffine A = closureSubspace (affineEquations A) := by
  rw [closureAffine]

@[simp] theorem closureAffine_top [Fintype ι] [Fintype κ] :
    closureAffine (⊤ : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)) = ∅ := by
  classical
  apply Finset.subset_empty.mp
  apply closureSubspace_subset_of_isDeviolator
  rw [affineEquations_top, IsDeviolator, Submodule.map_bot]
  intro U hU
  have : U = ⊥ := le_bot_iff.mp hU
  subst this; simp

/-- `Cl` is antitone on affine subspaces. -/
theorem closureAffine_mono [Fintype ι] [Fintype κ]
    {A B : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)} (hBA : B ≤ A) :
    closureAffine A ⊆ closureAffine B :=
  closureSubspace_mono (affineEquations_antitone hBA)

/-- Express `affineEquations (restrictAffine A S y)` as the projection `projectOutside S`
applied to `affineEquations A` whenever `y` is extendable for `A`. -/
theorem affineEquations_restrictAffine [Fintype ι] [Fintype κ] [DecidableEq ι]
    {A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)}
    {S : Finset ι} {y : S → κ → ZMod 2} (hext : IsExtendable A S y) :
    affineEquations (restrictAffine A S y) = (affineEquations A).map (projectOutside S) := by
  obtain ⟨x₀', hx₀'⟩ := isExtendable_iff_restrictAffine_nonempty.mp hext
  let x₀ : ι × κ → ZMod 2 := combineBlocks S y x₀'
  have hx₀A : x₀ ∈ A := (mem_restrictAffine (A := A) (S := S) (y := y)).mp hx₀'
  have hx₀y : x₀ ∈ blockCylinder S y := combineBlocks_mem_blockCylinder y x₀'
  have hx₀'_eq : x₀' = restrictOutside S x₀ := (restrictOutside_combineBlocks y x₀').symm
  have hx₀'_mem : x₀' ∈ restrictAffine A S y := hx₀'
  apply le_antisymm
  · -- Equivalently show `dotOrth ((affineEquations A).map (projectOutside S))` lies in
    -- `(restrictAffine A S y).direction` via double orthogonal complement.
    have hdir : dotOrth ((affineEquations A).map (projectOutside S)) ≤
        (restrictAffine A S y).direction := by
      intro v hv
      rw [mem_dotOrth] at hv
      have hv_ext : combineBlocks S (fun _ _ ↦ 0) v ∈ A.direction := by
        rw [← dotOrth_dotOrth A.direction, mem_dotOrth]
        intro w hw
        have hdot : w ⬝ᵥ combineBlocks S (fun _ _ ↦ 0) v =
            projectOutside S w ⬝ᵥ v := by
          simp only [dotProduct, projectOutside, LinearMap.coe_mk, AddHom.coe_mk,
            Fintype.sum_prod_type]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ i ∈ S)]
          have h1 : ∑ i ∈ Finset.univ.filter (· ∈ S),
              ∑ j : κ, w (i, j) * combineBlocks S (fun _ _ ↦ 0) v (i, j) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
            simp [combineBlocks_mem _ _ (Finset.mem_filter.mp hi).2]
          rw [h1, zero_add]
          symm
          refine Finset.sum_bij (fun i _ ↦ i.1)
            (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
            (fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [combineBlocks_notMem _ _ i.2])
        rw [dotProduct_comm, hdot, dotProduct_comm]
        exact hv (projectOutside S w)
          (Submodule.mem_map_of_mem ((affineEquations_eq_dotOrth A).symm ▸ hw))
      have hmem : v + x₀' ∈ restrictAffine A S y := by
        rw [mem_restrictAffine]
        have hcomb : combineBlocks S y (v + x₀') = combineBlocks S (fun _ _ ↦ 0) v + x₀ := by
          ext ⟨i, j⟩
          by_cases hi : i ∈ S
          · simp [combineBlocks_mem, hi, (mem_blockCylinder.mp hx₀y) ⟨i, hi⟩ j]
          · simp [combineBlocks_notMem, hi, hx₀'_eq, restrictOutside_apply]
        rw [hcomb, ← AffineSubspace.mk'_eq hx₀A]
        exact AffineSubspace.vadd_mem_mk' x₀ hv_ext
      rw [← AffineSubspace.mk'_eq hx₀'_mem, AffineSubspace.mem_mk'] at hmem
      simpa using hmem
    have := dotOrth_antitone hdir
    rw [dotOrth_dotOrth] at this
    rw [affineEquations_eq_dotOrth]
    exact this
  · rintro _ ⟨w, hwA, rfl⟩
    rw [affineEquations_eq_dotOrth, mem_dotOrth]
    intro v hv
    have hmem : v + x₀' ∈ restrictAffine A S y := by
      rw [← AffineSubspace.mk'_eq hx₀'_mem]
      exact AffineSubspace.vadd_mem_mk' x₀' hv
    rw [mem_restrictAffine] at hmem
    have hcomb : combineBlocks S y (v + x₀') - x₀ = combineBlocks S (fun _ _ ↦ 0) v := by
      ext ⟨i, j⟩
      by_cases hi : i ∈ S
      · simp [combineBlocks_mem, hi, (mem_blockCylinder.mp hx₀y) ⟨i, hi⟩ j]
      · simp [combineBlocks_notMem, hi, hx₀'_eq, restrictOutside_apply]
    have hvdir : combineBlocks S (fun _ _ ↦ 0) v ∈ A.direction := by
      rw [← hcomb]
      have := hmem
      rw [← AffineSubspace.mk'_eq hx₀A, AffineSubspace.mem_mk'] at this
      exact this
    rw [SetLike.mem_coe, affineEquations_eq_dotOrth, mem_dotOrth] at hwA
    have h0 := hwA _ hvdir
    have hdot : w ⬝ᵥ combineBlocks S (fun _ _ ↦ 0) v = projectOutside S w ⬝ᵥ v := by
      simp only [dotProduct, projectOutside, LinearMap.coe_mk, AddHom.coe_mk,
        Fintype.sum_prod_type]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ i ∈ S)]
      have h1 : ∑ i ∈ Finset.univ.filter (· ∈ S),
          ∑ j : κ, w (i, j) * combineBlocks S (fun _ _ ↦ 0) v (i, j) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [combineBlocks_mem _ _ (Finset.mem_filter.mp hi).2]
      rw [h1, zero_add]
      symm
      refine Finset.sum_bij (fun i _ ↦ i.1)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [combineBlocks_notMem _ _ i.2])
    rw [← hdot]
    exact h0

/-- **Removing closure makes an affine space safe**: if `y` is an
extendable closure assignment for `A`, then `A_y` is a safe affine subspace. -/
theorem restrictAffine_isSafe_of_extendable [Fintype ι] [Fintype κ] [DecidableEq ι]
    {A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)}
    {y : closureAffine A → κ → ZMod 2} (hext : IsExtendable A (closureAffine A) y) :
    IsSafeAffine (restrictAffine A (closureAffine A) y) := by
  rw [IsSafeAffine, affineEquations_restrictAffine hext]
  exact closureSubspace_isDeviolator (affineEquations A)

end DeviolatorAndClosure

end CslibFrontier.Logics.Propositional.ResLin
