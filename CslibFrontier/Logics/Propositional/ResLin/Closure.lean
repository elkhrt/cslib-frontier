/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ResLin.ClosureBase

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith

/-!
# Amortized Block Closure and Continuity

This module develops the amortized block closure operator `\hat{Cl}` on subspaces and affine
subspaces of `(ι × κ → ZMod 2)`:

- **Amortized closure** (`amortizedClosureSubspace`, `amortizedClosureAffine`) defined via
  lexicographic maximality among maximum-size acceptable block sets.
- **Containment and monotonicity** (`closureSubspace_subset_amortizedClosureSubspace`,
  `amortizedClosureSubspace_mono`, `closureAffine_subset_amortizedClosureAffine`,
  `amortizedClosureAffine_mono`).
- **Standard-basis invariance** (`closure_union_stdBasis_eq`,
  `amortizedClosure_union_stdBasis_eq`).
- **Amortized-closure continuity and safety preservation** (`card_amortizedClosure_insert_le`,
  `closure_eq_of_card_amortizedClosure_insert_eq`, `amortized_closure_continuity_affine`,
  `both_are_nice`).
-/

public section

namespace CslibFrontier.Logics.Propositional.ResLin

open Finset

private local instance instFactTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
open scoped Matrix

/-! ### 4. Amortized Closure and Its Properties -/

section AmortizedClosure

variable {ι κ : Type*}

/-- Exact formula for global acceptable rank: `acceptableRank W univ = dim W - maxDeficiency W`. -/
theorem acceptableRank_univ_eq_sub_maxDeficiency [Fintype ι] [Finite κ]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    (acceptableRank W Finset.univ : ℤ) =
      (Module.finrank (ZMod 2) W : ℤ) - maxDeficiency W := by
  classical
  cases nonempty_fintype κ
  apply le_antisymm
  · obtain ⟨R, hR⟩ := exists_deficiency_eq_maxDeficiency W
    have hmin := acceptableRank_le_min W Finset.univ Rᶜ (Finset.subset_univ Rᶜ)
    have hdual := finrank_iSup_blockDualSpace_add_finrank_supportedIn W Rᶜ
    rw [compl_compl] at hdual
    have hcompl : #(Finset.univ \ Rᶜ) = #R := by
      rw [← Finset.compl_eq_univ_sdiff, compl_compl]
    simp only [deficiency_eq_sub] at hR
    omega
  · obtain ⟨T, -, hT⟩ := exists_subset_acceptableRank_eq W Finset.univ
    have hdual := finrank_iSup_blockDualSpace_add_finrank_supportedIn W T
    have hle := deficiency_le_maxDeficiency W Tᶜ
    have hcompl : #(Finset.univ \ T) = #Tᶜ := by
      rw [← Finset.compl_eq_univ_sdiff]
    simp only [deficiency_eq_sub] at hle
    omega

/-- Adding one element to `Q` increases `acceptableRank W Q` by at most `1`. -/
theorem acceptableRank_insert_le [DecidableEq ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) (Q : Finset ι) (i : ι) :
    acceptableRank W (insert i Q) ≤ acceptableRank W Q + 1 := by
  obtain ⟨S, hSQ, hacc, hcard⟩ := exists_acceptable_card_eq_acceptableRank W (insert i Q)
  have hsub : S.erase i ⊆ Q := by
    intro x hx
    have ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
    exact (Finset.mem_insert.mp (hSQ hxS)).resolve_left hne
  have hle := card_le_acceptableRank hsub (isAcceptable_subset (Finset.erase_subset i S) hacc)
  by_cases hi : i ∈ S
  · have := Finset.card_erase_add_one hi; omega
  · rw [Finset.erase_eq_of_notMem hi] at hle; omega

theorem acceptableRank_mono (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) {Q₁ Q₂ : Finset ι}
    (h : Q₁ ⊆ Q₂) : acceptableRank W Q₁ ≤ acceptableRank W Q₂ := by
  obtain ⟨S, hS, hacc, hcard⟩ := exists_acceptable_card_eq_acceptableRank W Q₁
  rw [← hcard]
  exact card_le_acceptableRank (hS.trans h) hacc

/-- Matroid greedy extension step: if `G ⊆ P` is acceptable with `#G = acceptableRank W P` and
`acceptableRank W (insert i P) = acceptableRank W P + 1` (for `i ∉ P`), then `insert i G` is
acceptable. -/
private theorem isAcceptable_insert_of_rank_succ [Finite ι] [Finite κ] [DecidableEq ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2))
    {P G : Finset ι} {i : ι} (hiP : i ∉ P) (hGP : G ⊆ P) (hGacc : IsAcceptable W G)
    (hGcard : #G = acceptableRank W P)
    (hstep : acceptableRank W (insert i P) = acceptableRank W P + 1) :
    IsAcceptable W (insert i G) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  rw [isAcceptable_iff_rado]
  intro T₁ hT₁
  by_contra hlt
  push Not at hlt
  have hiT₁ : i ∈ T₁ := by
    by_contra hni
    have hsub : T₁ ⊆ G := fun x hx ↦
      (Finset.mem_insert.mp (hT₁ hx)).resolve_left (fun h ↦ hni (h ▸ hx))
    exact absurd ((isAcceptable_iff_rado W G).mp hGacc T₁ hsub) (not_le_of_gt hlt)
  obtain ⟨T₂, hT₂P, hT₂eq⟩ := exists_subset_acceptableRank_eq W P
  let f : Finset ι → ℕ := fun T ↦ Module.finrank (ZMod 2) ↥(⨆ x ∈ T, blockDualSpace W x)
  have hT₂G_acc : #(T₂ ∩ G) ≤ f (T₂ ∩ G) :=
    (isAcceptable_iff_rado W G).mp hGacc (T₂ ∩ G) Finset.inter_subset_right
  have hf_mono : f (T₂ ∩ G) ≤ f T₂ :=
    Submodule.finrank_mono (iSup₂_le fun x hx ↦ le_iSup₂_of_le x (Finset.mem_inter.mp hx).1 le_rfl)
  have hsdiff_le : #(G \ T₂) ≤ #(P \ T₂) :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hGP Subset.rfl)
  have hGsplit : #(T₂ ∩ G) + #(G \ T₂) = #G := by
    rw [Finset.inter_comm]; exact Finset.card_inter_add_card_sdiff G T₂
  have hT₂eq' : acceptableRank W P = f T₂ + #(P \ T₂) := hT₂eq
  have hfT₂ : f T₂ = #(T₂ ∩ G) := by omega
  have hsdiff_eq : #(G \ T₂) = #(P \ T₂) := by omega
  have hPsub : P \ G ⊆ T₂ := by
    have heq_sdiff : G \ T₂ = P \ T₂ :=
      Finset.eq_of_subset_of_card_le (Finset.sdiff_subset_sdiff hGP Subset.rfl)
        (le_of_eq hsdiff_eq.symm)
    intro x hx
    obtain ⟨hxP, hxG⟩ := Finset.mem_sdiff.mp hx
    by_contra hxT₂
    have : x ∈ G \ T₂ := heq_sdiff ▸ Finset.mem_sdiff.mpr ⟨hxP, hxT₂⟩
    exact hxG (Finset.mem_sdiff.mp this).1
  have hT₁₂G : T₁ ∩ T₂ ⊆ G := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_insert.mp (hT₁ hx1)).resolve_left (fun h ↦ hiP (h ▸ hT₂P hx2))
  have hT₁₂_acc : #(T₁ ∩ T₂) ≤ f (T₁ ∩ T₂) :=
    (isAcceptable_iff_rado W G).mp hGacc (T₁ ∩ T₂) hT₁₂G
  -- Submodularity of `f` via Grassmann's formula.
  have hsubmod : f (T₁ ∪ T₂) + f (T₁ ∩ T₂) ≤ f T₁ + f T₂ := by
    let U₁ : Submodule (ZMod 2) (Module.Dual (ZMod 2) W) := ⨆ x ∈ T₁, blockDualSpace W x
    let U₂ : Submodule (ZMod 2) (Module.Dual (ZMod 2) W) := ⨆ x ∈ T₂, blockDualSpace W x
    have hsup_eq : (⨆ x ∈ T₁ ∪ T₂, blockDualSpace W x) = U₁ ⊔ U₂ := by
      apply le_antisymm
      · refine iSup₂_le fun x hx ↦ ?_
        rcases Finset.mem_union.mp hx with h | h
        · exact le_sup_of_le_left (le_iSup₂_of_le x h le_rfl)
        · exact le_sup_of_le_right (le_iSup₂_of_le x h le_rfl)
      · exact sup_le (iSup₂_le fun x hx ↦ le_iSup₂_of_le x (Finset.mem_union_left _ hx) le_rfl)
          (iSup₂_le fun x hx ↦ le_iSup₂_of_le x (Finset.mem_union_right _ hx) le_rfl)
    have hinf_le : (⨆ x ∈ T₁ ∩ T₂, blockDualSpace W x) ≤ U₁ ⊓ U₂ :=
      iSup₂_le fun x hx ↦ le_inf
        (le_iSup₂_of_le x (Finset.mem_inter.mp hx).1 le_rfl)
        (le_iSup₂_of_le x (Finset.mem_inter.mp hx).2 le_rfl)
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
    have hle_inf := Submodule.finrank_mono hinf_le
    change Module.finrank (ZMod 2) ↥(⨆ x ∈ T₁ ∪ T₂, blockDualSpace W x) +
      Module.finrank (ZMod 2) ↥(⨆ x ∈ T₁ ∩ T₂, blockDualSpace W x) ≤
      Module.finrank (ZMod 2) U₁ + Module.finrank (ZMod 2) U₂
    rw [hsup_eq]; omega
  -- Bound `#((insert i P) \ (T₁ ∪ T₂))` using `T₁ ∪ (T₂ ∩ G) ⊆ insert i G`.
  have hsdiff_sub : (insert i P) \ (T₁ ∪ T₂) ⊆ (insert i G) \ (T₁ ∪ (T₂ ∩ G)) := by
    intro x hx
    obtain ⟨hxP, hxn⟩ := Finset.mem_sdiff.mp hx
    rw [Finset.mem_union, not_or] at hxn
    have hne : x ≠ i := fun h ↦ hxn.1 (h ▸ hiT₁)
    have hxP' : x ∈ P := (Finset.mem_insert.mp hxP).resolve_left hne
    have hxG : x ∈ G := by
      by_contra hnxG
      exact hxn.2 (hPsub (Finset.mem_sdiff.mpr ⟨hxP', hnxG⟩))
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hxG, ?_⟩
    rw [Finset.mem_union, not_or]
    exact ⟨hxn.1, fun h ↦ hxn.2 (Finset.mem_inter.mp h).1⟩
  have hT₁₂_inter_eq : T₁ ∩ (T₂ ∩ G) = T₁ ∩ T₂ := by
    ext x; simp only [Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, hT₁₂G (Finset.mem_inter.mpr ⟨h1, h2⟩)⟩
  have hUsub : T₁ ∪ (T₂ ∩ G) ⊆ insert i G :=
    Finset.union_subset hT₁ (Finset.inter_subset_right.trans (Finset.subset_insert i G))
  have hcard_U := Finset.card_union_add_card_inter T₁ (T₂ ∩ G)
  rw [hT₁₂_inter_eq] at hcard_U
  have hcard_sdiff_U := Finset.card_sdiff_add_card_eq_card hUsub
  have hiG : i ∉ G := fun h ↦ hiP (hGP h)
  have hcard_insG : #(insert i G) = #G + 1 := Finset.card_insert_of_notMem hiG
  have hcard_bound := Finset.card_le_card hsdiff_sub
  have hT₁₂_subP : T₁ ∪ T₂ ⊆ insert i P :=
    Finset.union_subset (hT₁.trans (Finset.insert_subset_insert i hGP))
      (hT₂P.trans (Finset.subset_insert i P))
  have hrank_le : acceptableRank W (insert i P) ≤ f (T₁ ∪ T₂) + #((insert i P) \ (T₁ ∪ T₂)) :=
    acceptableRank_le_min W (insert i P) (T₁ ∪ T₂) hT₁₂_subP
  have hlt' : f T₁ < #T₁ := hlt
  omega

/-- The **amortized closure** $\widehat{\mathrm{Cl}}(W)$ of a subspace `W ≤ (ι × κ → ZMod 2)`:
the matroid greedy basis in the linear order on `ι`, proved below to be the unique
lexicographically largest acceptable block set. -/
noncomputable def amortizedClosureSubspace [Fintype ι] [LinearOrder ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦
    acceptableRank W (insert i (Finset.univ.filter (· < i))) =
      acceptableRank W (Finset.univ.filter (· < i)) + 1

private theorem amortizedClosureSubspace_prefix_props [Fintype ι] [Finite κ] [LinearOrder ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    ∀ k : ℕ, ∀ P : Finset ι, #P = k → (∀ x ∈ P, ∀ y < x, y ∈ P) →
      IsAcceptable W (amortizedClosureSubspace W ∩ P) ∧
      #(amortizedClosureSubspace W ∩ P) = acceptableRank W P := by
  classical
  intro k
  induction k with
  | zero =>
    intro P hP _
    have hPe : P = ∅ := Finset.card_eq_zero.mp hP
    subst hPe
    refine ⟨?_, ?_⟩
    · simp only [Finset.inter_empty]
      exact (isAcceptable_iff_rado W ∅).mpr fun T hT ↦ by simp [Finset.subset_empty.mp hT]
    · simp [acceptableRank_empty]
  | succ k ih =>
    intro P hP hdown
    have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    let m : ι := P.max' hPne
    have hmP : m ∈ P := Finset.max'_mem P hPne
    let P' : Finset ι := P.erase m
    have hP'_eq : P' = Finset.univ.filter (· < m) := by
      ext x
      simp only [P', Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hxP⟩
        exact lt_of_le_of_ne (Finset.le_max' P x hxP) hne
      · intro hlt
        exact ⟨ne_of_lt hlt, hdown m hmP x hlt⟩
    have hP_eq : P = insert m P' := (Finset.insert_erase hmP).symm
    have hm_not : m ∉ P' := Finset.notMem_erase m P
    have hP'_card : #P' = k := by
      have hcard := Finset.card_erase_add_one hmP
      change #P' + 1 = #P at hcard
      omega
    have hP'_down : ∀ x ∈ P', ∀ y < x, y ∈ P' := by
      intro x hx y hy
      rw [hP'_eq, Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hy.trans hx.2⟩
    obtain ⟨hacc', hcard'⟩ := ih P' hP'_card hP'_down
    by_cases hstep : acceptableRank W (insert m P') = acceptableRank W P' + 1
    · have hm_in : m ∈ amortizedClosureSubspace W := by
        simp only [amortizedClosureSubspace, Finset.mem_filter, Finset.mem_univ, true_and, ← hP'_eq]
        exact hstep
      have hinter_eq : amortizedClosureSubspace W ∩ P =
          insert m (amortizedClosureSubspace W ∩ P') := by
        rw [hP_eq, Finset.inter_insert_of_mem hm_in]
      rw [hinter_eq, hP_eq]
      refine ⟨isAcceptable_insert_of_rank_succ W hm_not Finset.inter_subset_right hacc' hcard'
        hstep, ?_⟩
      rw [Finset.card_insert_of_notMem (fun h ↦ hm_not (Finset.mem_inter.mp h).2), hcard', hstep]
    · have hm_not_in : m ∉ amortizedClosureSubspace W := by
        simp only [amortizedClosureSubspace, Finset.mem_filter, Finset.mem_univ, true_and, ← hP'_eq]
        exact hstep
      have hrank_eq : acceptableRank W (insert m P') = acceptableRank W P' := by
        have h1 := acceptableRank_mono W (Finset.subset_insert m P')
        have h2 := acceptableRank_insert_le W P' m
        omega
      have hinter_eq : amortizedClosureSubspace W ∩ P = amortizedClosureSubspace W ∩ P' := by
        rw [hP_eq, Finset.inter_insert_of_notMem hm_not_in]
      rw [hinter_eq, hP_eq, hrank_eq]
      exact ⟨hacc', hcard'⟩

/-- `amortizedClosureSubspace W` is acceptable for `W`. -/
theorem amortizedClosureSubspace_isAcceptable [Fintype ι] [Finite κ] [LinearOrder ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    IsAcceptable W (amortizedClosureSubspace W) := by
  have h := amortizedClosureSubspace_prefix_props W (Fintype.card ι) Finset.univ rfl
    (fun _ _ _ _ ↦ Finset.mem_univ _)
  simpa using h.1

/-- The cardinality of `amortizedClosureSubspace W` equals `acceptableRank W univ`. -/
theorem card_amortizedClosureSubspace [Fintype ι] [Finite κ] [LinearOrder ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    #(amortizedClosureSubspace W) = acceptableRank W Finset.univ := by
  have h := amortizedClosureSubspace_prefix_props W (Fintype.card ι) Finset.univ rfl
    (fun _ _ _ _ ↦ Finset.mem_univ _)
  simpa using h.2

/-- **Lexicographic maximality of `amortizedClosureSubspace W`**:
for every acceptable set `T` with `T ≠ amortizedClosureSubspace W`, at the smallest element
`i` of the symmetric difference, `i ∈ amortizedClosureSubspace W` and `i ∉ T`. -/
theorem amortizedClosureSubspace_lex_largest [Fintype ι] [Finite κ] [LinearOrder ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2))
    {T : Finset ι} (hT : IsAcceptable W T) (hne : T ≠ amortizedClosureSubspace W) :
    ∃ i ∈ amortizedClosureSubspace W, i ∉ T ∧
      ∀ j < i, (j ∈ T ↔ j ∈ amortizedClosureSubspace W) := by
  classical
  let D : Finset ι := symmDiff T (amortizedClosureSubspace W)
  have hDne : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hne (symmDiff_eq_bot.mp he)
  let i : ι := D.min' hDne
  have hiD : i ∈ D := Finset.min'_mem D hDne
  have hagree : ∀ j < i, (j ∈ T ↔ j ∈ amortizedClosureSubspace W) := by
    intro j hj
    have hjD : j ∉ D := fun h ↦ not_le_of_gt hj (Finset.min'_le D j h)
    have h' : (j ∈ T → j ∈ amortizedClosureSubspace W) ∧
        (j ∈ amortizedClosureSubspace W → j ∈ T) := by
      simpa only [D, Finset.mem_symmDiff, not_or, not_and, not_not] using hjD
    exact ⟨h'.1, h'.2⟩
  let pre : Finset ι := Finset.univ.filter (· < i)
  have hprefix_eq : T ∩ pre = amortizedClosureSubspace W ∩ pre := by
    ext j
    simp only [pre, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hagree j h2).mp h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨(hagree j h2).mpr h1, h2⟩⟩
  have hprefix_card : #(amortizedClosureSubspace W ∩ pre) = acceptableRank W pre :=
    (amortizedClosureSubspace_prefix_props W #pre pre rfl
      (fun x hx y hy ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hy.trans (Finset.mem_filter.mp hx).2⟩)).2
  rcases Finset.mem_symmDiff.mp hiD with ⟨hiT, hiCl⟩ | ⟨hiCl, hiT⟩
  · exfalso
    have hsub : insert i (T ∩ pre) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hiT
      · exact (Finset.mem_inter.mp hx').1
    have hacc_ins : IsAcceptable W (insert i (T ∩ pre)) :=
      isAcceptable_subset hsub hT
    have hcard_ins : #(insert i (T ∩ pre)) = acceptableRank W pre + 1 := by
      rw [hprefix_eq, Finset.card_insert_of_notMem (by simp [pre]), hprefix_card]
    have hle1 : acceptableRank W pre + 1 ≤ acceptableRank W (insert i pre) := by
      rw [← hcard_ins]
      exact card_le_acceptableRank
        (Finset.insert_subset_insert i Finset.inter_subset_right) hacc_ins
    have hle2 := acceptableRank_insert_le W pre i
    have hi_in : i ∈ amortizedClosureSubspace W := by
      simp only [amortizedClosureSubspace, Finset.mem_filter, Finset.mem_univ, true_and]
      change acceptableRank W (insert i pre) = acceptableRank W pre + 1
      omega
    exact hiCl hi_in
  · exact ⟨i, hiCl, hiT, hagree⟩

/-- **Closure is contained in amortized closure**: `Cl(W) ⊆ \hat{Cl}(W)` (in fact, `Cl(W) ⊆ S` for
-- every maximum-size
acceptable set `S`). -/
theorem closureSubspace_subset_of_acceptable_max [Fintype ι] [Finite κ]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2))
    {S : Finset ι} (hacc : IsAcceptable W S) (hcard : #S = acceptableRank W Finset.univ) :
    closureSubspace W ⊆ S := by
  classical
  cases nonempty_fintype κ
  let R := closureSubspace W
  have hS_sdiff : #(S \ R) ≤
      Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) (supportedIn W R) := by
    have hacc' := isAcceptable_subset (Finset.sdiff_subset (s := S) (t := R)) hacc
    have hle := (isAcceptable_iff_rado W (S \ R)).mp hacc' (S \ R) Subset.rfl
    have hmono : (⨆ i ∈ S \ R, blockDualSpace W i) ≤ ⨆ i ∈ Rᶜ, blockDualSpace W i :=
      iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2) le_rfl
    have hdim := Submodule.finrank_mono hmono
    have hdual := finrank_iSup_blockDualSpace_add_finrank_supportedIn W Rᶜ
    rw [compl_compl] at hdual
    omega
  have hrank := acceptableRank_univ_eq_sub_maxDeficiency W
  have hdef : deficiency W R = maxDeficiency W := deficiency_closureSubspace W
  have hsplit := Finset.card_inter_add_card_sdiff S R
  have hle_R : #(S ∩ R) ≤ #R := Finset.card_le_card Finset.inter_subset_right
  have hleW : Module.finrank (ZMod 2) (supportedIn W R) ≤ Module.finrank (ZMod 2) W :=
    Submodule.finrank_mono fun _ hw ↦ (mem_supportedIn.mp hw).1
  simp only [deficiency_eq_sub] at hdef
  have heq : #(S ∩ R) = #R := by omega
  have hRsub : R ⊆ S ∩ R := by
    have := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (le_of_eq heq.symm)
    rw [this]
  exact hRsub.trans Finset.inter_subset_left

theorem closureSubspace_subset_amortizedClosureSubspace [Fintype ι] [Finite κ] [LinearOrder ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    closureSubspace W ⊆ amortizedClosureSubspace W :=
  closureSubspace_subset_of_acceptable_max W (amortizedClosureSubspace_isAcceptable W)
    (card_amortizedClosureSubspace W)

/-- **One-step rank monotonicity of `acceptableRank`**: adding a single vector to `W` cannot
decrease `acceptableRank W (insert i Q) - acceptableRank W Q`. -/
private theorem acceptableRank_step_mono_codim_one [Finite ι] [Finite κ] [DecidableEq ι]
    {W₁ W₂ : Submodule (ZMod 2) (ι × κ → ZMod 2)} (hW : W₁ ≤ W₂)
    (Q : Finset ι) (i : ι) (hiQ : i ∉ Q) :
    acceptableRank W₁ (insert i Q) - acceptableRank W₁ Q ≤
      acceptableRank W₂ (insert i Q) - acceptableRank W₂ Q := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have h1_ge := acceptableRank_mono W₁ (Finset.subset_insert i Q)
  have h1_le := acceptableRank_insert_le W₁ Q i
  have h2_ge := acceptableRank_mono W₂ (Finset.subset_insert i Q)
  have h2_le := acceptableRank_insert_le W₂ Q i
  by_cases h2 : acceptableRank W₂ (insert i Q) = acceptableRank W₂ Q
  · -- Show `acceptableRank W₁ (insert i Q) = acceptableRank W₁ Q`.
    obtain ⟨T₁, hT₁ins, hT₁eq⟩ := exists_subset_acceptableRank_eq W₂ (insert i Q)
    obtain ⟨T₂, hT₂Q, hT₂eq⟩ := exists_subset_acceptableRank_eq W₁ Q
    let f₁ : Finset ι → ℕ := fun T ↦ Module.finrank (ZMod 2) ↥(⨆ x ∈ T, blockDualSpace W₁ x)
    let f₂ : Finset ι → ℕ := fun T ↦ Module.finrank (ZMod 2) ↥(⨆ x ∈ T, blockDualSpace W₂ x)
    -- First, `i ∈ T₁`.
    have hiT₁ : i ∈ T₁ := by
      by_contra hni
      have hT₁Q : T₁ ⊆ Q := fun x hx ↦
        (Finset.mem_insert.mp (hT₁ins hx)).resolve_left (fun h ↦ hni (h ▸ hx))
      have hsdiff : #((insert i Q) \ T₁) = #(Q \ T₁) + 1 := by
        have : (insert i Q) \ T₁ = insert i (Q \ T₁) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxQ, hxn⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxQ, hxn⟩
          · rintro (rfl | ⟨hxQ, hxn⟩)
            · exact ⟨Or.inl rfl, hni⟩
            · exact ⟨Or.inr hxQ, hxn⟩
        rw [this, Finset.card_insert_of_notMem (fun h ↦ hiQ (Finset.mem_sdiff.mp h).1)]
      have hle : acceptableRank W₂ Q ≤ f₂ T₁ + #(Q \ T₁) := acceptableRank_le_min W₂ Q T₁ hT₁Q
      have hT₁eq' : acceptableRank W₂ (insert i Q) = f₂ T₁ + #((insert i Q) \ T₁) := hT₁eq
      omega
    -- Second, `f₂ T - f₁ T` is monotone in `T`.
    have hΔ_mono : ∀ A B : Finset ι, A ⊆ B → f₂ A + f₁ B ≤ f₁ A + f₂ B := by
      intro A B hAB
      have hA₁ := finrank_iSup_blockDualSpace_add_finrank_supportedIn W₁ A
      have hA₂ := finrank_iSup_blockDualSpace_add_finrank_supportedIn W₂ A
      have hB₁ := finrank_iSup_blockDualSpace_add_finrank_supportedIn W₁ B
      have hB₂ := finrank_iSup_blockDualSpace_add_finrank_supportedIn W₂ B
      have hleA : Module.finrank (ZMod 2) (supportedIn W₁ Aᶜ) ≤
          Module.finrank (ZMod 2) (supportedIn W₂ Aᶜ) :=
        Submodule.finrank_mono (supportedIn_mono hW Subset.rfl)
      have hleB : Module.finrank (ZMod 2) (supportedIn W₁ Bᶜ) ≤
          Module.finrank (ZMod 2) (supportedIn W₂ Bᶜ) :=
        Submodule.finrank_mono (supportedIn_mono hW Subset.rfl)
      have hgap : Module.finrank (ZMod 2) (supportedIn W₂ Bᶜ) -
          Module.finrank (ZMod 2) (supportedIn W₁ Bᶜ) ≤
          Module.finrank (ZMod 2) (supportedIn W₂ Aᶜ) -
          Module.finrank (ZMod 2) (supportedIn W₁ Aᶜ) := by
        have hcomp : Bᶜ ⊆ Aᶜ := Finset.compl_subset_compl.mpr hAB
        have hinter : supportedIn W₁ Aᶜ ⊓ supportedIn W₂ Bᶜ = supportedIn W₁ Bᶜ := by
          ext w; simp only [Submodule.mem_inf, mem_supportedIn]
          exact ⟨fun ⟨⟨h1, _⟩, ⟨_, hs⟩⟩ ↦ ⟨h1, hs⟩,
            fun ⟨h1, hs⟩ ↦ ⟨⟨h1, fun x hx j ↦ hs x (fun h ↦ hx (hcomp h)) j⟩, ⟨hW h1, hs⟩⟩⟩
        have hsup_le : supportedIn W₁ Aᶜ ⊔ supportedIn W₂ Bᶜ ≤ supportedIn W₂ Aᶜ :=
          sup_le (supportedIn_mono hW Subset.rfl) (supportedIn_mono le_rfl hcomp)
        have hgr := Submodule.finrank_sup_add_finrank_inf_eq (supportedIn W₁ Aᶜ) (supportedIn W₂ Bᶜ)
        rw [hinter] at hgr
        have hmono := Submodule.finrank_mono hsup_le
        omega
      have hA₁' : f₁ A + Module.finrank (ZMod 2) (supportedIn W₁ Aᶜ) =
          Module.finrank (ZMod 2) W₁ := hA₁
      have hA₂' : f₂ A + Module.finrank (ZMod 2) (supportedIn W₂ Aᶜ) =
          Module.finrank (ZMod 2) W₂ := hA₂
      have hB₁' : f₁ B + Module.finrank (ZMod 2) (supportedIn W₁ Bᶜ) =
          Module.finrank (ZMod 2) W₁ := hB₁
      have hB₂' : f₂ B + Module.finrank (ZMod 2) (supportedIn W₂ Bᶜ) =
          Module.finrank (ZMod 2) W₂ := hB₂
      omega
    -- Submodularity of `f₁`: `f₁ (T₁ ∪ T₂) + f₁ (T₁ ∩ T₂) ≤ f₁ T₁ + f₁ T₂`.
    have hsubmod : f₁ (T₁ ∪ T₂) + f₁ (T₁ ∩ T₂) ≤ f₁ T₁ + f₁ T₂ := by
      let U₁ : Submodule (ZMod 2) (Module.Dual (ZMod 2) W₁) := ⨆ x ∈ T₁, blockDualSpace W₁ x
      let U₂ : Submodule (ZMod 2) (Module.Dual (ZMod 2) W₁) := ⨆ x ∈ T₂, blockDualSpace W₁ x
      have hsup_eq : (⨆ x ∈ T₁ ∪ T₂, blockDualSpace W₁ x) = U₁ ⊔ U₂ := by
        apply le_antisymm
        · refine iSup₂_le fun x hx ↦ ?_
          rcases Finset.mem_union.mp hx with h | h
          · exact le_sup_of_le_left (le_iSup₂_of_le x h le_rfl)
          · exact le_sup_of_le_right (le_iSup₂_of_le x h le_rfl)
        · exact sup_le (iSup₂_le fun x hx ↦ le_iSup₂_of_le x (Finset.mem_union_left _ hx) le_rfl)
            (iSup₂_le fun x hx ↦ le_iSup₂_of_le x (Finset.mem_union_right _ hx) le_rfl)
      have hinf_le : (⨆ x ∈ T₁ ∩ T₂, blockDualSpace W₁ x) ≤ U₁ ⊓ U₂ :=
        iSup₂_le fun x hx ↦ le_inf
          (le_iSup₂_of_le x (Finset.mem_inter.mp hx).1 le_rfl)
          (le_iSup₂_of_le x (Finset.mem_inter.mp hx).2 le_rfl)
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
      have hle_inf := Submodule.finrank_mono hinf_le
      change Module.finrank (ZMod 2) ↥(⨆ x ∈ T₁ ∪ T₂, blockDualSpace W₁ x) +
        Module.finrank (ZMod 2) ↥(⨆ x ∈ T₁ ∩ T₂, blockDualSpace W₁ x) ≤
        Module.finrank (ZMod 2) U₁ + Module.finrank (ZMod 2) U₂
      rw [hsup_eq]; omega
    -- Cardinality identity for complements.
    have hcard_eq : #((insert i Q) \ (T₁ ∪ T₂)) + #(Q \ (T₁ ∩ T₂)) =
        #((insert i Q) \ T₁) + #(Q \ T₂) := by
      have h1 : #((insert i Q) \ (T₁ ∪ T₂)) + #(T₁ ∪ T₂) = #(insert i Q) :=
        Finset.card_sdiff_add_card_eq_card
          (Finset.union_subset hT₁ins (hT₂Q.trans (Finset.subset_insert i Q)))
      have h2 : #(Q \ (T₁ ∩ T₂)) + #(T₁ ∩ T₂) = #Q :=
        Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right.trans hT₂Q)
      have h3 : #((insert i Q) \ T₁) + #T₁ = #(insert i Q) :=
        Finset.card_sdiff_add_card_eq_card hT₁ins
      have h4 : #(Q \ T₂) + #T₂ = #Q := Finset.card_sdiff_add_card_eq_card hT₂Q
      have h5 := Finset.card_union_add_card_inter T₁ T₂
      omega
    have hle1 : acceptableRank W₁ (insert i Q) ≤ f₁ (T₁ ∪ T₂) + #((insert i Q) \ (T₁ ∪ T₂)) :=
      acceptableRank_le_min W₁ (insert i Q) (T₁ ∪ T₂)
        (Finset.union_subset hT₁ins (hT₂Q.trans (Finset.subset_insert i Q)))
    have hle2 : acceptableRank W₂ Q ≤ f₂ (T₁ ∩ T₂) + #(Q \ (T₁ ∩ T₂)) :=
      acceptableRank_le_min W₂ Q (T₁ ∩ T₂) (Finset.inter_subset_right.trans hT₂Q)
    have hΔ := hΔ_mono (T₁ ∩ T₂) T₁ Finset.inter_subset_left
    have hT₁eq' : acceptableRank W₂ (insert i Q) = f₂ T₁ + #((insert i Q) \ T₁) := hT₁eq
    have hT₂eq' : acceptableRank W₁ Q = f₁ T₂ + #(Q \ T₂) := hT₂eq
    omega
  · omega

/-- **Amortized closure monotonicity**:
if `W₁ ≤ W₂`, then `\hat{Cl}(W₁) ⊆ \hat{Cl}(W₂)`. -/
theorem amortizedClosureSubspace_mono [Fintype ι] [Finite κ] [LinearOrder ι]
    {W₁ W₂ : Submodule (ZMod 2) (ι × κ → ZMod 2)} (hW : W₁ ≤ W₂) :
    amortizedClosureSubspace W₁ ⊆ amortizedClosureSubspace W₂ := by
  classical
  intro i hi
  simp only [amortizedClosureSubspace, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hm := acceptableRank_step_mono_codim_one hW (Finset.univ.filter (· < i)) i (by simp)
  have hle := acceptableRank_insert_le W₂ (Finset.univ.filter (· < i)) i
  have hge := acceptableRank_mono W₂ (Finset.subset_insert i (Finset.univ.filter (· < i)))
  omega

/-- Amortized closure `\hat{Cl}(A)` of an affine subspace `A ⊆ (ι × κ → ZMod 2)`. -/
noncomputable def amortizedClosureAffine [Fintype ι] [Fintype κ] [LinearOrder ι]
    (A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)) : Finset ι :=
  amortizedClosureSubspace (affineEquations A)

theorem amortizedClosureAffine_eq_subspace [Fintype ι] [Fintype κ] [LinearOrder ι]
    (A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)) :
    amortizedClosureAffine A = amortizedClosureSubspace (affineEquations A) := by
  rw [amortizedClosureAffine]

@[simp] theorem amortizedClosureAffine_top [Fintype ι] [Fintype κ] [LinearOrder ι] :
    amortizedClosureAffine (⊤ : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)) = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [amortizedClosureAffine, card_amortizedClosureSubspace]
  have hle := acceptableRank_le_min
    (affineEquations (⊤ : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)))
    Finset.univ Finset.univ Subset.rfl
  have hdual := finrank_iSup_blockDualSpace_add_finrank_supportedIn
    (affineEquations (⊤ : AffineSubspace (ZMod 2) (ι × κ → ZMod 2))) Finset.univ
  have htop : Module.finrank (ZMod 2)
      (affineEquations (⊤ : AffineSubspace (ZMod 2) (ι × κ → ZMod 2))) = 0 := by
    rw [affineEquations_top, finrank_bot]
  rw [htop] at hdual
  simp only [Finset.sdiff_self, Finset.card_empty, add_zero] at hle
  omega

/-- `Cl(A) ⊆ \hat{Cl}(A)` for every affine space `A`. -/
theorem closureAffine_subset_amortizedClosureAffine [Fintype ι] [Fintype κ] [LinearOrder ι]
    (A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)) :
    closureAffine A ⊆ amortizedClosureAffine A := by
  rw [closureAffine_eq_closureSubspace, amortizedClosureAffine_eq_subspace]
  exact closureSubspace_subset_amortizedClosureSubspace (affineEquations A)

/-- `\hat{Cl}` is antitone on affine subspaces. -/
theorem amortizedClosureAffine_mono [Fintype ι] [Fintype κ] [LinearOrder ι]
    {A B : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)} (hBA : B ≤ A) :
    amortizedClosureAffine A ⊆ amortizedClosureAffine B := by
  rw [amortizedClosureAffine_eq_subspace, amortizedClosureAffine_eq_subspace]
  exact amortizedClosureSubspace_mono (affineEquations_antitone hBA)

/-- The subspace spanned by all standard basis vectors in blocks `S ⊆ ι`. -/
noncomputable def blockBasisSpan (S : Finset ι) : Submodule (ZMod 2) (ι × κ → ZMod 2) := by
  classical
  exact Submodule.span (ZMod 2) {v | ∃ i ∈ S, ∃ j : κ, v = Pi.single (i, j) 1}

theorem mem_blockBasisSpan_iff [Finite κ] {S : Finset ι} {w : ι × κ → ZMod 2} :
    w ∈ blockBasisSpan S ↔ ∀ i ∉ S, ∀ j : κ, w (i, j) = 0 := by
  classical
  cases nonempty_fintype κ
  unfold blockBasisSpan
  constructor
  · intro hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i₀, hi₀, j₀, rfl⟩ := hx
      intro i hi j
      have hne : (i, j) ≠ (i₀, j₀) := fun h ↦ hi (Prod.mk.inj h |>.1 ▸ hi₀)
      exact Pi.single_eq_of_ne hne 1
    | zero => intro _ _ _; rfl
    | add x y _ _ hx hy => intro i hi j; simp [hx i hi j, hy i hi j]
    | smul c x _ hx => intro i hi j; simp [hx i hi j]
  · intro hsupp
    have hw : w = ∑ i ∈ S, ∑ j : κ, w (i, j) • Pi.single (i, j) (1 : ZMod 2) := by
      ext ⟨i, j⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      by_cases hi : i ∈ S
      · rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj'.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ ↦ by simp [hi'.symm]
        · intro h; exact absurd hi h
      · rw [hsupp i hi j]
        symm
        refine Finset.sum_eq_zero fun i' hi' ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
        have : i ≠ i' := fun h ↦ hi (h ▸ hi')
        simp [this]
    rw [hw]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, j, rfl⟩)

theorem affineEquations_blockCylinder [Fintype ι] [Fintype κ]
    (S : Finset ι) (y : S → κ → ZMod 2) :
    affineEquations (blockCylinder S y) = blockBasisSpan S := by
  classical
  let x₀ : ι × κ → ZMod 2 := combineBlocks S y 0
  have hx₀ : x₀ ∈ blockCylinder S y := combineBlocks_mem_blockCylinder y 0
  have hdir : (blockCylinder S y).direction = dotOrth (blockBasisSpan S) := by
    ext v
    rw [mem_dotOrth]
    constructor
    · intro hv w hw
      have hv_mem : v + x₀ ∈ blockCylinder S y := by
        rw [← AffineSubspace.mk'_eq hx₀]
        exact AffineSubspace.vadd_mem_mk' x₀ hv
      have hv0 : ∀ i ∈ S, ∀ j : κ, v (i, j) = 0 := by
        intro i hi j
        have h1 := (mem_blockCylinder.mp hv_mem) ⟨i, hi⟩ j
        have h2 := (mem_blockCylinder.mp hx₀) ⟨i, hi⟩ j
        have hsum : v (i, j) + x₀ (i, j) = x₀ (i, j) := h1.trans h2.symm
        exact add_right_cancel (hsum.trans (zero_add _).symm)
      rw [mem_blockBasisSpan_iff] at hw
      rw [dotProduct]
      refine Finset.sum_eq_zero fun ⟨i, j⟩ _ ↦ ?_
      by_cases hi : i ∈ S
      · simp [hv0 i hi j]
      · simp [hw i hi j]
    · intro hv
      have hv_mem : v + x₀ ∈ blockCylinder S y := by
        rw [mem_blockCylinder]
        intro ⟨i, hi⟩ j
        have h0 : v (i, j) = 0 := by
          have hmem : Pi.single (i, j) (1 : ZMod 2) ∈ blockBasisSpan S := by
            rw [mem_blockBasisSpan_iff]
            intro i' hi' j'
            have hne : (i', j') ≠ (i, j) := fun h ↦ hi' (Prod.mk.inj h |>.1 ▸ hi)
            exact Pi.single_eq_of_ne hne 1
          have := hv (Pi.single (i, j) 1) hmem
          simpa [dotProduct_single] using this
        simp [h0, (mem_blockCylinder.mp hx₀) ⟨i, hi⟩ j]
      rw [← AffineSubspace.mk'_eq hx₀, AffineSubspace.mem_mk'] at hv_mem
      simpa using hv_mem
  rw [affineEquations_eq_dotOrth, hdir, dotOrth_dotOrth]

/-- **Closure remains unchanged when fixing all coordinates in `Cl(W)`**. -/
theorem closure_union_stdBasis_eq [Fintype ι] [Finite κ]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    closureSubspace (W ⊔ blockBasisSpan (closureSubspace W)) = closureSubspace W := by
  classical
  let S := closureSubspace W
  apply Finset.Subset.antisymm
  · apply closureSubspace_subset_of_isDeviolator
    have hmap : (W ⊔ blockBasisSpan S).map (projectOutside S) = W.map (projectOutside S) := by
      rw [Submodule.map_sup]
      have hbot : (blockBasisSpan (κ := κ) S).map (projectOutside (κ := κ) S) = ⊥ := by
        rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
        intro w hw
        rw [Submodule.mem_comap, Submodule.mem_bot]
        ext ⟨⟨i, hi⟩, j⟩
        rw [projectOutside_apply]
        exact (mem_blockBasisSpan_iff.mp hw) i hi j
      rw [hbot, sup_bot_eq]
    rw [isDeviolator_iff_isSafeSubspace, hmap]
    exact (isDeviolator_iff_isSafeSubspace W S).mp (closureSubspace_isDeviolator W)
  · exact closureSubspace_mono le_sup_left

/-- **Amortized closure remains unchanged when fixing all coordinates in `Cl(W)`**. -/
theorem amortizedClosure_union_stdBasis_eq [Fintype ι] [Finite κ] [LinearOrder ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2)) :
    amortizedClosureSubspace (W ⊔ blockBasisSpan (closureSubspace W)) =
      amortizedClosureSubspace W := by
  classical
  cases nonempty_fintype κ
  let S := closureSubspace W
  let W' := W ⊔ blockBasisSpan S
  have hsub : amortizedClosureSubspace W ⊆ amortizedClosureSubspace W' :=
    amortizedClosureSubspace_mono le_sup_left
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [card_amortizedClosureSubspace, card_amortizedClosureSubspace]
  -- Compare `acceptableRank W' univ` with `acceptableRank W univ` via `projectOutside S`.
  have hle : acceptableRank W' Finset.univ ≤ acceptableRank W Finset.univ := by
    have hmin := acceptableRank_le_min W' Finset.univ Sᶜ (Finset.subset_univ Sᶜ)
    have hdual := finrank_iSup_blockDualSpace_add_finrank_supportedIn W' Sᶜ
    rw [compl_compl] at hdual
    have hrankW := acceptableRank_univ_eq_sub_maxDeficiency W
    have hdefW : deficiency W S = maxDeficiency W := deficiency_closureSubspace W
    have hcompl : #(Finset.univ \ Sᶜ) = #S := by
      rw [← Finset.compl_eq_univ_sdiff, compl_compl]
    have hproj_eq : Module.finrank (ZMod 2) W' - Module.finrank (ZMod 2) (supportedIn W' S) =
        Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) (supportedIn W S) := by
      have hker_eq : ∀ U : Submodule (ZMod 2) (ι × κ → ZMod 2),
          Module.finrank (ZMod 2) (LinearMap.ker ((projectOutside S).comp U.subtype)) =
            Module.finrank (ZMod 2) (supportedIn U S) := by
        intro U
        refine LinearEquiv.finrank_eq
          { toFun := fun w ↦ ⟨w.1.1, mem_supportedIn.mpr ⟨w.1.2, fun i hi j ↦ by
              have h0 : projectOutside S w.1.1 (⟨i, hi⟩, j) = 0 :=
                congrFun (LinearMap.mem_ker.mp w.2) (⟨i, hi⟩, j)
              rwa [projectOutside_apply] at h0⟩⟩
            invFun := fun w ↦ ⟨⟨w.1, (mem_supportedIn.mp w.2).1⟩, by
              ext ⟨⟨i, hi⟩, j⟩
              simpa [projectOutside_apply] using (mem_supportedIn.mp w.2).2 i hi j⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
      have hrange_eq : ∀ U : Submodule (ZMod 2) (ι × κ → ZMod 2),
          LinearMap.range ((projectOutside S).comp U.subtype) = U.map (projectOutside S) := by
        intro U; ext v; simp
      have hmap : W'.map (projectOutside S) = W.map (projectOutside S) := by
        rw [Submodule.map_sup]
        have hbot : (blockBasisSpan (κ := κ) S).map (projectOutside (κ := κ) S) = ⊥ := by
          rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
          intro w hw
          rw [Submodule.mem_comap, Submodule.mem_bot]
          ext ⟨⟨i, hi⟩, j⟩
          rw [projectOutside_apply]
          exact (mem_blockBasisSpan_iff.mp hw) i hi j
        rw [hbot, sup_bot_eq]
      have hrn1 := LinearMap.finrank_range_add_finrank_ker ((projectOutside S).comp W.subtype)
      have hrn2 := LinearMap.finrank_range_add_finrank_ker ((projectOutside S).comp W'.subtype)
      rw [hrange_eq, hker_eq] at hrn1 hrn2
      rw [hmap] at hrn2
      omega
    have hleW : Module.finrank (ZMod 2) (supportedIn W S) ≤ Module.finrank (ZMod 2) W :=
      Submodule.finrank_mono fun _ hw ↦ (mem_supportedIn.mp hw).1
    have hleW' : Module.finrank (ZMod 2) (supportedIn W' S) ≤ Module.finrank (ZMod 2) W' :=
      Submodule.finrank_mono fun _ hw ↦ (mem_supportedIn.mp hw).1
    simp only [deficiency_eq_sub] at hdefW
    omega
  exact hle

/-- **Amortized closure continuity (Part 1)**: adding one equation increases
`|\hat{Cl}|` by at most `1`. -/
theorem card_amortizedClosure_insert_le [Fintype ι] [Finite κ] [LinearOrder ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2))
    (w : ι × κ → ZMod 2) :
    #(amortizedClosureSubspace (W ⊔ Submodule.span (ZMod 2) {w})) ≤
      #(amortizedClosureSubspace W) + 1 := by
  cases nonempty_fintype κ
  rw [card_amortizedClosureSubspace, card_amortizedClosureSubspace]
  let W' := W ⊔ Submodule.span (ZMod 2) {w}
  have h1 := acceptableRank_univ_eq_sub_maxDeficiency W
  have h2 := acceptableRank_univ_eq_sub_maxDeficiency W'
  have hdim : Module.finrank (ZMod 2) W' ≤ Module.finrank (ZMod 2) W + 1 := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span (ZMod 2) {w})
    have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {w}) ≤ 1 := by
      by_cases hw : w = 0
      · subst hw; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton hw]
    change Module.finrank (ZMod 2) ↥(W ⊔ Submodule.span (ZMod 2) {w}) ≤
      Module.finrank (ZMod 2) W + 1
    omega
  have hmax : maxDeficiency W ≤ maxDeficiency W' := by
    obtain ⟨R, hR⟩ := exists_deficiency_eq_maxDeficiency W
    rw [← hR]
    have hle : deficiency W R ≤ deficiency W' R := by
      simp only [deficiency_eq_sub]
      have : Module.finrank (ZMod 2) (supportedIn W R) ≤
          Module.finrank (ZMod 2) (supportedIn W' R) :=
        Submodule.finrank_mono (supportedIn_mono le_sup_left Subset.rfl)
      omega
    exact hle.trans (deficiency_le_maxDeficiency W' R)
  change acceptableRank W' Finset.univ ≤ acceptableRank W Finset.univ + 1
  omega

/-- **Amortized closure continuity (Part 2)**: if adding one equation increases `|\hat{Cl}|`
by `1`, then `Cl` does not change. -/
theorem closure_eq_of_card_amortizedClosure_insert_eq [Fintype ι] [Finite κ] [LinearOrder ι]
    (W : Submodule (ZMod 2) (ι × κ → ZMod 2))
    (w : ι × κ → ZMod 2)
    (heq : #(amortizedClosureSubspace (W ⊔ Submodule.span (ZMod 2) {w})) =
      #(amortizedClosureSubspace W) + 1) :
    closureSubspace (W ⊔ Submodule.span (ZMod 2) {w}) = closureSubspace W := by
  cases nonempty_fintype κ
  let W' := W ⊔ Submodule.span (ZMod 2) {w}
  rw [card_amortizedClosureSubspace, card_amortizedClosureSubspace] at heq
  have h1 := acceptableRank_univ_eq_sub_maxDeficiency W
  have h2 := acceptableRank_univ_eq_sub_maxDeficiency W'
  have hdim : Module.finrank (ZMod 2) W' ≤ Module.finrank (ZMod 2) W + 1 := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span (ZMod 2) {w})
    have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {w}) ≤ 1 := by
      by_cases hw : w = 0
      · subst hw; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton hw]
    change Module.finrank (ZMod 2) ↥(W ⊔ Submodule.span (ZMod 2) {w}) ≤
      Module.finrank (ZMod 2) W + 1
    omega
  have hdef_le : deficiency W (closureSubspace W) ≤ deficiency W' (closureSubspace W) := by
    simp only [deficiency_eq_sub]
    have : Module.finrank (ZMod 2) (supportedIn W (closureSubspace W)) ≤
        Module.finrank (ZMod 2) (supportedIn W' (closureSubspace W)) :=
      Submodule.finrank_mono (supportedIn_mono le_sup_left Subset.rfl)
    omega
  have hclW := deficiency_closureSubspace W
  have hmax_le := deficiency_le_maxDeficiency W' (closureSubspace W)
  have heq' : acceptableRank W' Finset.univ = acceptableRank W Finset.univ + 1 := heq
  have hmax_eq : maxDeficiency W' = maxDeficiency W := by omega
  have hclW_max : deficiency W' (closureSubspace W) = maxDeficiency W' := by omega
  exact Finset.Subset.antisymm
    (closureSubspace_subset_of_deficiency_eq W' hclW_max)
    (closureSubspace_mono le_sup_left)

/-- Affine-space version of `lem: amortized_closure_continuity`: if `B ⊆ A` with
`codim(B) = codim(A) + 1`, then `|\hat{Cl}(B)| ≤ |\hat{Cl}(A)| + 1`, and equality forces
`Cl(B) = Cl(A)`. -/
theorem amortized_closure_continuity_affine [Fintype ι] [Fintype κ] [LinearOrder ι]
    {A B : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)}
    (hBA : B ≤ A) (hcodim : affineCodim B = affineCodim A + 1) :
    #(amortizedClosureAffine B) ≤ #(amortizedClosureAffine A) + 1 ∧
      (#(amortizedClosureAffine B) = #(amortizedClosureAffine A) + 1 →
        closureAffine B = closureAffine A) := by
  have hle : affineEquations A ≤ affineEquations B := affineEquations_antitone hBA
  have hlt : affineEquations A < affineEquations B := lt_of_le_of_ne hle fun heq ↦ by
    have : affineCodim A = affineCodim B := by
      rw [affineCodim_eq_finrank, affineCodim_eq_finrank, heq]
    omega
  obtain ⟨w, hwB, hwA⟩ := IsConcreteLE.exists_of_lt hlt
  have hBeq : affineEquations B = affineEquations A ⊔ Submodule.span (ZMod 2) {w} := by
    have hsub : affineEquations A ⊔ Submodule.span (ZMod 2) {w} ≤ affineEquations B :=
      sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hwB)
    have hinf : affineEquations A ⊓ Submodule.span (ZMod 2) {w} = ⊥ := by
      rw [eq_bot_iff]; intro u ⟨huA, huw⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at huw
      obtain ⟨c, rfl⟩ := huw
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · exfalso
        apply hwA
        have hmem := (affineEquations A).smul_mem c⁻¹ huA
        rwa [inv_smul_smul₀ hc] at hmem
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq
      (affineEquations A) (Submodule.span (ZMod 2) {w})
    have hw0 : w ≠ 0 := fun h ↦ hwA (h ▸ Submodule.zero_mem _)
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hw0] at hgr
    have hAdim : Module.finrank (ZMod 2) (affineEquations A) = affineCodim A :=
      (affineCodim_eq_finrank A).symm
    have hBdim : Module.finrank (ZMod 2) (affineEquations B) = affineCodim B :=
      (affineCodim_eq_finrank B).symm
    exact (Submodule.eq_of_le_of_finrank_eq hsub (by omega)).symm
  rw [amortizedClosureAffine_eq_subspace, amortizedClosureAffine_eq_subspace,
    closureAffine_eq_closureSubspace, closureAffine_eq_closureSubspace, hBeq]
  exact ⟨card_amortizedClosure_insert_le (affineEquations A) w,
    closure_eq_of_card_amortizedClosure_insert_eq (affineEquations A) w⟩

/-- Simultaneous safety of `A_y` and `B_y`:
if `B ⊆ A` with `codim(B) = codim(A) + 1` and `|\hat{Cl}(B)| = |\hat{Cl}(A)| + 1`, and `y` is
an extendable closure assignment for `A`, then `y` is also extendable for `B`, both `A_y` and
`B_y` are safe affine subspaces, and `codim(B_y) = codim(A_y) + 1`. -/
theorem both_are_nice [Fintype ι] [Fintype κ] [LinearOrder ι]
    {A B : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)}
    (hBA : B ≤ A) (hBne : (B : Set (ι × κ → ZMod 2)).Nonempty)
    (hcodim : affineCodim B = affineCodim A + 1)
    (hClh : #(amortizedClosureAffine B) = #(amortizedClosureAffine A) + 1)
    {y : closureAffine A → κ → ZMod 2} (hext : IsExtendable A (closureAffine A) y) :
    IsExtendable B (closureAffine A) y ∧
      IsSafeAffine (restrictAffine A (closureAffine A) y) ∧
      IsSafeAffine (restrictAffine B (closureAffine A) y) ∧
      affineCodim (restrictAffine B (closureAffine A) y) =
        affineCodim (restrictAffine A (closureAffine A) y) + 1 := by
  have hCl_eq : closureAffine B = closureAffine A :=
    (amortized_closure_continuity_affine hBA hcodim).2 hClh
  have hle : affineEquations A ≤ affineEquations B := affineEquations_antitone hBA
  have hlt : affineEquations A < affineEquations B := lt_of_le_of_ne hle fun heq ↦ by
    have : affineCodim A = affineCodim B := by
      rw [affineCodim_eq_finrank, affineCodim_eq_finrank, heq]
    omega
  obtain ⟨w, hwB, hwA⟩ := IsConcreteLE.exists_of_lt hlt
  have hBeq : affineEquations B = affineEquations A ⊔ Submodule.span (ZMod 2) {w} := by
    have hsub : affineEquations A ⊔ Submodule.span (ZMod 2) {w} ≤ affineEquations B :=
      sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hwB)
    have hinf : affineEquations A ⊓ Submodule.span (ZMod 2) {w} = ⊥ := by
      rw [eq_bot_iff]; intro u ⟨huA, huw⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at huw
      obtain ⟨c, rfl⟩ := huw
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · exfalso
        apply hwA
        have hmem := (affineEquations A).smul_mem c⁻¹ huA
        rwa [inv_smul_smul₀ hc] at hmem
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq
      (affineEquations A) (Submodule.span (ZMod 2) {w})
    have hw0 : w ≠ 0 := fun h ↦ hwA (h ▸ Submodule.zero_mem _)
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hw0] at hgr
    have hAdim : Module.finrank (ZMod 2) (affineEquations A) = affineCodim A :=
      (affineCodim_eq_finrank A).symm
    have hBdim : Module.finrank (ZMod 2) (affineEquations B) = affineCodim B :=
      (affineCodim_eq_finrank B).symm
    exact (Submodule.eq_of_le_of_finrank_eq hsub (by omega)).symm
  -- Crucial step: `w ∉ affineEquations A ⊔ blockBasisSpan (Cl A)`.
  have hw_not_mem : w ∉ affineEquations A ⊔ blockBasisSpan (closureAffine A) := by
    intro hmem
    have hsub : affineEquations B ≤ affineEquations A ⊔ blockBasisSpan (closureAffine A) := by
      rw [hBeq]
      exact sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
    have hclh_sub : amortizedClosureAffine B ⊆
        amortizedClosureSubspace (affineEquations A ⊔ blockBasisSpan (closureAffine A)) := by
      rw [amortizedClosureAffine_eq_subspace]
      exact amortizedClosureSubspace_mono hsub
    rw [closureAffine_eq_closureSubspace, amortizedClosure_union_stdBasis_eq,
      ← amortizedClosureAffine_eq_subspace] at hclh_sub
    have hcard_le := Finset.card_le_card hclh_sub
    omega
  -- Extract a witness `x₀ ∈ A ⊓ blockCylinder (Cl A) y`.
  have hAC_ne : ((A ⊓ blockCylinder (closureAffine A) y : AffineSubspace _ _) :
      Set (ι × κ → ZMod 2)).Nonempty := by
    obtain ⟨x', hx'⟩ := isExtendable_iff_restrictAffine_nonempty.mp hext
    exact ⟨combineBlocks (closureAffine A) y x', mem_restrictAffine.mp hx',
      combineBlocks_mem_blockCylinder y x'⟩
  -- Hence `w ∉ affineEquations (A ⊓ blockCylinder (Cl A) y)`.
  have hEq_inter : affineEquations (A ⊓ blockCylinder (closureAffine A) y) =
      affineEquations A ⊔ blockBasisSpan (closureAffine A) := by
    rw [affineEquations_inf hAC_ne, affineEquations_blockCylinder]
  -- Write `B = A ⊓ affineHyperplane w c` using `x_B ∈ B`.
  obtain ⟨xB, hxB⟩ := hBne
  have hB_as_inter : B = A ⊓ affineHyperplane w (w ⬝ᵥ xB) := by
    ext x
    simp only [AffineSubspace.mem_inf_iff, mem_affineHyperplane]
    rw [mem_affine_iff_dotProduct_eq hxB, mem_affine_iff_dotProduct_eq (hBA hxB), hBeq]
    constructor
    · intro h
      exact ⟨fun u hu ↦ h u (Submodule.mem_sup_left hu),
        h w (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton w)))⟩
    · rintro ⟨hA, hw⟩ u hu
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      rw [add_dotProduct, add_dotProduct, hA u₁ hu₁, smul_dotProduct, smul_dotProduct, hw]
  -- Since `w ∉ affineEquations (A ⊓ C_y)`, `(A ⊓ C_y) ⊓ hyperplane w (w ⬝ᵥ xB)` is nonempty!
  have hextB : IsExtendable B (closureAffine A) y := by
    have hne := affineHyperplane_inter_nonempty_of_notMem hAC_ne
      (hEq_inter ▸ hw_not_mem) (w ⬝ᵥ xB)
    obtain ⟨x, ⟨hxA, hxy⟩, hxw⟩ := hne
    rw [isExtendable_iff_restrictAffine_nonempty]
    refine ⟨restrictOutside (closureAffine A) x, ?_⟩
    rw [SetLike.mem_coe, mem_restrictAffine, combineBlocks_restrictOutside hxy, hB_as_inter]
    exact ⟨hxA, hxw⟩
  have hsafeA : IsSafeAffine (restrictAffine A (closureAffine A) y) :=
    restrictAffine_isSafe_of_extendable hext
  have hsafeB : IsSafeAffine (restrictAffine B (closureAffine A) y) := by
    rw [isSafeAffine_iff, affineEquations_restrictAffine hextB, ← hCl_eq,
      closureAffine_eq_closureSubspace]
    exact (isDeviolator_iff_isSafeSubspace _ _).mp
      (closureSubspace_isDeviolator (affineEquations B))
  -- Finally, `codim(B_y) = codim(A_y) + 1`.
  have hcodim_y : affineCodim (restrictAffine B (closureAffine A) y) =
      affineCodim (restrictAffine A (closureAffine A) y) + 1 := by
    rw [affineCodim_eq_finrank, affineCodim_eq_finrank, affineEquations_restrictAffine hext,
      affineEquations_restrictAffine hextB, hBeq, Submodule.map_sup, Submodule.map_span,
      Set.image_singleton]
    have hnot : projectOutside (closureAffine A) w ∉
        (affineEquations A).map (projectOutside (closureAffine A)) := by
      rintro ⟨u, huA, huw⟩
      apply hw_not_mem
      have hdiff : w - u ∈ blockBasisSpan (closureAffine A) := by
        rw [mem_blockBasisSpan_iff]
        intro i hi j
        have h0 := congrFun huw (⟨i, hi⟩, j)
        rw [projectOutside_apply, projectOutside_apply] at h0
        simp [h0]
      have : w = u + (w - u) := (add_sub_cancel u w).symm
      rw [this]
      exact Submodule.add_mem_sup huA hdiff
    have hinf : (affineEquations A).map (projectOutside (closureAffine A)) ⊓
        Submodule.span (ZMod 2) {projectOutside (closureAffine A) w} = ⊥ := by
      rw [eq_bot_iff]; intro v ⟨hvA, hvw⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hvw
      obtain ⟨c, rfl⟩ := hvw
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · exfalso
        apply hnot
        have hmem := ((affineEquations A).map (projectOutside (closureAffine A))).smul_mem c⁻¹ hvA
        rwa [inv_smul_smul₀ hc] at hmem
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq
      ((affineEquations A).map (projectOutside (closureAffine A)))
      (Submodule.span (ZMod 2) {projectOutside (closureAffine A) w})
    have hw0 : projectOutside (closureAffine A) w ≠ 0 := fun h ↦ hnot (h ▸ Submodule.zero_mem _)
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hw0] at hgr
    exact hgr
  exact ⟨hextB, hsafeA, hsafeB, hcodim_y⟩

end AmortizedClosure

end CslibFrontier.Logics.Propositional.ResLin
