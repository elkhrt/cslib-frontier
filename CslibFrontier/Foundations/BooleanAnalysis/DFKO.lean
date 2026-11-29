module

public import CslibFrontier.Foundations.BooleanAnalysis.BooleanPolyBounds
public import CslibFrontier.Foundations.BooleanAnalysis.Degree

import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Dinur–Friedgut–Kindler–O'Donnell (DFKO) Junta Theorem for Bounded Low-Degree Polynomials

This module proves the Dinur–Friedgut–Kindler–O'Donnell (DFKO) junta approximation theorem from
first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
for every real function `f : (ι → Bool) → ℝ` of polynomial degree at most `D` satisfying
`∀ x, |f x| ≤ 1`, and every `ε > 0`, there is a subset `J : Finset ι` of size
`#J ≤ 2^{13 D + 3} / ε^2` such that the conditional expectation
`f_{⊆ J}(x) = 𝔼_{r}[f(r) | r_J = x_J]` satisfies `𝔼_x[(f x - f_{⊆ J} x)^2] ≤ ε`.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.dfko_junta`: the DFKO junta approximation theorem.
-/

public section

open scoped BigOperators
open Finset Cslib.BitString

namespace CslibFrontier.Foundations.BooleanAnalysis

private lemma finset_inter_union_sdiff' {ι : Type*} [DecidableEq ι] (S J : Finset ι) :
    (S ∩ J) ∪ (S \ J) = S := by
  ext i
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  by_cases hi : i ∈ J <;> simp [hi]

/-! ### Random-Partition Mixing Construction & Fourier Analysis -/

/-- Mix bitstrings `u` and `v` according to subset `J`, partition `b : ι → Fin K`, and selector
`z : Fin K → Bool`: keep `u` on `J` and on blocks `j` with `z j = false`, switch to `v` on
blocks `j` with `z j = true`. -/
private def mixInput {ι : Type*} [DecidableEq ι] {K : ℕ}
    (J : Finset ι) (b : ι → Fin K) (u v : ι → Bool) (z : Fin K → Bool) : ι → Bool :=
  fun i ↦ if i ∈ J then u i else if z (b i) = false then u i else v i

/-- The block of `S \ J` mapped to color `j`. -/
private def colorBlock {ι : Type*} [DecidableEq ι] {K : ℕ}
    (J S : Finset ι) (b : ι → Fin K) (j : Fin K) : Finset ι :=
  (S \ J).filter fun i ↦ b i = j

/-- Colors `j : Fin K` hit by `S \ J`. -/
private def colorSupport {ι : Type*} [DecidableEq ι] {K : ℕ}
    (J S : Finset ι) (b : ι → Fin K) : Finset (Fin K) :=
  (S \ J).image b

private lemma mem_colorSupport_iff {ι : Type*} [DecidableEq ι] {K : ℕ}
    {J S : Finset ι} {b : ι → Fin K} {j : Fin K} :
    j ∈ colorSupport J S b ↔ (colorBlock J S b j).Nonempty := by
  simp only [colorSupport, colorBlock, Finset.mem_image, Finset.Nonempty, Finset.mem_filter]

private lemma card_colorSupport_le {ι : Type*} [DecidableEq ι] {K : ℕ}
    (J S : Finset ι) (b : ι → Fin K) :
    (colorSupport J S b).card ≤ S.card :=
  Finset.card_image_le.trans (Finset.card_le_card Finset.sdiff_subset)

private lemma chi_mixInput {ι : Type*} [DecidableEq ι] {K : ℕ}
    (J S : Finset ι) (b : ι → Fin K) (u v : ι → Bool) (z : Fin K → Bool) :
    chi ℝ S (mixInput J b u v z) =
      chi ℝ (S ∩ J) u *
        ∏ j ∈ colorSupport J S b,
          (((chi ℝ (colorBlock J S b j) u + chi ℝ (colorBlock J S b j) v) / 2) +
            ((chi ℝ (colorBlock J S b j) u - chi ℝ (colorBlock J S b j) v) / 2) *
              chi ℝ {j} z) := by
  conv_lhs => rw [← finset_inter_union_sdiff' S J]
  rw [chi_union disjoint_inf_sdiff]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [mixInput, (Finset.mem_inter.mp hi).2]
  · have hpart : (S \ J) = (colorSupport J S b).biUnion (colorBlock J S b) := by
      ext i
      simp only [colorSupport, colorBlock, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hi; exact ⟨b i, ⟨i, hi, rfl⟩, hi, rfl⟩
      · rintro ⟨_, _, hi, _⟩; exact hi
    have hdisj : Set.PairwiseDisjoint (colorSupport J S b : Set (Fin K)) (colorBlock J S b) := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [colorBlock, Finset.mem_filter] at hi1 hi2
      exact hne (hi1.2.symm.trans hi2.2)
    rw [hpart]
    unfold chi
    rw [Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hblock : ∏ i ∈ colorBlock J S b j, (-1 : ℝ) ^ (mixInput J b u v z i).toNat =
        if z j = false then chi ℝ (colorBlock J S b j) u else chi ℝ (colorBlock J S b j) v := by
      cases hzj : z j <;> simp only [chi, ↓reduceIte, Bool.true_eq_false] <;>
        refine Finset.prod_congr rfl fun i hi ↦ ?_ <;>
        simp only [colorBlock, Finset.mem_filter, Finset.mem_sdiff] at hi <;>
        simp [mixInput, hi.1.2, hi.2, hzj]
    rw [hblock]
    cases hzj : z j <;> simp [chi, hzj] <;> ring

private lemma prod_add_mul_chi {K : ℕ} (L : Finset (Fin K)) (a c : Fin K → ℝ)
    (z : Fin K → Bool) :
    ∏ j ∈ L, (a j + c j * chi ℝ {j} z) =
      ∑ T ∈ L.powerset, ((∏ j ∈ L \ T, a j) * (∏ j ∈ T, c j)) * chi ℝ T z := by
  induction L using Finset.induction_on with
  | empty => simp
  | insert l L hl ih =>
    rw [Finset.prod_insert hl, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_image]
      · congr 1
        · refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hlT : l ∉ T := fun h ↦ hl (Finset.mem_powerset.mp hT h)
          have hsdiff : insert l L \ T = insert l (L \ T) := Finset.insert_sdiff_of_notMem L hlT
          rw [hsdiff, Finset.prod_insert (by simp [hl])]
          ring
        · refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hlT : l ∉ T := fun h ↦ hl (Finset.mem_powerset.mp hT h)
          have hsdiff : insert l L \ insert l T = L \ T := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨hxL, hxn⟩
              rcases hxL with rfl | hxL
              · exact absurd (Or.inl rfl) hxn
              · exact ⟨hxL, fun h ↦ hxn (Or.inr h)⟩
            · rintro ⟨hxL, hxT⟩
              refine ⟨Or.inr hxL, ?_⟩
              rintro (rfl | h)
              · exact hl hxL
              · exact hxT h
          have hchi : chi ℝ {l} z * chi ℝ T z = chi ℝ (insert l T) z := by
            rw [← Finset.singleton_union, chi_union (Finset.disjoint_singleton_left.mpr hlT)]
          rw [hsdiff, Finset.prod_insert hlT]
          calc c l * chi ℝ {l} z * ((∏ j ∈ L \ T, a j) * (∏ j ∈ T, c j) * chi ℝ T z)
              = (∏ j ∈ L \ T, a j) * (c l * ∏ j ∈ T, c j) * (chi ℝ {l} z * chi ℝ T z) := by ring
            _ = (∏ j ∈ L \ T, a j) * (c l * ∏ j ∈ T, c j) * chi ℝ (insert l T) z := by rw [hchi]
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 : l ∉ T₁ := fun h ↦ hl (Finset.mem_powerset.mp hT₁ h)
        have h2 : l ∉ T₂ := fun h ↦ hl (Finset.mem_powerset.mp hT₂ h)
        have := congrArg (fun U ↦ U.erase l) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro U hU1 hU2
      rw [Finset.mem_image] at hU2
      obtain ⟨T, _, rfl⟩ := hU2
      exact hl (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self l T))

private lemma mix_mem_lowDegree {ι : Type*} [Finite ι] [DecidableEq ι] {K D : ℕ}
    (J : Finset ι) (b : ι → Fin K) {g : (ι → Bool) → ℝ} (hg : g ∈ lowDegree ℝ ι D)
    (u v : ι → Bool) :
    (fun z : Fin K → Bool ↦ g (mixInput J b u v z)) ∈ lowDegree ℝ (Fin K) D := by
  have := Fintype.ofFinite ι
  have hfun : (fun z : Fin K → Bool ↦ g (mixInput J b u v z)) =
      ∑ S : Finset ι, fourierCoeff g S • (fun z ↦ chi ℝ S (mixInput J b u v z)) := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (sum_fourierCoeff_mul_chi g _).symm
  rw [hfun]
  refine Submodule.sum_mem _ fun S _ ↦ ?_
  by_cases hS : S.card ≤ D
  · refine Submodule.smul_mem _ _ ?_
    have hchi_eq : (fun z : Fin K → Bool ↦ chi ℝ S (mixInput J b u v z)) =
        ∑ T ∈ (colorSupport J S b).powerset,
          (chi ℝ (S ∩ J) u *
            ((∏ j ∈ colorSupport J S b \ T,
                (chi ℝ (colorBlock J S b j) u + chi ℝ (colorBlock J S b j) v) / 2) *
              (∏ j ∈ T,
                (chi ℝ (colorBlock J S b j) u - chi ℝ (colorBlock J S b j) v) / 2))) •
            chi ℝ T := by
      funext z
      rw [chi_mixInput, prod_add_mul_chi, Finset.mul_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun T _ ↦ by ring
    rw [hchi_eq]
    refine Submodule.sum_mem _ fun T hT ↦ Submodule.smul_mem _ _ ?_
    have hTD : T.card ≤ D :=
      (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans
        ((card_colorSupport_le J S b).trans hS)
    exact lowDegree_mono hTD (chi_mem_lowDegree T)
  · rw [fourierCoeff_eq_zero_of_mem_lowDegree hg (Nat.lt_of_not_ge hS), zero_smul]
    exact Submodule.zero_mem _

/-- Exact formula for the level-1 Fourier coefficient of `z ↦ g(mixInput J b u v z)` at color `j`,
expanded as a sum of characters on `ι ⊕ ι` (encoding `(u, v)` as `Sum.elim u v`). -/
private lemma fourierCoeff_mix_singleton_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (J : Finset ι) (b : ι → Fin K) (g : (ι → Bool) → ℝ) (j : Fin K) (u v : ι → Bool) :
    fourierCoeff (fun z : Fin K → Bool ↦ g (mixInput J b u v z)) {j} =
      ∑ S : Finset ι,
        if j ∈ colorSupport J S b then
          fourierCoeff g S *
            ∑ M ∈ (colorSupport J S b).powerset,
              (((if j ∈ M then (-1 : ℝ) else 1) / (2 : ℝ) ^ (colorSupport J S b).card) *
                chi ℝ ((S \ M.biUnion (colorBlock J S b)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                  (M.biUnion (colorBlock J S b)).map ⟨Sum.inr, Sum.inr_injective⟩)
                  (Sum.elim u v))
        else 0 := by
  have hsingle : ∀ S : Finset ι,
      fourierCoeff (fun z : Fin K → Bool ↦ chi ℝ S (mixInput J b u v z)) {j} =
        if j ∈ colorSupport J S b then
          chi ℝ (S ∩ J) u *
            ((∏ l ∈ (colorSupport J S b).erase j,
                (chi ℝ (colorBlock J S b l) u + chi ℝ (colorBlock J S b l) v) / 2) *
              ((chi ℝ (colorBlock J S b j) u - chi ℝ (colorBlock J S b j) v) / 2))
        else 0 := fun S ↦ by
    have hfun : (fun z : Fin K → Bool ↦ chi ℝ S (mixInput J b u v z)) =
        fun z ↦ ∑ T : Finset (Fin K),
          (if T ⊆ colorSupport J S b then
            chi ℝ (S ∩ J) u *
              ((∏ l ∈ colorSupport J S b \ T,
                  (chi ℝ (colorBlock J S b l) u + chi ℝ (colorBlock J S b l) v) / 2) *
                (∏ l ∈ T,
                  (chi ℝ (colorBlock J S b l) u - chi ℝ (colorBlock J S b l) v) / 2))
          else 0) * chi ℝ T z := by
      funext z
      rw [chi_mixInput, prod_add_mul_chi, Finset.mul_sum]
      symm
      have hite : ∀ T : Finset (Fin K),
          (if T ⊆ colorSupport J S b then
            chi ℝ (S ∩ J) u *
              ((∏ l ∈ colorSupport J S b \ T,
                  (chi ℝ (colorBlock J S b l) u + chi ℝ (colorBlock J S b l) v) / 2) *
                (∏ l ∈ T,
                  (chi ℝ (colorBlock J S b l) u - chi ℝ (colorBlock J S b l) v) / 2))
          else 0) * chi ℝ T z =
          if T ⊆ colorSupport J S b then
            chi ℝ (S ∩ J) u *
              ((∏ l ∈ colorSupport J S b \ T,
                  (chi ℝ (colorBlock J S b l) u + chi ℝ (colorBlock J S b l) v) / 2) *
                (∏ l ∈ T,
                  (chi ℝ (colorBlock J S b l) u - chi ℝ (colorBlock J S b l) v) / 2) *
                chi ℝ T z)
          else 0 := fun T ↦ by split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun T : Finset (Fin K) ↦ T ⊆ colorSupport J S b) =
          (colorSupport J S b).powerset := by
        ext T; simp
      rw [hfilt]
    rw [hfun, fourierCoeff_sum_mul_chi]
    have hsub : ({j} : Finset (Fin K)) ⊆ colorSupport J S b ↔ j ∈ colorSupport J S b := by simp
    simp only [hsub, Finset.sdiff_singleton_eq_erase, Finset.prod_singleton]
  have hexpand : ∀ S : Finset ι, j ∈ colorSupport J S b →
      chi ℝ (S ∩ J) u *
        ((∏ l ∈ (colorSupport J S b).erase j,
            (chi ℝ (colorBlock J S b l) u + chi ℝ (colorBlock J S b l) v) / 2) *
          ((chi ℝ (colorBlock J S b j) u - chi ℝ (colorBlock J S b j) v) / 2)) =
      ∑ M ∈ (colorSupport J S b).powerset,
        (((if j ∈ M then (-1 : ℝ) else 1) / (2 : ℝ) ^ (colorSupport J S b).card) *
          chi ℝ ((S \ M.biUnion (colorBlock J S b)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (M.biUnion (colorBlock J S b)).map ⟨Sum.inr, Sum.inr_injective⟩)
            (Sum.elim u v)) := fun S hjS ↦ by
    set L := colorSupport J S b
    have hprod_all :
        (∏ l ∈ L.erase j, (chi ℝ (colorBlock J S b l) u + chi ℝ (colorBlock J S b l) v) / 2) *
          ((chi ℝ (colorBlock J S b j) u - chi ℝ (colorBlock J S b j) v) / 2) =
        ∏ l ∈ L, ((if l = j then (-1 : ℝ) else 1) * chi ℝ (colorBlock J S b l) v / 2 +
          chi ℝ (colorBlock J S b l) u / 2) := by
      rw [← Finset.mul_prod_erase L _ hjS, mul_comm]
      congr 1
      · simp; ring
      · refine Finset.prod_congr rfl fun l hl ↦ ?_
        have hne : l ≠ j := (Finset.mem_erase.mp hl).1
        simp [hne]; ring
    rw [hprod_all, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hML : M ⊆ L := Finset.mem_powerset.mp hM
    have hsign : ∏ l ∈ M, (if l = j then (-1 : ℝ) else 1) = if j ∈ M then -1 else 1 := by
      by_cases hjM : j ∈ M
      · simp only [hjM, ↓reduceIte]
        rw [← Finset.mul_prod_erase M _ hjM]
        have h1 : ∏ l ∈ M.erase j, (if l = j then (-1 : ℝ) else 1) = 1 :=
          Finset.prod_eq_one fun l hl ↦ by simp [(Finset.mem_erase.mp hl).1]
        simp [h1]
      · simp only [hjM, ↓reduceIte]
        exact Finset.prod_eq_one fun l hl ↦ by
          have hne : l ≠ j := fun h ↦ hjM (h ▸ hl)
          simp [hne]
    have hprod_l : ∏ l ∈ L \ M, (chi ℝ (colorBlock J S b l) u / 2) =
        (∏ l ∈ L \ M, chi ℝ (colorBlock J S b l) u) / (2 : ℝ) ^ (L \ M).card := by
      rw [Finset.prod_div_distrib, Finset.prod_const]
    have hprod_r :
        ∏ l ∈ M, ((if l = j then (-1 : ℝ) else 1) * chi ℝ (colorBlock J S b l) v / 2) =
        ((if j ∈ M then (-1 : ℝ) else 1) * ∏ l ∈ M, chi ℝ (colorBlock J S b l) v) /
          (2 : ℝ) ^ M.card := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hsign, Finset.prod_const]
    rw [hprod_r, hprod_l]
    have hcard_add : (2 : ℝ) ^ (L \ M).card * (2 : ℝ) ^ M.card = (2 : ℝ) ^ L.card := by
      rw [← pow_add, Finset.card_sdiff_add_card_eq_card hML]
    have hdisj_all : Set.PairwiseDisjoint (L : Set (Fin K)) (colorBlock J S b) := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [colorBlock, Finset.mem_filter] at hi1 hi2
      exact hne (hi1.2.symm.trans hi2.2)
    have hchi_r : ∏ l ∈ M, chi ℝ (colorBlock J S b l) v =
        chi ℝ (M.biUnion (colorBlock J S b)) v := by
      unfold chi
      rw [Finset.prod_biUnion (hdisj_all.subset hML)]
    have hchi_l : chi ℝ (S ∩ J) u * ∏ l ∈ L \ M, chi ℝ (colorBlock J S b l) u =
        chi ℝ (S \ M.biUnion (colorBlock J S b)) u := by
      have hbi : ∏ l ∈ L \ M, chi ℝ (colorBlock J S b l) u =
          chi ℝ ((L \ M).biUnion (colorBlock J S b)) u := by
        unfold chi
        rw [Finset.prod_biUnion (hdisj_all.subset Finset.sdiff_subset)]
      rw [hbi]
      have hdisj_J : Disjoint (S ∩ J) ((L \ M).biUnion (colorBlock J S b)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_biUnion, colorBlock, Finset.mem_filter, Finset.mem_sdiff] at hi2
        obtain ⟨_, _, ⟨_, hniJ⟩, _⟩ := hi2
        exact hniJ (Finset.mem_inter.mp hi1).2
      rw [← chi_union hdisj_J]
      congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_sdiff,
        colorBlock, Finset.mem_filter, L, colorSupport, Finset.mem_image]
      constructor
      · rintro (⟨hiS, hiJ⟩ | ⟨l, ⟨_, hnlM⟩, ⟨hiS, hniJ⟩, rfl⟩)
        · refine ⟨hiS, ?_⟩
          rintro ⟨_, _, ⟨_, hniJ⟩, _⟩
          exact hniJ hiJ
        · refine ⟨hiS, ?_⟩
          rintro ⟨l', hl'M, _, heq⟩
          exact hnlM (heq ▸ hl'M)
      · rintro ⟨hiS, hnot⟩
        by_cases hiJ : i ∈ J
        · exact Or.inl ⟨hiS, hiJ⟩
        · right
          refine ⟨b i, ⟨⟨i, ⟨hiS, hiJ⟩, rfl⟩, ?_⟩, ⟨hiS, hiJ⟩, rfl⟩
          intro hbiM
          exact hnot ⟨b i, hbiM, ⟨hiS, hiJ⟩, rfl⟩
    have hchi_sum : chi ℝ ((S \ M.biUnion (colorBlock J S b)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (M.biUnion (colorBlock J S b)).map ⟨Sum.inr, Sum.inr_injective⟩) (Sum.elim u v) =
        chi ℝ (S \ M.biUnion (colorBlock J S b)) u * chi ℝ (M.biUnion (colorBlock J S b)) v := by
      have hdisj_lr : Disjoint
          ((S \ M.biUnion (colorBlock J S b)).map ⟨Sum.inl, Sum.inl_injective⟩)
          ((M.biUnion (colorBlock J S b)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_map] at hx1 hx2
        rcases hx1 with ⟨_, _, rfl⟩
        rcases hx2 with ⟨_, _, h⟩
        exact Sum.inl_ne_inr h.symm
      rw [chi_union hdisj_lr]
      simp [chi, Finset.prod_map]
    rw [hchi_sum, ← hchi_l, ← hchi_r]
    have h2pos : (2 : ℝ) ^ (L \ M).card ≠ 0 := by positivity
    have h2pos' : (2 : ℝ) ^ M.card ≠ 0 := by positivity
    rw [← hcard_add]
    field_simp [h2pos, h2pos']
  have hg_exp : (fun z : Fin K → Bool ↦ g (mixInput J b u v z)) =
      ∑ S : Finset ι, fourierCoeff g S • (fun z ↦ chi ℝ S (mixInput J b u v z)) := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (sum_fourierCoeff_mul_chi g _).symm
  rw [hg_exp]
  change fourierCoeffₗ {j} (∑ S : Finset ι, fourierCoeff g S •
    (fun z ↦ chi ℝ S (mixInput J b u v z))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  change fourierCoeff g S * fourierCoeff (fun z ↦ chi ℝ S (mixInput J b u v z)) {j} = _
  rw [hsingle S]
  split_ifs with hjS
  · rw [hexpand S hjS]
  · simp

/-- Degree and second-moment bounds on the level-1 Fourier coefficient `q_j(u, v)` of
`z ↦ g(mixInput J b u v z)`. -/
private lemma mix_level_one_properties {ι : Type*} [Fintype ι] [DecidableEq ι] {K D : ℕ}
    (J : Finset ι) (b : ι → Fin K) {g : (ι → Bool) → ℝ} (hg : g ∈ lowDegree ℝ ι D) (j : Fin K) :
    let q : (ι ⊕ ι → Bool) → ℝ := fun w ↦
      fourierCoeff (fun z : Fin K → Bool ↦ g (mixInput J b (w ∘ Sum.inl) (w ∘ Sum.inr) z)) {j}
    q ∈ lowDegree ℝ (ι ⊕ ι) D ∧
    (2 : ℝ) ^ (-(D : ℤ)) *
      (∑ S : Finset ι, if j ∈ colorSupport J S b then fourierCoeff g S ^ 2 else 0) ≤
      𝔼 w : ι ⊕ ι → Bool, q w ^ 2 := by
  intro q
  let charSet : Finset ι → Finset (Fin K) → Finset (ι ⊕ ι) := fun S M ↦
    (S \ M.biUnion (colorBlock J S b)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (M.biUnion (colorBlock J S b)).map ⟨Sum.inr, Sum.inr_injective⟩
  have hcharSet_sub : ∀ S M, M ⊆ colorSupport J S b → M.biUnion (colorBlock J S b) ⊆ S := by
    intro S M _ i hi
    simp only [Finset.mem_biUnion, colorBlock, Finset.mem_filter, Finset.mem_sdiff] at hi
    obtain ⟨_, _, ⟨hiS, _⟩, _⟩ := hi
    exact hiS
  have hcharSet_card : ∀ S M, M ⊆ colorSupport J S b → (charSet S M).card = S.card := by
    intro S M hM
    have hdisj : Disjoint
        ((S \ M.biUnion (colorBlock J S b)).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((M.biUnion (colorBlock J S b)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩
      exact Sum.inl_ne_inr h.symm
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_sdiff_add_card_eq_card (hcharSet_sub S M hM)]
  have hcharSet_inj : ∀ S₁ M₁ S₂ M₂,
      M₁ ⊆ colorSupport J S₁ b → M₂ ⊆ colorSupport J S₂ b →
      charSet S₁ M₁ = charSet S₂ M₂ → S₁ = S₂ ∧ M₁ = M₂ := by
    intro S₁ M₁ S₂ M₂ hM₁ hM₂ heq
    have hinr : M₁.biUnion (colorBlock J S₁ b) = M₂.biUnion (colorBlock J S₂ b) := by
      ext i
      have h := Finset.ext_iff.mp heq (Sum.inr i)
      simp only [charSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right] at h
      exact h
    have hinl : S₁ \ M₁.biUnion (colorBlock J S₁ b) = S₂ \ M₂.biUnion (colorBlock J S₂ b) := by
      ext i
      have h := Finset.ext_iff.mp heq (Sum.inl i)
      simp only [charSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        reduceCtorEq, and_false, exists_false, or_false, Sum.inl.injEq, exists_eq_right] at h
      exact h
    have hS : S₁ = S₂ := by
      rw [← Finset.sdiff_union_of_subset (hcharSet_sub S₁ M₁ hM₁),
        ← Finset.sdiff_union_of_subset (hcharSet_sub S₂ M₂ hM₂), hinl, hinr]
    subst hS
    refine ⟨rfl, ?_⟩
    ext l
    constructor
    · intro hl
      obtain ⟨i, hi⟩ := mem_colorSupport_iff.mp (hM₁ hl)
      have hmem : i ∈ M₁.biUnion (colorBlock J S₁ b) := Finset.mem_biUnion.mpr ⟨l, hl, hi⟩
      rw [hinr, Finset.mem_biUnion] at hmem
      obtain ⟨l', hl', hi'⟩ := hmem
      simp only [colorBlock, Finset.mem_filter] at hi hi'
      rwa [hi.2.symm.trans hi'.2]
    · intro hl
      obtain ⟨i, hi⟩ := mem_colorSupport_iff.mp (hM₂ hl)
      have hmem : i ∈ M₂.biUnion (colorBlock J S₁ b) := Finset.mem_biUnion.mpr ⟨l, hl, hi⟩
      rw [← hinr, Finset.mem_biUnion] at hmem
      obtain ⟨l', hl', hi'⟩ := hmem
      simp only [colorBlock, Finset.mem_filter] at hi hi'
      rwa [hi.2.symm.trans hi'.2]
  have hq_exp : ∀ w : ι ⊕ ι → Bool, q w =
      ∑ S : Finset ι,
        if j ∈ colorSupport J S b then
          ∑ M ∈ (colorSupport J S b).powerset,
            (fourierCoeff g S *
              ((if j ∈ M then (-1 : ℝ) else 1) / (2 : ℝ) ^ (colorSupport J S b).card)) *
              chi ℝ (charSet S M) w
        else 0 := fun w ↦ by
    have hsum_elim : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
      funext x; cases x <;> rfl
    change fourierCoeff (fun z ↦ g (mixInput J b (w ∘ Sum.inl) (w ∘ Sum.inr) z)) {j} = _
    rw [fourierCoeff_mix_singleton_eq, hsum_elim]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ ↦ by ring
    · rfl
  have hq_deg : q ∈ lowDegree ℝ (ι ⊕ ι) D := by
    have hfun : q = ∑ S : Finset ι,
        if j ∈ colorSupport J S b then
          ∑ M ∈ (colorSupport J S b).powerset,
            (fourierCoeff g S *
              ((if j ∈ M then (-1 : ℝ) else 1) / (2 : ℝ) ^ (colorSupport J S b).card)) •
              chi ℝ (charSet S M)
        else 0 := by
      funext w
      rw [hq_exp w, Finset.sum_apply]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs <;> simp [Finset.sum_apply]
    rw [hfun]
    refine Submodule.sum_mem _ fun S _ ↦ ?_
    split_ifs
    · by_cases hS : S.card ≤ D
      · refine Submodule.sum_mem _ fun M hM ↦ Submodule.smul_mem _ _ ?_
        have hcard := hcharSet_card S M (Finset.mem_powerset.mp hM)
        exact lowDegree_mono (hcard.le.trans hS) (chi_mem_lowDegree (charSet S M))
      · refine Submodule.sum_mem _ fun M _ ↦ ?_
        rw [fourierCoeff_eq_zero_of_mem_lowDegree hg (Nat.lt_of_not_ge hS), zero_mul, zero_smul]
        exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  have hq_l2 : (2 : ℝ) ^ (-(D : ℤ)) *
      (∑ S : Finset ι, if j ∈ colorSupport J S b then fourierCoeff g S ^ 2 else 0) ≤
      𝔼 w : ι ⊕ ι → Bool, q w ^ 2 := by
    let idx := (Finset.univ.filter fun S : Finset ι ↦ j ∈ colorSupport J S b).sigma
      fun S ↦ (colorSupport J S b).powerset
    let coef : (Σ _ : Finset ι, Finset (Fin K)) → ℝ := fun p ↦
      fourierCoeff g p.1 *
        ((if j ∈ p.2 then (-1 : ℝ) else 1) / (2 : ℝ) ^ (colorSupport J p.1 b).card)
    have hq_idx : ∀ w : ι ⊕ ι → Bool, q w =
        ∑ p ∈ idx, coef p * chi ℝ (charSet p.1 p.2) w := fun w ↦ by
      rw [hq_exp w, Finset.sum_sigma, Finset.sum_filter]
    have hcoeff_q : ∀ p ∈ idx, fourierCoeff q (charSet p.1 p.2) = coef p := by
      intro p hp
      have hq_fun : q = ∑ p' ∈ idx, coef p' • chi ℝ (charSet p'.1 p'.2) := by
        funext w; rw [hq_idx w, Finset.sum_apply]; simp
      rw [hq_fun]
      change fourierCoeffₗ (charSet p.1 p.2)
        (∑ p' ∈ idx, coef p' • chi ℝ (charSet p'.1 p'.2)) = _
      rw [map_sum]
      rw [Finset.sum_eq_single p]
      · rw [map_smul, smul_eq_mul]
        change coef p * fourierCoeff (chi ℝ (charSet p.1 p.2)) (charSet p.1 p.2) = coef p
        simp [fourierCoeff_chi]
      · intro p' hp' hne
        rw [map_smul, smul_eq_mul]
        change coef p' * fourierCoeff (chi ℝ (charSet p'.1 p'.2)) (charSet p.1 p.2) = 0
        have hch_ne : charSet p'.1 p'.2 ≠ charSet p.1 p.2 := fun heq ↦ by
          have hpM : p.2 ⊆ colorSupport J p.1 b :=
            Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2
          have hp'M : p'.2 ⊆ colorSupport J p'.1 b :=
            Finset.mem_powerset.mp (Finset.mem_sigma.mp hp').2
          obtain ⟨h1, h2⟩ := hcharSet_inj p'.1 p'.2 p.1 p.2 hp'M hpM heq
          apply hne
          cases p; cases p'; dsimp only at h1 h2; subst h1; subst h2; rfl
        simp [fourierCoeff_chi, hch_ne]
      · intro h; exact absurd hp h
    have hinj_on : Set.InjOn (fun p : Σ _ : Finset ι, Finset (Fin K) ↦ charSet p.1 p.2) idx := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hM₁ : p₁.2 ⊆ colorSupport J p₁.1 b :=
        Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₁).2
      have hM₂ : p₂.2 ⊆ colorSupport J p₂.1 b :=
        Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₂).2
      obtain ⟨h1, h2⟩ := hcharSet_inj p₁.1 p₁.2 p₂.1 p₂.2 hM₁ hM₂ heq
      cases p₁; cases p₂; dsimp only at h1 h2; subst h1; subst h2; rfl
    have hparseval : ∑ p ∈ idx, coef p ^ 2 ≤ 𝔼 w : ι ⊕ ι → Bool, q w ^ 2 := by
      rw [expect_sq_eq_sum_fourierCoeff_sq]
      calc ∑ p ∈ idx, coef p ^ 2
          = ∑ p ∈ idx, fourierCoeff q (charSet p.1 p.2) ^ 2 :=
            Finset.sum_congr rfl fun p hp ↦ by rw [hcoeff_q p hp]
        _ = ∑ E ∈ idx.image (fun p ↦ charSet p.1 p.2), fourierCoeff q E ^ 2 :=
            (Finset.sum_image (f := fun E ↦ fourierCoeff q E ^ 2) hinj_on).symm
        _ ≤ ∑ E : Finset (ι ⊕ ι), fourierCoeff q E ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hsum_idx : ∑ p ∈ idx, coef p ^ 2 =
        ∑ S : Finset ι,
          if j ∈ colorSupport J S b then
            fourierCoeff g S ^ 2 / (2 : ℝ) ^ (colorSupport J S b).card
          else 0 := by
      rw [Finset.sum_sigma, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs
      · have hterm : ∀ M ∈ (colorSupport J S b).powerset,
            coef ⟨S, M⟩ ^ 2 =
              fourierCoeff g S ^ 2 / ((2 : ℝ) ^ (colorSupport J S b).card) ^ 2 := by
          intro M _
          simp only [coef]
          by_cases hjM : j ∈ M <;> simp [hjM, mul_pow, div_eq_mul_inv]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        have h2ne : (2 : ℝ) ^ (colorSupport J S b).card ≠ 0 := by positivity
        field_simp [h2ne]
      · rfl
    rw [hsum_idx] at hparseval
    refine le_trans ?_ hparseval
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    split_ifs
    · by_cases hS : S.card ≤ D
      · rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm (fourierCoeff g S ^ 2)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact inv_anti₀ (by positivity)
          (pow_le_pow_right₀ (by norm_num) ((card_colorSupport_le J S b).trans hS))
      · rw [fourierCoeff_eq_zero_of_mem_lowDegree hg (Nat.lt_of_not_ge hS)]
        simp
    · simp
  exact ⟨hq_deg, hq_l2⟩

/-! ### Main DFKO Theorem  -/

/-- **Dinur–Friedgut–Kindler–O'Donnell (DFKO) Junta Theorem**:
for every real function `f : (ι → Bool) → ℝ` of degree at most `D` satisfying `∀ x, |f x| ≤ 1`
(in particular every `f : (ι → Bool) → [0, 1]`) and every `ε > 0`, there is a set `J : Finset ι`
of size `#J ≤ 2^{13 D + 3} / ε^2` such that `𝔼_x[(f x - f_{⊆ J} x)^2] ≤ ε`. -/
theorem dfko_junta {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}
    {f : (ι → Bool) → ℝ} (hf_deg : f ∈ lowDegree ℝ ι D) (hf_bdd : ∀ x, |f x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset ι, (J.card : ℝ) ≤ (2 : ℝ) ^ (13 * D + 3) / ε ^ 2 ∧
      𝔼 x : ι → Bool, (f x - juntaProj J f x) ^ 2 ≤ ε := by
  by_cases hD0 : D = 0
  · subst hD0
    refine ⟨∅, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · have hzero : ∀ x : ι → Bool, f x - juntaProj ∅ f x = 0 := by
        have hf_eq : f = juntaProj ∅ f := by
          apply fourierCoeff_injective
          funext S
          rw [fourierCoeff_juntaProj]
          by_cases hS : S = ∅
          · subst hS; simp
          · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
            have hnsub : ¬ (S ⊆ ∅) := by simpa using hS
            simp only [hnsub, ↓reduceIte]
            exact fourierCoeff_eq_zero_of_mem_lowDegree hf_deg hpos
        intro x; rw [← hf_eq, sub_self]
      simp_rw [hzero]
      simp [hε.le]
  · have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
    set τ : ℝ := ε ^ 2 / (8 * (D : ℝ) ^ 3 * (324 : ℝ) ^ D)
    have hτ_pos : 0 < τ := by positivity
    let J : Finset ι := Finset.univ.filter fun i ↦ τ ≤ influence i f
    let g : (ι → Bool) → ℝ := fun x ↦ f x - juntaProj J f x
    -- Part 1: Bound `#J ≤ D / τ ≤ 2^{13 D + 3} / ε^2`.
    have hJ_card : (J.card : ℝ) ≤ (2 : ℝ) ^ (13 * D + 3) / ε ^ 2 := by
      have htot : totalInfluence f ≤ (D : ℝ) := by
        rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
        have h1 : ∑ S : Finset ι, (S.card : ℝ) * fourierCoeff f S ^ 2 ≤
            ∑ S : Finset ι, (D : ℝ) * fourierCoeff f S ^ 2 := by
          refine Finset.sum_le_sum fun S _ ↦ ?_
          by_cases hS : S.card ≤ D
          · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (sq_nonneg _)
          · rw [fourierCoeff_eq_zero_of_mem_lowDegree hf_deg (Nat.lt_of_not_ge hS)]
            simp
        have h2 : ∑ S : Finset ι, fourierCoeff f S ^ 2 ≤ 1 := by
          rw [← expect_sq_eq_sum_fourierCoeff_sq]
          calc 𝔼 x : ι → Bool, f x ^ 2 ≤ 𝔼 _x : ι → Bool, (1 : ℝ) :=
                Finset.expect_le_expect fun x _ ↦ by
                  have h := hf_bdd x
                  rw [← sq_abs]; nlinarith [abs_nonneg (f x)]
            _ = 1 := by simp
        calc ∑ S : Finset ι, (S.card : ℝ) * fourierCoeff f S ^ 2
            ≤ (D : ℝ) * ∑ S : Finset ι, fourierCoeff f S ^ 2 := by
              rw [Finset.mul_sum]; exact h1
          _ ≤ (D : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 hD_pos.le
          _ = (D : ℝ) := mul_one _
      have hJ_le : (J.card : ℝ) * τ ≤ (D : ℝ) := by
        calc (J.card : ℝ) * τ = ∑ _i ∈ J, τ := by simp
          _ ≤ ∑ i ∈ J, influence i f := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
          _ ≤ ∑ i : ι, influence i f :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun i _ _ ↦ influence_nonneg i f
          _ = totalInfluence f := rfl
          _ ≤ (D : ℝ) := htot
      have hJ_div : (J.card : ℝ) ≤ (D : ℝ) / τ := (le_div_iff₀ hτ_pos).mpr hJ_le
      have hD_tau : (D : ℝ) / τ = (8 * (D : ℝ) ^ 4 * (324 : ℝ) ^ D) / ε ^ 2 := by
        simp only [τ]; field_simp [hε.ne']
      have hD4 : (D : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * D) := by
        have hD2 : (D : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast (Nat.lt_two_pow_self (n := D)).le
        calc (D : ℝ) ^ 4 ≤ ((2 : ℝ) ^ D) ^ 4 := pow_le_pow_left₀ hD_pos.le hD2 4
          _ = (2 : ℝ) ^ (4 * D) := by rw [← pow_mul, mul_comm]
      have h324 : (324 : ℝ) ^ D ≤ (2 : ℝ) ^ (9 * D) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num : (324 : ℝ) ≤ (2 : ℝ) ^ 9) D
      have hnum : 8 * (D : ℝ) ^ 4 * (324 : ℝ) ^ D ≤ (2 : ℝ) ^ (13 * D + 3) := by
        have hpow : (2 : ℝ) ^ (13 * D + 3) = 8 * (2 : ℝ) ^ (4 * D) * (2 : ℝ) ^ (9 * D) := by
          rw [show 13 * D + 3 = 3 + 4 * D + 9 * D by ring, pow_add, pow_add]
          norm_num
        rw [hpow]
        gcongr
      rw [hD_tau] at hJ_div
      exact hJ_div.trans (div_le_div_of_nonneg_right hnum (sq_nonneg ε))
    -- Part 2: Properties of `g = f - f_{⊆ J}`.
    have hg_coeff : ∀ S : Finset ι, fourierCoeff g S = if S ⊆ J then 0 else fourierCoeff f S := by
      intro S
      change fourierCoeffₗ S (f - juntaProj J f) = _
      rw [map_sub]
      change fourierCoeff f S - fourierCoeff (juntaProj J f) S = _
      rw [fourierCoeff_juntaProj]
      split_ifs <;> ring
    have hg_deg : g ∈ lowDegree ℝ ι D := by
      rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
      intro S hS
      rw [hg_coeff, fourierCoeff_eq_zero_of_mem_lowDegree hf_deg hS]
      simp
    have hg_bdd : ∀ x, |g x| ≤ 2 := fun x ↦ by
      calc |f x - juntaProj J f x| ≤ |f x| + |juntaProj J f x| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hf_bdd x) (abs_juntaProj_le J hf_bdd x)
        _ = 2 := by norm_num
    have hg_inf : ∀ i : ι, i ∉ J → influence i g ≤ τ := fun i hi ↦ by
      have hlt : influence i f < τ := by
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        exact hi
      have hle : influence i g ≤ influence i f := by
        rw [influence_eq_sum_fourierCoeff_sq, influence_eq_sum_fourierCoeff_sq]
        refine Finset.sum_le_sum fun S _ ↦ ?_
        rw [hg_coeff]; split_ifs <;> simp [sq_nonneg]
      exact hle.trans hlt.le
    -- Part 3: Bound `E := 𝔼[g^2] ≤ ε`.
    set E : ℝ := 𝔼 x : ι → Bool, g x ^ 2
    have hE0 : 0 ≤ E := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
    refine ⟨J, hJ_card, ?_⟩
    by_cases hE_zero : E = 0
    · exact hE_zero.le.trans hε.le
    · have hE_pos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hE_zero)
      set K : ℕ := max 1 (Nat.ceil ((D : ℝ) * E / τ))
      have hK1 : 1 ≤ K := le_max_left _ _
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
      have hK_ge : (D : ℝ) * E / τ ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      have : Nonempty (Fin K) := ⟨⟨0, hK1⟩⟩
      let W : (ι → Fin K) → Fin K → ℝ := fun b j ↦
        ∑ S : Finset ι, if j ∈ colorSupport J S b then fourierCoeff g S ^ 2 else 0
      have hW0 : ∀ b j, 0 ≤ W b j := fun b j ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      -- Step 3a: For EVERY coloring `b`, `∑_j √(W b j) ≤ 2 · D · 18^D`.
      have hsum_sqrt_W : ∀ b : ι → Fin K,
          ∑ j : Fin K, Real.sqrt (W b j) ≤ 2 * (D : ℝ) * (18 : ℝ) ^ D := by
        intro b
        let q : Fin K → (ι ⊕ ι → Bool) → ℝ := fun j w ↦
          fourierCoeff (fun z ↦ g (mixInput J b (w ∘ Sum.inl) (w ∘ Sum.inr) z)) {j}
        have hper_j : ∀ j : Fin K,
            Real.sqrt (W b j) ≤ (6 : ℝ) ^ D * 𝔼 w : ι ⊕ ι → Bool, |q j w| := fun j ↦ by
          obtain ⟨hq_deg, hq_l2⟩ := mix_level_one_properties J b hg_deg j
          have hbon := sqrt_expect_sq_le_of_lowDegree hq_deg
          have hrt : Real.sqrt ((2 : ℝ) ^ (-(D : ℤ)) * W b j) ≤
              Real.sqrt (𝔼 w : ι ⊕ ι → Bool, q j w ^ 2) := Real.sqrt_le_sqrt hq_l2
          have hrt2 : Real.sqrt ((2 : ℝ) ^ (-(D : ℤ)) * W b j) =
              Real.sqrt ((2 : ℝ) ^ (-(D : ℤ))) * Real.sqrt (W b j) :=
            Real.sqrt_mul (zpow_nonneg (by norm_num) _) _
          have h2inv : (2 : ℝ) ^ (-(D : ℤ)) ≤ Real.sqrt ((2 : ℝ) ^ (-(D : ℤ))) := by
            have hle1 : (2 : ℝ) ^ (-(D : ℤ)) ≤ 1 :=
              zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
            exact Real.le_sqrt_of_sq_le
              (by nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(D : ℤ))])
          have hstep : (2 : ℝ) ^ (-(D : ℤ)) * Real.sqrt (W b j) ≤
              (3 : ℝ) ^ D * 𝔼 w : ι ⊕ ι → Bool, |q j w| :=
            (mul_le_mul_of_nonneg_right h2inv (Real.sqrt_nonneg _)).trans
              (hrt2.symm.le.trans (hrt.trans hbon))
          have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ D)
          have hcancel : (2 : ℝ) ^ D * ((2 : ℝ) ^ (-(D : ℤ)) * Real.sqrt (W b j)) =
              Real.sqrt (W b j) := by
            rw [← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity), one_mul]
          have h6 : (2 : ℝ) ^ D * ((3 : ℝ) ^ D * 𝔼 w : ι ⊕ ι → Bool, |q j w|) =
              (6 : ℝ) ^ D * 𝔼 w : ι ⊕ ι → Bool, |q j w| := by
            rw [← mul_assoc, ← mul_pow]; norm_num
          linarith
        have hl1 : ∀ w : ι ⊕ ι → Bool,
            ∑ j : Fin K, |q j w| ≤ 2 * (D : ℝ) * (3 : ℝ) ^ D := fun w ↦
          sum_abs_fourierCoeff_singleton_le hD1 (by norm_num)
            (mix_mem_lowDegree J b hg_deg (w ∘ Sum.inl) (w ∘ Sum.inr))
            (fun z ↦ hg_bdd _)
        calc ∑ j : Fin K, Real.sqrt (W b j)
            ≤ ∑ j : Fin K, (6 : ℝ) ^ D * 𝔼 w : ι ⊕ ι → Bool, |q j w| :=
              Finset.sum_le_sum fun j _ ↦ hper_j j
          _ = (6 : ℝ) ^ D * 𝔼 w : ι ⊕ ι → Bool, ∑ j : Fin K, |q j w| := by
              rw [← Finset.mul_sum, Finset.expect_sum_comm]
          _ ≤ (6 : ℝ) ^ D * 𝔼 _w : ι ⊕ ι → Bool, (2 * (D : ℝ) * (3 : ℝ) ^ D) :=
              mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun w _ ↦ hl1 w) (by positivity)
          _ = 2 * (D : ℝ) * (18 : ℝ) ^ D := by
              rw [Finset.expect_const (Finset.univ_nonempty)]
              have h18 : (6 : ℝ) ^ D * (3 : ℝ) ^ D = (18 : ℝ) ^ D := by rw [← mul_pow]; norm_num
              rw [show (6 : ℝ) ^ D * (2 * (D : ℝ) * (3 : ℝ) ^ D) =
                2 * (D : ℝ) * ((6 : ℝ) ^ D * (3 : ℝ) ^ D) by ring, h18]
      -- Elementary indicator expectations for uniform `b : ι → Fin K`.
      have hexp_eq1 : ∀ (i : ι) (j : Fin K),
          𝔼 b : ι → Fin K, (if b i = j then (1 : ℝ) else 0) = 1 / (K : ℝ) := by
        intro i j
        have hcard : (Finset.univ.filter fun b : ι → Fin K ↦ b i = j).card * K =
            Fintype.card (ι → Fin K) := by
          have hpart : ∀ j' : Fin K,
              (Finset.univ.filter fun b : ι → Fin K ↦ b i = j').card =
                (Finset.univ.filter fun b : ι → Fin K ↦ b i = j).card := fun j' ↦ by
            refine Finset.card_bij (fun b _ ↦ Function.update b i j) ?_ ?_ ?_
            · intro b _; simp
            · intro b₁ hb₁ b₂ hb₂ heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
              funext x
              by_cases hx : x = i
              · subst hx; exact hb₁.trans hb₂.symm
              · have := congrFun heq x
                simpa [Function.update, hx] using this
            · intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
              refine ⟨Function.update b i j', by simp, ?_⟩
              funext x
              by_cases hx : x = i
              · subst hx; simp [hb]
              · simp [Function.update, hx]
          have htot : ∑ j' : Fin K, (Finset.univ.filter fun b : ι → Fin K ↦ b i = j').card =
              Fintype.card (ι → Fin K) := by
            rw [← Finset.card_biUnion]
            · congr 1; ext b; simp
            · intro j₁ _ j₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro b hb1 hb2
              simp only [Finset.mem_filter] at hb1 hb2
              exact hne (hb1.2.symm.trans hb2.2)
          rw [Finset.sum_congr rfl fun j' _ ↦ hpart j', Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_comm] at htot
          exact htot
        rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ]
        have hcard_r : ((Finset.univ.filter fun b : ι → Fin K ↦ b i = j).card : ℝ) * (K : ℝ) =
            (Fintype.card (ι → Fin K) : ℝ) := by exact_mod_cast hcard
        have htot_pos : (0 : ℝ) < (Fintype.card (ι → Fin K) : ℝ) :=
          Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ ⟨0, hK1⟩⟩)
        rw [div_eq_div_iff htot_pos.ne' hK_pos.ne']
        linarith
      have hexp_eq2 : ∀ (i₁ i₂ : ι) (hne : i₁ ≠ i₂) (j : Fin K),
          𝔼 b : ι → Fin K, (if b i₁ = j ∧ b i₂ = j then (1 : ℝ) else 0) =
            1 / (K : ℝ) ^ 2 := by
        intro i₁ i₂ hne j
        have hcard :
            (Finset.univ.filter fun b : ι → Fin K ↦ b i₁ = j ∧ b i₂ = j).card * K ^ 2 =
            Fintype.card (ι → Fin K) := by
          have hpart : ∀ p : Fin K × Fin K,
              (Finset.univ.filter fun b : ι → Fin K ↦ b i₁ = p.1 ∧ b i₂ = p.2).card =
                (Finset.univ.filter fun b : ι → Fin K ↦ b i₁ = j ∧ b i₂ = j).card := fun p ↦ by
            refine Finset.card_bij
              (fun b _ ↦ Function.update (Function.update b i₁ j) i₂ j) ?_ ?_ ?_
            · intro b _
              simp [Function.update, hne]
            · intro b₁ hb₁ b₂ hb₂ heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
              funext x
              by_cases hx2 : x = i₂
              · subst hx2; exact hb₁.2.trans hb₂.2.symm
              · by_cases hx1 : x = i₁
                · subst hx1; exact hb₁.1.trans hb₂.1.symm
                · have := congrFun heq x
                  simpa [Function.update, hx1, hx2] using this
            · intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
              refine ⟨Function.update (Function.update b i₁ p.1) i₂ p.2,
                by simp [Function.update, hne], ?_⟩
              funext x
              by_cases hx2 : x = i₂
              · subst hx2; simp [Function.update, hb.2]
              · by_cases hx1 : x = i₁
                · subst hx1; simp [Function.update, hne, hb.1]
                · simp [Function.update, hx1, hx2]
          have htot : ∑ p : Fin K × Fin K,
              (Finset.univ.filter fun b : ι → Fin K ↦ b i₁ = p.1 ∧ b i₂ = p.2).card =
              Fintype.card (ι → Fin K) := by
            rw [← Finset.card_biUnion]
            · congr 1; ext b; simp
            · intro p₁ _ p₂ _ hpne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro b hb1 hb2
              simp only [Finset.mem_filter] at hb1 hb2
              exact hpne (Prod.ext (hb1.2.1.symm.trans hb2.2.1) (hb1.2.2.symm.trans hb2.2.2))
          rw [Finset.sum_congr rfl fun p _ ↦ hpart p, Finset.sum_const, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_comm, ← sq] at htot
          exact htot
        rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ]
        have hcard_r : ((Finset.univ.filter fun b : ι → Fin K ↦ b i₁ = j ∧ b i₂ = j).card : ℝ) *
            (K : ℝ) ^ 2 = (Fintype.card (ι → Fin K) : ℝ) := by exact_mod_cast hcard
        have htot_pos : (0 : ℝ) < (Fintype.card (ι → Fin K) : ℝ) :=
          Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ ⟨0, hK1⟩⟩)
        rw [div_eq_div_iff htot_pos.ne' (pow_ne_zero 2 hK_pos.ne')]
        linarith
      -- Step 3b: First moment `𝔼_b[W b j] ≥ E / K`.
      have hfirst : ∀ j : Fin K, E / (K : ℝ) ≤ 𝔼 b : ι → Fin K, W b j := fun j ↦ by
        have hE_eq : E = ∑ S : Finset ι, fourierCoeff g S ^ 2 :=
          expect_sq_eq_sum_fourierCoeff_sq g
        rw [hE_eq, Finset.sum_div]
        simp only [W]
        rw [Finset.expect_sum_comm]
        refine Finset.sum_le_sum fun S _ ↦ ?_
        by_cases hSJ : S ⊆ J
        · rw [hg_coeff S]; simp [hSJ]
        · have hne : (S \ J).Nonempty := Finset.sdiff_nonempty.mpr hSJ
          obtain ⟨i₀, hi₀⟩ := hne
          have hle : ∀ b : ι → Fin K,
              fourierCoeff g S ^ 2 * (if b i₀ = j then (1 : ℝ) else 0) ≤
                if j ∈ colorSupport J S b then fourierCoeff g S ^ 2 else 0 := fun b ↦ by
            by_cases hbi : b i₀ = j
            · have hmem : j ∈ colorSupport J S b :=
                Finset.mem_image.mpr ⟨i₀, hi₀, hbi⟩
              simp [hbi, hmem]
            · simp only [hbi, ↓reduceIte, mul_zero]
              split_ifs <;> positivity
          calc fourierCoeff g S ^ 2 / (K : ℝ)
              = fourierCoeff g S ^ 2 * (1 / (K : ℝ)) := by ring
            _ = fourierCoeff g S ^ 2 * 𝔼 b : ι → Fin K, (if b i₀ = j then (1 : ℝ) else 0) := by
                rw [hexp_eq1 i₀ j]
            _ = 𝔼 b : ι → Fin K, fourierCoeff g S ^ 2 * (if b i₀ = j then (1 : ℝ) else 0) :=
                Finset.mul_expect _ _ _
            _ ≤ 𝔼 b : ι → Fin K, if j ∈ colorSupport J S b then fourierCoeff g S ^ 2 else 0 :=
                Finset.expect_le_expect fun b _ ↦ hle b
      -- Step 3c: Second moment `𝔼_b[(W b j)^2] ≤ (D^2 / K^2) E^2 + (D τ / K) E ≤ (2 D τ / K) E`.
      have hsecond : ∀ j : Fin K,
          𝔼 b : ι → Fin K, W b j ^ 2 ≤ (2 * (D : ℝ) * τ / (K : ℝ)) * E := fun j ↦ by
        have hW_le : ∀ b : ι → Fin K,
            W b j ≤ ∑ S : Finset ι, ∑ i ∈ S \ J,
              fourierCoeff g S ^ 2 * (if b i = j then (1 : ℝ) else 0) := fun b ↦ by
          refine Finset.sum_le_sum fun S _ ↦ ?_
          by_cases hmem : j ∈ colorSupport J S b
          · simp only [hmem, ↓reduceIte]
            obtain ⟨i₀, hi₀, hbi₀⟩ := Finset.mem_image.mp hmem
            calc fourierCoeff g S ^ 2
                = fourierCoeff g S ^ 2 * (if b i₀ = j then (1 : ℝ) else 0) := by simp [hbi₀]
              _ ≤ ∑ i ∈ S \ J, fourierCoeff g S ^ 2 * (if b i = j then (1 : ℝ) else 0) :=
                  Finset.single_le_sum
                    (f := fun i ↦ fourierCoeff g S ^ 2 * if b i = j then (1 : ℝ) else 0)
                    (fun i _ ↦ by split_ifs <;> positivity) hi₀
          · simp only [hmem, ↓reduceIte]
            exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
        have hW_sq_le : ∀ b : ι → Fin K,
            W b j ^ 2 ≤
              ∑ S : Finset ι, ∑ T : Finset ι, ∑ i₁ ∈ S \ J, ∑ i₂ ∈ T \ J,
                fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
                  (if b i₁ = j ∧ b i₂ = j then (1 : ℝ) else 0) := fun b ↦ by
          have h1 := pow_le_pow_left₀ (hW0 b j) (hW_le b) 2
          refine h1.trans_eq ?_
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
          by_cases h1 : b i₁ = j <;> by_cases h2 : b i₂ = j <;> simp [h1, h2]
        have hE_sq : ∑ S : Finset ι, fourierCoeff g S ^ 2 = E :=
          (expect_sq_eq_sum_fourierCoeff_sq g).symm
        have hpair : ∀ S T : Finset ι,
            𝔼 b : ι → Fin K,
              (∑ i₁ ∈ S \ J, ∑ i₂ ∈ T \ J,
                fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
                  (if b i₁ = j ∧ b i₂ = j then (1 : ℝ) else 0)) ≤
              fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
                (((S \ J).card : ℝ) * ((T \ J).card : ℝ) / (K : ℝ) ^ 2 +
                  ∑ i : ι, if i ∈ S \ J ∧ i ∈ T \ J then 1 / (K : ℝ) else 0) := fun S T ↦ by
          rw [Finset.expect_sum_comm]
          simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect]
          have hinner : ∑ i₁ ∈ S \ J, ∑ i₂ ∈ T \ J,
              fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
                𝔼 b : ι → Fin K, (if b i₁ = j ∧ b i₂ = j then (1 : ℝ) else 0) =
              fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
                ∑ i₁ ∈ S \ J, ∑ i₂ ∈ T \ J,
                  (if i₁ = i₂ then 1 / (K : ℝ) else 1 / (K : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
            congr 1
            by_cases heq : i₁ = i₂
            · subst heq
              simp only [and_self, ↓reduceIte, hexp_eq1]
            · simp only [heq, ↓reduceIte, hexp_eq2 i₁ i₂ heq j]
          rw [hinner]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          have hsplit_ite : ∀ i₁ ∈ S \ J, ∀ i₂ ∈ T \ J,
              (if i₁ = i₂ then 1 / (K : ℝ) else 1 / (K : ℝ) ^ 2) ≤
                1 / (K : ℝ) ^ 2 + (if i₁ = i₂ then 1 / (K : ℝ) else 0) := fun _ _ _ _ ↦ by
            split_ifs
            · exact le_add_of_nonneg_left (by positivity)
            · exact le_add_of_nonneg_right le_rfl
          calc ∑ i₁ ∈ S \ J, ∑ i₂ ∈ T \ J,
                (if i₁ = i₂ then 1 / (K : ℝ) else 1 / (K : ℝ) ^ 2)
              ≤ ∑ i₁ ∈ S \ J, ∑ i₂ ∈ T \ J,
                  (1 / (K : ℝ) ^ 2 + (if i₁ = i₂ then 1 / (K : ℝ) else 0)) :=
                Finset.sum_le_sum fun i₁ hi₁ ↦ Finset.sum_le_sum fun i₂ hi₂ ↦
                  hsplit_ite i₁ hi₁ i₂ hi₂
            _ = ((S \ J).card : ℝ) * ((T \ J).card : ℝ) / (K : ℝ) ^ 2 +
                  ∑ i₁ ∈ S \ J, ∑ i₂ ∈ T \ J, if i₁ = i₂ then 1 / (K : ℝ) else 0 := by
                simp_rw [Finset.sum_add_distrib]
                congr 1
                simp [div_eq_mul_inv, mul_assoc]
            _ = ((S \ J).card : ℝ) * ((T \ J).card : ℝ) / (K : ℝ) ^ 2 +
                  ∑ i : ι, if i ∈ S \ J ∧ i ∈ T \ J then 1 / (K : ℝ) else 0 := by
                congr 1
                rw [← Finset.sum_filter]
                symm
                have hdiag : ∀ i₁ ∈ S \ J,
                    (∑ i₂ ∈ T \ J, if i₁ = i₂ then 1 / (K : ℝ) else 0) =
                      if i₁ ∈ T \ J then 1 / (K : ℝ) else 0 := fun i₁ _ ↦ by
                  by_cases hmem : i₁ ∈ T \ J
                  · rw [Finset.sum_eq_single i₁]
                    · simp [hmem]
                    · intro i₂ _ hne; simp [hne.symm]
                    · intro h; exact absurd hmem h
                  · simp only [hmem, ↓reduceIte]
                    exact Finset.sum_eq_zero fun i₂ hi₂ ↦ by
                      have hne : i₁ ≠ i₂ := fun h ↦ hmem (h ▸ hi₂)
                      simp [hne]
                rw [Finset.sum_congr rfl hdiag, ← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                ext i; simp
        have hterm1 : ∑ S : Finset ι, ∑ T : Finset ι,
            fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
              (((S \ J).card : ℝ) * ((T \ J).card : ℝ) / (K : ℝ) ^ 2) ≤
            ((D : ℝ) ^ 2 / (K : ℝ) ^ 2) * E ^ 2 := by
          have hper : ∀ S T : Finset ι,
              fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
                (((S \ J).card : ℝ) * ((T \ J).card : ℝ) / (K : ℝ) ^ 2) ≤
              fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 * ((D : ℝ) ^ 2 / (K : ℝ) ^ 2) := by
            intro S T
            by_cases hS : S.card ≤ D
            · by_cases hT : T.card ≤ D
              · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
                have h1 : ((S \ J).card : ℝ) ≤ (D : ℝ) := by
                  exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hS
                have h2 : ((T \ J).card : ℝ) ≤ (D : ℝ) := by
                  exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hT
                nlinarith
              · rw [fourierCoeff_eq_zero_of_mem_lowDegree hg_deg (Nat.lt_of_not_ge hT)]; simp
            · rw [fourierCoeff_eq_zero_of_mem_lowDegree hg_deg (Nat.lt_of_not_ge hS)]; simp
          calc ∑ S : Finset ι, ∑ T : Finset ι,
                fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
                  (((S \ J).card : ℝ) * ((T \ J).card : ℝ) / (K : ℝ) ^ 2)
              ≤ ∑ S : Finset ι, ∑ T : Finset ι,
                  fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 * ((D : ℝ) ^ 2 / (K : ℝ) ^ 2) :=
                Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun T _ ↦ hper S T
            _ = ((D : ℝ) ^ 2 / (K : ℝ) ^ 2) *
                  ((∑ S : Finset ι, fourierCoeff g S ^ 2) *
                    (∑ T : Finset ι, fourierCoeff g T ^ 2)) := by
                rw [Finset.sum_mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun S _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun T _ ↦ by ring
            _ = ((D : ℝ) ^ 2 / (K : ℝ) ^ 2) * E ^ 2 := by rw [hE_sq, ← sq]
        have hterm2 : ∑ S : Finset ι, ∑ T : Finset ι,
            fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
              (∑ i : ι, if i ∈ S \ J ∧ i ∈ T \ J then 1 / (K : ℝ) else 0) ≤
            ((D : ℝ) * τ / (K : ℝ)) * E := by
          have hrew : ∑ S : Finset ι, ∑ T : Finset ι,
              fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
                (∑ i : ι, if i ∈ S \ J ∧ i ∈ T \ J then 1 / (K : ℝ) else 0) =
              (1 / (K : ℝ)) * ∑ i ∈ Finset.univ \ J, influence i g ^ 2 := by
            have h1 : ∀ S T : Finset ι,
                fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
                  (∑ i : ι, if i ∈ S \ J ∧ i ∈ T \ J then 1 / (K : ℝ) else 0) =
                ∑ i : ι, if i ∉ J then
                  (1 / (K : ℝ)) *
                    ((if i ∈ S then fourierCoeff g S ^ 2 else 0) *
                      (if i ∈ T then fourierCoeff g T ^ 2 else 0))
                else 0 := fun S T ↦ by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hiJ : i ∈ J <;> by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
                simp [hiJ, hiS, hiT, mul_comm]
            simp_rw [h1]
            conv_lhs => arg 2; ext S; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            have hfilt : (Finset.univ \ J : Finset ι) =
                Finset.univ.filter fun i : ι ↦ i ∉ J := by
              ext i; simp
            rw [hfilt, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hiJ : i ∈ J
            · simp [hiJ]
            · simp only [hiJ, not_false_eq_true, ↓reduceIte]
              rw [influence_eq_sum_fourierCoeff_sq, Finset.sum_filter, sq, Finset.sum_mul_sum,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              rw [Finset.mul_sum]
          rw [hrew]
          have htot_g : totalInfluence g ≤ (D : ℝ) * E := by
            rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, ← hE_sq, Finset.mul_sum]
            refine Finset.sum_le_sum fun S _ ↦ ?_
            by_cases hS : S.card ≤ D
            · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (sq_nonneg _)
            · rw [fourierCoeff_eq_zero_of_mem_lowDegree hg_deg (Nat.lt_of_not_ge hS)]; simp
          calc (1 / (K : ℝ)) * ∑ i ∈ Finset.univ \ J, influence i g ^ 2
              ≤ (1 / (K : ℝ)) * ∑ i ∈ Finset.univ \ J, τ * influence i g := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
                have hni : i ∉ J := (Finset.mem_sdiff.mp hi).2
                rw [sq]
                exact mul_le_mul_of_nonneg_right (hg_inf i hni) (influence_nonneg i g)
            _ = (τ / (K : ℝ)) * ∑ i ∈ Finset.univ \ J, influence i g := by
                rw [← Finset.mul_sum]; ring
            _ ≤ (τ / (K : ℝ)) * totalInfluence g := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun i _ _ ↦ influence_nonneg i g
            _ ≤ (τ / (K : ℝ)) * ((D : ℝ) * E) :=
                mul_le_mul_of_nonneg_left htot_g (by positivity)
            _ = ((D : ℝ) * τ / (K : ℝ)) * E := by ring
        have hstep : 𝔼 b : ι → Fin K, W b j ^ 2 ≤
            ((D : ℝ) ^ 2 / (K : ℝ) ^ 2) * E ^ 2 + ((D : ℝ) * τ / (K : ℝ)) * E := by
          calc 𝔼 b : ι → Fin K, W b j ^ 2
              ≤ 𝔼 b : ι → Fin K,
                  ∑ S : Finset ι, ∑ T : Finset ι, ∑ i₁ ∈ S \ J, ∑ i₂ ∈ T \ J,
                    fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
                      (if b i₁ = j ∧ b i₂ = j then (1 : ℝ) else 0) :=
                Finset.expect_le_expect fun b _ ↦ hW_sq_le b
            _ = ∑ S : Finset ι, ∑ T : Finset ι,
                  𝔼 b : ι → Fin K, ∑ i₁ ∈ S \ J, ∑ i₂ ∈ T \ J,
                    fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
                      (if b i₁ = j ∧ b i₂ = j then (1 : ℝ) else 0) := by
                rw [Finset.expect_sum_comm]
                refine Finset.sum_congr rfl fun S _ ↦ Finset.expect_sum_comm _ _ _
            _ ≤ ∑ S : Finset ι, ∑ T : Finset ι,
                  fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
                    (((S \ J).card : ℝ) * ((T \ J).card : ℝ) / (K : ℝ) ^ 2 +
                      ∑ i : ι, if i ∈ S \ J ∧ i ∈ T \ J then 1 / (K : ℝ) else 0) :=
                Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun T _ ↦ hpair S T
            _ = (∑ S : Finset ι, ∑ T : Finset ι,
                  fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
                    (((S \ J).card : ℝ) * ((T \ J).card : ℝ) / (K : ℝ) ^ 2)) +
                (∑ S : Finset ι, ∑ T : Finset ι,
                  fourierCoeff g S ^ 2 * fourierCoeff g T ^ 2 *
                    (∑ i : ι, if i ∈ S \ J ∧ i ∈ T \ J then 1 / (K : ℝ) else 0)) := by
                simp_rw [mul_add, Finset.sum_add_distrib]
            _ ≤ ((D : ℝ) ^ 2 / (K : ℝ) ^ 2) * E ^ 2 + ((D : ℝ) * τ / (K : ℝ)) * E :=
                add_le_add hterm1 hterm2
        have hcomp : ((D : ℝ) ^ 2 / (K : ℝ) ^ 2) * E ^ 2 ≤ ((D : ℝ) * τ / (K : ℝ)) * E := by
          have h1 : (D : ℝ) * E / (K : ℝ) ≤ τ := by
            rw [div_le_iff₀ hK_pos]
            have := (div_le_iff₀ hτ_pos).mp hK_ge
            linarith
          have h2 : ((D : ℝ) ^ 2 / (K : ℝ) ^ 2) * E ^ 2 =
              ((D : ℝ) * E / (K : ℝ)) * ((D : ℝ) * E / (K : ℝ)) := by ring
          rw [h2]
          calc ((D : ℝ) * E / (K : ℝ)) * ((D : ℝ) * E / (K : ℝ))
              ≤ τ * ((D : ℝ) * E / (K : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = ((D : ℝ) * τ / (K : ℝ)) * E := by ring
        rw [show (2 * (D : ℝ) * τ / (K : ℝ)) * E =
          ((D : ℝ) * τ / (K : ℝ)) * E + ((D : ℝ) * τ / (K : ℝ)) * E by ring]
        linarith
      -- Step 3d: Reverse Cauchy–Schwarz for each `j` + sum over `j : Fin K`.
      have hper_j_lb : ∀ j : Fin K,
          E / (K : ℝ) ≤ Real.sqrt (2 * (D : ℝ) * τ) * 𝔼 b : ι → Fin K, Real.sqrt (W b j) := by
        intro j
        have hrev := cube_expect_sq_le_sq_expect_mul_expect_pow_four
          (fun b : ι → Fin K ↦ Real.sqrt (W b j)) (fun b ↦ Real.sqrt_nonneg _)
        have hsq : (fun b : ι → Fin K ↦ Real.sqrt (W b j) ^ 2) = fun b ↦ W b j :=
          funext fun b ↦ Real.sq_sqrt (hW0 b j)
        have hp4 : (fun b : ι → Fin K ↦ Real.sqrt (W b j) ^ 4) = fun b ↦ W b j ^ 2 :=
          funext fun b ↦ by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (hW0 b j)]
        rw [hsq, hp4] at hrev
        have hcube : (E / (K : ℝ)) ^ 3 ≤
            (𝔼 b : ι → Fin K, Real.sqrt (W b j)) ^ 2 * ((2 * (D : ℝ) * τ / (K : ℝ)) * E) := by
          calc (E / (K : ℝ)) ^ 3
              ≤ (𝔼 b : ι → Fin K, W b j) ^ 3 := pow_le_pow_left₀ (by positivity) (hfirst j) 3
            _ ≤ (𝔼 b : ι → Fin K, Real.sqrt (W b j)) ^ 2 * 𝔼 b : ι → Fin K, W b j ^ 2 := hrev
            _ ≤ (𝔼 b : ι → Fin K, Real.sqrt (W b j)) ^ 2 *
                  ((2 * (D : ℝ) * τ / (K : ℝ)) * E) :=
                mul_le_mul_of_nonneg_left (hsecond j) (sq_nonneg _)
        have hsq_le : (E / (K : ℝ)) ^ 2 ≤
            (Real.sqrt (2 * (D : ℝ) * τ) * 𝔼 b : ι → Fin K, Real.sqrt (W b j)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hpos : 0 < E / (K : ℝ) := by positivity
          have hrew : (2 * (D : ℝ) * τ / (K : ℝ)) * E = (2 * (D : ℝ) * τ) * (E / (K : ℝ)) := by
            ring
          rw [hrew] at hcube
          nlinarith [pow_succ (E / (K : ℝ)) 2]
        have hrhs0 : 0 ≤ Real.sqrt (2 * (D : ℝ) * τ) * 𝔼 b : ι → Fin K, Real.sqrt (W b j) :=
          mul_nonneg (Real.sqrt_nonneg _) (Finset.expect_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
        nlinarith [show 0 ≤ E / (K : ℝ) by positivity]
      have hE_le : E ≤ Real.sqrt (2 * (D : ℝ) * τ) * (2 * (D : ℝ) * (18 : ℝ) ^ D) := by
        calc E = ∑ _j : Fin K, (E / (K : ℝ)) := by
              simp [mul_div_cancel₀ _ hK_pos.ne']
          _ ≤ ∑ j : Fin K,
                Real.sqrt (2 * (D : ℝ) * τ) * 𝔼 b : ι → Fin K, Real.sqrt (W b j) :=
              Finset.sum_le_sum fun j _ ↦ hper_j_lb j
          _ = Real.sqrt (2 * (D : ℝ) * τ) * 𝔼 b : ι → Fin K, ∑ j : Fin K, Real.sqrt (W b j) := by
              rw [← Finset.mul_sum, Finset.expect_sum_comm]
          _ ≤ Real.sqrt (2 * (D : ℝ) * τ) * 𝔼 _b : ι → Fin K, (2 * (D : ℝ) * (18 : ℝ) ^ D) :=
              mul_le_mul_of_nonneg_left
                (Finset.expect_le_expect fun b _ ↦ hsum_sqrt_W b) (Real.sqrt_nonneg _)
          _ = Real.sqrt (2 * (D : ℝ) * τ) * (2 * (D : ℝ) * (18 : ℝ) ^ D) := by
              rw [Finset.expect_const Finset.univ_nonempty]
      have hE_sq_le : E ^ 2 ≤ ε ^ 2 := by
        calc E ^ 2
            ≤ (Real.sqrt (2 * (D : ℝ) * τ) * (2 * (D : ℝ) * (18 : ℝ) ^ D)) ^ 2 :=
              pow_le_pow_left₀ hE0 hE_le 2
          _ = (2 * (D : ℝ) * τ) * (4 * (D : ℝ) ^ 2 * (324 : ℝ) ^ D) := by
              rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, ← pow_mul, mul_comm D 2,
                pow_mul]
              norm_num
          _ = ε ^ 2 := by
              simp only [τ]
              field_simp [hD_pos.ne']
              ring
      nlinarith

end CslibFrontier.Foundations.BooleanAnalysis
