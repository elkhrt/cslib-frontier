module

public import CslibFrontier.Computability.Complexity.BlackBoxTFNP.Lifting
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetry and Counting Helpers for Black-Box TFNP Lifting

This module provides reusable equivalence-based symmetry lemmas for verifying uniform marginal
extension (`UniformExtension`), constant singleton consistency ratios, and stratified neighborhood
regularity in tiling-optimality arguments, together with elementary finite-set extension helpers.
-/

public section

namespace CslibFrontier.Computability.Complexity.BlackBoxTFNP

/-! ### Symmetry Criteria for Regularity and Uniform Extension -/

/-- If bijections of `R.Input` preserving `X` act transitively on `P₂` (via extension) and
bijections of `R.PA` preserving `P₂` act transitively on `X` (via extension), and at least one
`κ₀ ∈ P₂` extends to some `x₀ ∈ X`, then `UniformExtension X P₂` holds. -/
theorem uniformExtension_of_symm {R : SearchProblemInstance}
    {X : Set R.Input} {P₂ : Finset R.PA}
    {κ₀ : R.PA} {x₀ : R.Input}
    (hκ₀ : κ₀ ∈ P₂) (hx₀ : x₀ ∈ X) (hext₀ : PartialAssignment.Extends x₀ κ₀)
    (hP₂_trans : ∀ κ₁ ∈ P₂, ∀ κ₂ ∈ P₂,
      ∃ e : R.Input ≃ R.Input,
        (∀ x, e x ∈ X ↔ x ∈ X) ∧
        (∀ x, PartialAssignment.Extends (e x) κ₂ ↔ PartialAssignment.Extends x κ₁))
    (hX_trans : ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      ∃ e : R.PA ≃ R.PA,
        (∀ κ, e κ ∈ P₂ ↔ κ ∈ P₂) ∧
        (∀ κ, PartialAssignment.Extends x₂ (e κ) ↔ PartialAssignment.Extends x₁ κ)) :
    UniformExtension X P₂ := by
  classical
  let c₁ : ℕ := (cfilter Finset.univ fun x : R.Input ↦
    x ∈ X ∧ PartialAssignment.Extends x κ₀).card
  let c₂ : ℕ := (cfilter P₂ fun κ ↦ PartialAssignment.Extends x₀ κ).card
  have hc₁_pos : 0 < c₁ :=
    Finset.card_pos.mpr ⟨x₀, by simp [hx₀, hext₀]⟩
  refine uniformExtension_of_regular (c₂ := c₂) ⟨x₀, hx₀⟩ ⟨κ₀, hκ₀⟩ hc₁_pos ?_ ?_
  · intro κ hκ
    obtain ⟨e, heX, heExt⟩ := hP₂_trans κ₀ hκ₀ κ hκ
    symm
    refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ e.injective h) (fun y hy ↦ ?_)
    · simp only [mem_cfilter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨(heX x).mpr hx.1, (heExt x).mpr hx.2⟩
    · simp only [mem_cfilter, Finset.mem_univ, true_and] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [mem_cfilter, Finset.mem_univ, true_and]
      exact ⟨(heX (e.symm y)).mp (by simpa using hy.1),
        (heExt (e.symm y)).mp (by simpa using hy.2)⟩
  · intro x hx
    obtain ⟨e, heP, heExt⟩ := hX_trans x₀ hx₀ x hx
    symm
    refine Finset.card_bij (fun κ _ ↦ e κ) (fun κ hκ ↦ ?_)
      (fun _ _ _ _ h ↦ e.injective h) (fun κ' hκ' ↦ ?_)
    · simp only [mem_cfilter] at hκ ⊢
      exact ⟨(heP κ).mpr hκ.1, (heExt κ).mpr hκ.2⟩
    · simp only [mem_cfilter] at hκ'
      refine ⟨e.symm κ', ?_, e.apply_symm_apply κ'⟩
      simp only [mem_cfilter]
      exact ⟨(heP (e.symm κ')).mp (by simpa using hκ'.1),
        (heExt (e.symm κ')).mp (by simpa using hκ'.2)⟩

/-- If an equivalence `e : V ≃ V` preserves `Adj` and maps `S` onto `S`, then `v` and `e v` have
the same number of `Adj`-neighbors in `S`. -/
theorem card_filter_adj_eq_of_equiv {V : Type*}
    {Adj : V → V → Prop} [DecidableRel Adj] {S : Finset V} {v₁ v₂ : V}
    (e : V ≃ V) (heAdj : ∀ u w, Adj (e u) (e w) ↔ Adj u w)
    (heS : ∀ w, e w ∈ S ↔ w ∈ S) (hev : e v₁ = v₂) :
    (S.filter fun w ↦ Adj v₁ w).card = (S.filter fun w ↦ Adj v₂ w).card := by
  refine Finset.card_bij (fun w _ ↦ e w) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ e.injective h) (fun u hu ↦ ?_)
  · simp only [Finset.mem_filter] at hw ⊢
    exact ⟨(heS w).mpr hw.1, hev ▸ (heAdj v₁ w).mpr hw.2⟩
  · simp only [Finset.mem_filter] at hu
    refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
    simp only [Finset.mem_filter]
    refine ⟨(heS (e.symm u)).mp (by simpa using hu.1), ?_⟩
    have h := (heAdj v₁ (e.symm u)).mp
    rw [hev, e.apply_symm_apply] at h
    exact h hu.2

/-- If a family of `Adj`-preserving equivalences acts transitively on `V₀` while preserving `S`,
then there is a uniform degree `d` such that every `v ∈ V₀` has `d` neighbors in `S`. -/
theorem exists_const_deg_of_transitive {V : Type*}
    {Adj : V → V → Prop} [DecidableRel Adj] {V₀ S : Finset V}
    (htrans : ∀ v₁ ∈ V₀, ∀ v₂ ∈ V₀,
      ∃ e : V ≃ V, (∀ u w, Adj (e u) (e w) ↔ Adj u w) ∧
        (∀ w, e w ∈ S ↔ w ∈ S) ∧ e v₁ = v₂) :
    ∃ d : ℕ, ∀ v ∈ V₀, (S.filter fun w ↦ Adj v w).card = d := by
  by_cases hne : V₀.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    refine ⟨(S.filter fun w ↦ Adj v₀ w).card, fun v hv ↦ ?_⟩
    obtain ⟨e, heAdj, heS, hev⟩ := htrans v₀ hv₀ v hv
    exact (card_filter_adj_eq_of_equiv e heAdj heS hev).symm
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, fun v hv ↦ by simp [hne] at hv⟩

/-- Positive-degree variant: if additionally every `w ∈ Vk` has at least one neighbor in `V₀`,
then the uniform degree `d` is strictly positive. -/
theorem exists_pos_const_deg_of_transitive {V : Type*}
    {Adj : V → V → Prop} [DecidableRel Adj] {Vk V₀ : Finset V}
    (htrans : ∀ w₁ ∈ Vk, ∀ w₂ ∈ Vk,
      ∃ e : V ≃ V, (∀ u v, Adj (e u) (e v) ↔ Adj u v) ∧
        (∀ v, e v ∈ V₀ ↔ v ∈ V₀) ∧ e w₁ = w₂)
    (hex : ∀ w ∈ Vk, ∃ v ∈ V₀, Adj w v) :
    ∃ d : ℕ, 0 < d ∧ ∀ w ∈ Vk, (V₀.filter fun v ↦ Adj w v).card = d := by
  by_cases hne : Vk.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne
    obtain ⟨v₀, hv₀, hadj₀⟩ := hex w₀ hw₀
    have hpos : 0 < (V₀.filter fun v ↦ Adj w₀ v).card :=
      Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, hadj₀⟩⟩
    refine ⟨(V₀.filter fun v ↦ Adj w₀ v).card, hpos, fun w hw ↦ ?_⟩
    obtain ⟨e, heAdj, heV₀, hew⟩ := htrans w₀ hw₀ w hw
    exact (card_filter_adj_eq_of_equiv e heAdj heV₀ hew).symm
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, Nat.one_pos, fun w hw ↦ by simp [hne] at hw⟩

/-- Transport a `Tiling` / `MainTheorem` condition (2c) across an order-preserving bijection
between `(X, P₂)` and `(X', P₂')`. -/
theorem uniformExtension_of_equiv {R₁ R₂ : SearchProblemInstance}
    {X₁ : Set R₁.Input} {P₂₁ : Finset R₁.PA}
    {X₂ : Set R₂.Input} {P₂₂ : Finset R₂.PA}
    (eX : {x : R₁.Input // x ∈ X₁} ≃ {x : R₂.Input // x ∈ X₂})
    (eP : {κ : R₁.PA // κ ∈ P₂₁} ≃ {κ : R₂.PA // κ ∈ P₂₂})
    (hext : ∀ (x : {x // x ∈ X₁}) (κ : {κ // κ ∈ P₂₁}),
      PartialAssignment.Extends (eX x).val (eP κ).val ↔ PartialAssignment.Extends x.val κ.val)
    (hU : UniformExtension X₁ P₂₁) :
    UniformExtension X₂ P₂₂ := by
  classical
  have hX₂ne : X₂.Nonempty := by
    obtain ⟨x₁, hx₁⟩ := hU.1
    exact ⟨(eX ⟨x₁, hx₁⟩).val, (eX ⟨x₁, hx₁⟩).property⟩
  have hP₂₂ne : P₂₂.Nonempty := by
    obtain ⟨κ₁, hκ₁⟩ := hU.2.1
    exact ⟨(eP ⟨κ₁, hκ₁⟩).val, (eP ⟨κ₁, hκ₁⟩).property⟩
  have hcardP : P₂₂.card = P₂₁.card := by
    have h := Fintype.card_congr eP
    simpa [Fintype.card_coe] using h.symm
  have hcardX :
      (cfilter Finset.univ fun y : R₂.Input ↦ y ∈ X₂).card =
      (cfilter Finset.univ fun y : R₁.Input ↦ y ∈ X₁).card := by
    have h1 : (cfilter Finset.univ fun y : R₁.Input ↦ y ∈ X₁).card =
        Fintype.card {x : R₁.Input // x ∈ X₁} := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)
    have h2 : (cfilter Finset.univ fun y : R₂.Input ↦ y ∈ X₂).card =
        Fintype.card {x : R₂.Input // x ∈ X₂} := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)
    rw [h1, h2]
    exact (Fintype.card_congr eX).symm
  have hcardExt : ∀ κ : {κ // κ ∈ P₂₁},
      (cfilter Finset.univ fun y : R₂.Input ↦
        y ∈ X₂ ∧ PartialAssignment.Extends y (eP κ).val).card =
      (cfilter Finset.univ fun y : R₁.Input ↦
        y ∈ X₁ ∧ PartialAssignment.Extends y κ.val).card := by
    intro κ
    symm
    refine Finset.card_bij
      (fun y hy ↦ (eX ⟨y, (mem_cfilter.mp hy).2.1⟩).val)
      (fun y hy ↦ ?_)
      (fun y₁ hy₁ y₂ hy₂ h ↦ ?_)
      (fun z hz ↦ ?_)
    · simp only [mem_cfilter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨(eX ⟨y, hy.1⟩).property, (hext ⟨y, hy.1⟩ κ).mpr hy.2⟩
    · have hsub : eX ⟨y₁, (mem_cfilter.mp hy₁).2.1⟩ =
          eX ⟨y₂, (mem_cfilter.mp hy₂).2.1⟩ := Subtype.ext h
      exact congrArg Subtype.val (eX.injective hsub)
    · simp only [mem_cfilter, Finset.mem_univ, true_and] at hz
      let y := eX.symm ⟨z, hz.1⟩
      refine ⟨y.val, ?_, by simp [y]⟩
      simp only [mem_cfilter, Finset.mem_univ, true_and]
      refine ⟨y.property, (hext y κ).mp ?_⟩
      simpa [y] using hz.2
  refine ⟨hX₂ne, hP₂₂ne, fun κ₂ hκ₂ ↦ ?_, fun x₂ hx₂ ↦ ?_⟩
  · let κ₁ := eP.symm ⟨κ₂, hκ₂⟩
    obtain ⟨x₁, hx₁, hxk⟩ := hU.2.2.1 κ₁.val κ₁.property
    refine ⟨(eX ⟨x₁, hx₁⟩).val, (eX ⟨x₁, hx₁⟩).property, ?_⟩
    have h := (hext ⟨x₁, hx₁⟩ κ₁).mpr hxk
    simpa [κ₁] using h
  · let x₁ := eX.symm ⟨x₂, hx₂⟩
    have hsum :
        ∑ κ₂ ∈ cfilter P₂₂ (fun κ ↦ PartialAssignment.Extends x₂ κ),
          ((1 : ℝ) / ((cfilter Finset.univ fun y : R₂.Input ↦
            y ∈ X₂ ∧ PartialAssignment.Extends y κ₂).card : ℝ)) =
        ∑ κ₁ ∈ cfilter P₂₁ (fun κ ↦ PartialAssignment.Extends x₁.val κ),
          ((1 : ℝ) / ((cfilter Finset.univ fun y : R₁.Input ↦
            y ∈ X₁ ∧ PartialAssignment.Extends y κ₁).card : ℝ)) := by
      symm
      refine Finset.sum_bij
        (fun κ₁ hκ₁ ↦ (eP ⟨κ₁, (mem_cfilter.mp hκ₁).1⟩).val)
        (fun κ₁ hκ₁ ↦ ?_)
        (fun κ₁ h₁ κ₁' h₁' h ↦ ?_)
        (fun κ₂ hκ₂ ↦ ?_)
        (fun κ₁ hκ₁ ↦ ?_)
      · simp only [mem_cfilter] at hκ₁ ⊢
        refine ⟨(eP ⟨κ₁, hκ₁.1⟩).property, ?_⟩
        have h := (hext x₁ ⟨κ₁, hκ₁.1⟩).mpr hκ₁.2
        simpa [x₁] using h
      · have hsub : eP ⟨κ₁, (mem_cfilter.mp h₁).1⟩ =
            eP ⟨κ₁', (mem_cfilter.mp h₁').1⟩ := Subtype.ext h
        exact congrArg Subtype.val (eP.injective hsub)
      · simp only [mem_cfilter] at hκ₂
        let κ₁ := eP.symm ⟨κ₂, hκ₂.1⟩
        refine ⟨κ₁.val, ?_, by simp [κ₁]⟩
        simp only [mem_cfilter]
        refine ⟨κ₁.property, (hext x₁ κ₁).mp ?_⟩
        simpa [x₁, κ₁] using hκ₂.2
      · congr 2
        exact_mod_cast (hcardExt ⟨κ₁, (mem_cfilter.mp hκ₁).1⟩).symm
    have hUx₁ := hU.2.2.2 x₁.val x₁.property
    rw [hcardP, hcardX, hsum]
    exact hUx₁

/-- Elementary subset-extension lemma: if `A ⊆ B` and `A.card ≤ m ≤ B.card`, there exists
`C` with `A ⊆ C ⊆ B` and `C.card = m`. -/
theorem exists_subset_between_card_eq {α : Type*}
    {A B : Finset α} {m : ℕ} (hAB : A ⊆ B) (hAm : A.card ≤ m) (hmB : m ≤ B.card) :
    ∃ C : Finset α, A ⊆ C ∧ C ⊆ B ∧ C.card = m := by
  classical
  have hdiff : m - A.card ≤ (B \ A).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB]
    omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨A ∪ D, Finset.subset_union_left,
    Finset.union_subset hAB (hDsub.trans Finset.sdiff_subset), ?_⟩
  have hdisj : Disjoint A D :=
    Finset.disjoint_sdiff.mono_right hDsub
  rw [Finset.card_union_of_disjoint hdisj, hDcard]
  omega

/-- Extend an equivalence between two finite subsets of equal size to a permutation of the
ambient finite type. -/
theorem exists_perm_extending_equiv {α : Type*} [Finite α]
    {S T : Finset α} (e : S ≃ T) :
    ∃ σ : Equiv.Perm α, ∀ x (hx : x ∈ S), σ x = (e ⟨x, hx⟩).val := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hcard : S.card = T.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr e
  have hcompl : (Finset.univ \ S).card = (Finset.univ \ T).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
      Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T), hcard]
  let eCompl : {x : α // x ∉ S} ≃ {y : α // y ∉ T} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {x : α // x ∉ S} = (Finset.univ \ S).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)
      have h2 : Fintype.card {y : α // y ∉ T} = (Finset.univ \ T).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun y ↦ by simp)
      rw [h1, h2, hcompl])
  let σ : Equiv.Perm α :=
    { toFun := fun x ↦ if hx : x ∈ S then (e ⟨x, hx⟩).val else (eCompl ⟨x, hx⟩).val
      invFun := fun y ↦ if hy : y ∈ T then (e.symm ⟨y, hy⟩).val else (eCompl.symm ⟨y, hy⟩).val
      left_inv := fun x ↦ by
        by_cases hx : x ∈ S
        · simp [hx]
        · have hnot : (eCompl ⟨x, hx⟩).val ∉ T := (eCompl ⟨x, hx⟩).property
          simp [hx, hnot]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ T
        · simp [hy]
        · have hnot : (eCompl.symm ⟨y, hy⟩).val ∉ S := (eCompl.symm ⟨y, hy⟩).property
          simp [hy, hnot] }
  refine ⟨σ, fun x hx ↦ ?_⟩
  simp [σ, hx]

end CslibFrontier.Computability.Complexity.BlackBoxTFNP
