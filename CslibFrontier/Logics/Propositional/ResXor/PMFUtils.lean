module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Tactic.Positivity

/-!
# Discrete `PMF` Expectation, Probability, and Uniform Distribution Helpers

Lightweight `ENNReal`-valued expectation (`pmfExpect`), event probability (`pmfProb`), Markov
inequality (`pmfProb_markov`), finite union bound (`pmfProb_iUnion_finset_le`), pushforward
(`mapPMF`), and uniform finset/fintype distributions (`uniformFinsetPMF`, `uniformFintypePMF`)
built over `Mathlib.Probability.ProbabilityMassFunction`.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResXor

open scoped ENNReal

section PMFExpect

/-- `ENNReal`-valued expectation of a nonnegative function under a `PMF`. -/
noncomputable def pmfExpect {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, p a * f a

/-- Probability of an event `E` under a `PMF` as an `ENNReal` expectation. -/
noncomputable def pmfProb {α : Type*} (p : PMF α) (E : Set α) : ℝ≥0∞ :=
  pmfExpect p (Set.indicator E (fun _ => 1))

/-- Characterization of `pmfProb` as indicator expectation. -/
theorem pmfProb_eq_expect {α : Type*} (p : PMF α) (E : Set α) :
    pmfProb p E = pmfExpect p (Set.indicator E (fun _ => 1)) := by
  unfold pmfProb; rfl

theorem pmfExpect_pure {α : Type*} (a : α) (f : α → ℝ≥0∞) :
    pmfExpect (PMF.pure a) f = f a := by
  simp [pmfExpect, PMF.pure_apply]

theorem pmfExpect_bind {α β : Type*} (p : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    pmfExpect (p.bind k) f = pmfExpect p (fun a => pmfExpect (k a) f) := by
  simp only [pmfExpect, PMF.bind_apply]
  trans ∑' b, ∑' a, p a * k a b * f b
  · refine tsum_congr fun b => ?_
    rw [ENNReal.tsum_mul_right]
  · rw [tsum_comm]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    rw [mul_assoc]

/-- Pushforward of a `PMF` along a function `g : α → β`. -/
noncomputable def mapPMF {α β : Type*} (p : PMF α) (g : α → β) : PMF β :=
  p.bind fun a => PMF.pure (g a)

theorem mem_support_mapPMF_iff {α β : Type*} (p : PMF α) (g : α → β) (b : β) :
    b ∈ (mapPMF p g).support ↔ ∃ a ∈ p.support, g a = b := by
  simp only [mapPMF, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

theorem pmfExpect_map {α β : Type*} (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    pmfExpect (mapPMF p g) f = pmfExpect p (fun a => f (g a)) := by
  rw [mapPMF, pmfExpect_bind]
  simp only [pmfExpect_pure]

/-- Uniform probability mass function on a nonempty finite set `s`. -/
noncomputable def uniformFinsetPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  refine ⟨fun a => if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0, ?_⟩
  have h1 : ∑ a ∈ s, (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) =
      ∑ _a ∈ s, (s.card : ℝ≥0∞)⁻¹ :=
    Finset.sum_congr rfl fun a ha => by simp [ha]
  have hsum : ∑ a ∈ s, (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) = 1 := by
    rw [h1, Finset.sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hs.card_ne_zero) (ENNReal.natCast_ne_top _)]
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero fun a ha => by simp [ha]

theorem uniformFinsetPMF_apply {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (a : α) :
    uniformFinsetPMF s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  have hcoe : uniformFinsetPMF s hs a = (uniformFinsetPMF s hs).1 a := rfl
  rw [hcoe]
  unfold uniformFinsetPMF
  by_cases ha : a ∈ s <;> simp [ha]

theorem mem_support_uniformFinsetPMF_iff {α : Type*} (s : Finset α) (hs : s.Nonempty) (a : α) :
    a ∈ (uniformFinsetPMF s hs).support ↔ a ∈ s := by
  classical
  rw [PMF.mem_support_iff, uniformFinsetPMF_apply]
  by_cases ha : a ∈ s
  · simp [ha, ENNReal.natCast_ne_top]
  · simp [ha]

/-- Uniform probability mass function on a nonempty finite type `α`. -/
noncomputable def uniformFintypePMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  uniformFinsetPMF Finset.univ Finset.univ_nonempty

theorem uniformFintypePMF_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    uniformFintypePMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniformFintypePMF, uniformFinsetPMF_apply]
  simp

theorem pmfExpect_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞) :
    pmfExpect (uniformFintypePMF α) f =
      (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a : α, f a := by
  simp only [pmfExpect, uniformFintypePMF_apply, tsum_fintype, Finset.mul_sum]

theorem pmfExpect_uniformOfFinset {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ≥0∞) :
    pmfExpect (uniformFinsetPMF s hs) f =
      (s.card : ℝ≥0∞)⁻¹ * ∑ a ∈ s, f a := by
  classical
  simp only [pmfExpect, uniformFinsetPMF_apply]
  rw [tsum_eq_sum (s := s) (fun a ha => by simp [ha]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => by simp [ha]

theorem pmfExpect_mono {α : Type*} (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) :
    pmfExpect p f ≤ pmfExpect p g :=
  tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)

theorem pmfExpect_mono_on_support {α : Type*} (p : PMF α) {f g : α → ℝ≥0∞}
    (h : ∀ a ∈ p.support, f a ≤ g a) : pmfExpect p f ≤ pmfExpect p g := by
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul' le_rfl (h a ha)
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

theorem pmfExpect_const {α : Type*} (p : PMF α) (c : ℝ≥0∞) :
    pmfExpect p (fun _ => c) = c := by
  simp [pmfExpect, ENNReal.tsum_mul_right, p.tsum_coe]

theorem pmfProb_compl_add {α : Type*} (p : PMF α) (E : Set α) :
    pmfProb p E + pmfProb p Eᶜ = 1 := by
  classical
  simp only [pmfProb, pmfExpect, ← tsum_add]
  have h1 : ∀ a : α, p a * E.indicator (fun _ => (1 : ℝ≥0∞)) a +
      p a * Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) a = p a := fun a => by
    by_cases ha : a ∈ E <;> simp [ha]
  simp_rw [h1]
  exact p.tsum_coe

theorem pmfProb_le_one {α : Type*} (p : PMF α) (E : Set α) : pmfProb p E ≤ 1 := by
  have := pmfProb_compl_add p E
  exact le_self_add.trans this.le

theorem pmfProb_mono {α : Type*} (p : PMF α) {E₁ E₂ : Set α} (h : E₁ ⊆ E₂) :
    pmfProb p E₁ ≤ pmfProb p E₂ :=
  pmfExpect_mono p fun a => by
    by_cases ha : a ∈ E₁
    · simp [ha, h ha]
    · simp [ha]

theorem pmfProb_iUnion_finset_le {α ι : Type*} (p : PMF α) (s : Finset ι) (E : ι → Set α) :
    pmfProb p (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, pmfProb p (E i) := by
  classical
  simp only [pmfProb, pmfExpect]
  have hswap : ∑ i ∈ s, ∑' a : α, p a * (E i).indicator (fun _ => 1) a =
      ∑' a : α, ∑ i ∈ s, p a * (E i).indicator (fun _ => 1) a := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, ← tsum_add]
      refine tsum_congr fun a =>
        (Finset.sum_insert (f := fun j => p a * (E j).indicator (fun _ => 1) a) hi).symm
  rw [hswap]
  refine tsum_le_tsum fun a => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul' le_rfl ?_
  by_cases ha : a ∈ ⋃ i ∈ s, E i
  · rw [Set.indicator_of_mem ha]
    simp only [Set.mem_iUnion, exists_prop] at ha
    obtain ⟨i, his, hai⟩ := ha
    calc
      (1 : ℝ≥0∞) = (E i).indicator (fun _ => 1) a := by simp [hai]
      _ ≤ ∑ j ∈ s, (E j).indicator (fun _ => 1) a :=
        Finset.single_le_sum (f := fun j => (E j).indicator (fun _ => (1 : ℝ≥0∞)) a)
          (fun _ _ => bot_le) his
  · simp [ha]

theorem pmfProb_markov {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    c * pmfProb p {a | c ≤ f a} ≤ pmfExpect p f := by
  simp only [pmfProb, pmfExpect, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : c ≤ f a
  · have hmem : a ∈ {a | c ≤ f a} := ha
    rw [Set.indicator_of_mem hmem, mul_one, mul_comm c (p a)]
    exact mul_le_mul' le_rfl ha
  · have hnot : a ∉ {a | c ≤ f a} := ha
    simp [hnot]

theorem pmfProb_pure {α : Type*} (a : α) (E : Set α) :
    pmfProb (PMF.pure a) E = E.indicator (fun _ => 1) a := by
  simp [pmfProb, pmfExpect_pure]

theorem pmfProb_bind {α β : Type*} (p : PMF α) (k : α → PMF β) (E : Set β) :
    pmfProb (p.bind k) E = pmfExpect p (fun a => pmfProb (k a) E) :=
  pmfExpect_bind p k _

theorem pmfProb_map {α β : Type*} (p : PMF α) (f : α → β) (E : Set β) :
    pmfProb (mapPMF p f) E = pmfProb p (f ⁻¹' E) := by
  simp only [pmfProb, pmfExpect_map]
  rfl

theorem pmfProb_eq_zero_of_support_disjoint {α : Type*} (p : PMF α) {E : Set α}
    (h : ∀ a ∈ p.support, a ∉ E) : pmfProb p E = 0 := by
  rw [pmfProb, pmfExpect, tsum_eq_zero_iff]
  intro a
  by_cases ha : a ∈ p.support
  · simp [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

theorem pmfProb_mono_on_support {α : Type*} (p : PMF α) {E₁ E₂ : Set α}
    (h : ∀ a ∈ p.support, a ∈ E₁ → a ∈ E₂) : pmfProb p E₁ ≤ pmfProb p E₂ := by
  refine pmfExpect_mono_on_support p fun a ha => ?_
  by_cases h1 : a ∈ E₁
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (h a ha h1)]
  · simp [h1]

theorem pmfExpect_indicator_const {α : Type*} (p : PMF α) (E : Set α) (c : ℝ≥0∞) :
    pmfExpect p (E.indicator fun _ => c) = pmfProb p E * c := by
  simp only [pmfProb, pmfExpect, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ E <;> simp [ha]

theorem pmfExpect_const_mul {α : Type*} (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    pmfExpect p (fun a => c * f a) = c * pmfExpect p f := by
  unfold pmfExpect
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun a => mul_left_comm _ _ _

end PMFExpect

end CslibFrontier.Logics.Propositional.ResXor

end
