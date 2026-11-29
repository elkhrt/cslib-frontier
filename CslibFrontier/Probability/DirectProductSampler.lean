/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF.Uniform

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct-Product Sampling Concentration

Defines the single-coordinate replacement sampler `directProductSampler K x` on `Fin K → D`
(which draws an index `k` uniformly from `Fin K` and a background vector `y` uniformly from
`Fin K → D`, returning `Function.update y k x`), and proves an orthogonal-projection variance
bound showing that for any bounded score function `S : (Fin K → D) → [0, 1]`, a uniformly
random anchor `x ~ D` preserves the global mean `E[S]` within additive error `ε` with
probability at least `1 - δ` whenever `1 / (δ * ε²) ≤ K`.

## Main definitions and results

* `CslibFrontier.Probability.directProductSampler`: the direct-product neighborhood distribution
  on `Fin K → D` anchored at `x : D`.
* `CslibFrontier.Probability.directProductSampler_concentrates`: variance/Chebyshev
  concentration inequality for bounded functions on `Fin K → D`.
-/

public section

namespace CslibFrontier.Probability

open Finset
open scoped BigOperators

/-- Direct-product sampling distribution anchored at `x : D`: samples a coordinate `k : Fin K`
and a vector `y : Fin K → D` uniformly and independently, then replaces `y k` by `x`. -/
@[expose] noncomputable def directProductSampler {D : Type*} [Fintype D] [Nonempty D]
    (K : ℕ) [NeZero K] (x : D) : PMF (Fin K → D) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin K)).bind fun k ↦
    (Cslib.Probability.PMF.uniformOfFintype (Fin K → D)).map fun y ↦ Function.update y k x

private noncomputable def expectFin {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a : α, (μ a).toReal * f a

private noncomputable def probFin {α : Type*} [Fintype α] (μ : PMF α)
    (P : α → Prop) [DecidablePred P] : ℝ :=
  ∑ a ∈ Finset.univ.filter P, (μ a).toReal

private theorem expectFin_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) :
    expectFin μ (fun _ ↦ c) = c := by
  unfold expectFin
  rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

private theorem expectFin_add {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    expectFin μ (fun a ↦ f a + g a) = expectFin μ f + expectFin μ g := by
  unfold expectFin
  simp only [mul_add, Finset.sum_add_distrib]

private theorem expectFin_mul_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    expectFin μ (fun a ↦ c * f a) = c * expectFin μ f := by
  unfold expectFin
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem expectFin_mono {α : Type*} [Fintype α] (μ : PMF α) {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : expectFin μ f ≤ expectFin μ g :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

private theorem expectFin_nonneg {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    (h : ∀ a, 0 ≤ f a) : 0 ≤ expectFin μ f :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (h a)

private theorem expectFin_map {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (g : α → β) (f : β → ℝ) :
    expectFin (μ.map g) f = expectFin μ (f ∘ g) := by
  simpa [expectFin, Function.comp] using Cslib.Probability.PMF.sum_map_mul μ g f

private theorem expectFin_bind {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (k : α → PMF β) (f : β → ℝ) :
    expectFin (μ.bind k) f = expectFin μ (fun a ↦ expectFin (k a) f) := by
  simpa [expectFin] using Cslib.Probability.PMF.sum_bind_mul μ k f

private theorem expectFin_uniform {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    expectFin (Cslib.Probability.PMF.uniformOfFintype α) f =
      (∑ a : α, f a) / (Fintype.card α : ℝ) := by
  unfold expectFin
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, inv_mul_eq_div, ← Finset.sum_div]

private theorem probFin_eq_expectFin_indicator {α : Type*} [Fintype α] (μ : PMF α)
    (P : α → Prop) [DecidablePred P] :
    probFin μ P = expectFin μ (fun a ↦ if P a then 1 else 0) := by
  unfold probFin expectFin
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : P a <;> simp [ha]

private theorem probFin_compl {α : Type*} [Fintype α] (μ : PMF α)
    (P : α → Prop) [DecidablePred P] :
    probFin μ (fun a ↦ ¬ P a) = 1 - probFin μ P := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ P (fun a ↦ (μ a).toReal)
  rw [Cslib.Probability.PMF.sum_toReal] at h
  unfold probFin
  linarith

private theorem probFin_mono {α : Type*} [Fintype α] (μ : PMF α)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a → Q a) :
    probFin μ P ≤ probFin μ Q := by
  unfold probFin
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_) fun _ _ _ ↦ ENNReal.toReal_nonneg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact h a ha

private theorem probFin_markov_lt {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) {t : ℝ} (ht : 0 < t) :
    probFin μ (fun a ↦ t < f a) ≤ expectFin μ f / t := by
  refine (probFin_mono μ (fun _ h ↦ le_of_lt h)).trans ?_
  rw [le_div_iff₀ ht, probFin_eq_expectFin_indicator, mul_comm, ← expectFin_mul_const]
  exact expectFin_mono μ fun a ↦ by
    split_ifs with h
    · linarith
    · simp [hf a]

/-- **Direct-product sampling concentration:** for any finite nonempty type `D`, any bounded
score function `S : (Fin K → D) → [0, 1]`, and any `δ, ε > 0` satisfying `1 / (δ * ε²) ≤ K`,
a uniformly random anchor `x ~ D` satisfies
`|E_{y' ~ directProductSampler K x}[S y'] - E_{y ~ D^K}[S y]| ≤ ε` with probability at least
`1 - δ`. -/
theorem directProductSampler_concentrates {D : Type*} [Fintype D] [Nonempty D]
    {K : ℕ} [NeZero K] (S : (Fin K → D) → ℝ)
    (hS : ∀ y, S y ∈ Set.Icc (0 : ℝ) 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hK : 1 / (δ * ε ^ 2) ≤ (K : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.uniformOfFintype D).toOuterMeasure
      {x | |∑ y, ((directProductSampler K x) y).toReal * S y -
        ∑ y, ((Cslib.Probability.PMF.uniformOfFintype (Fin K → D)) y).toReal * S y| ≤ ε}).toReal :=
by
  classical
  let μD := Cslib.Probability.PMF.uniformOfFintype D
  let μDK := Cslib.Probability.PMF.uniformOfFintype (Fin K → D)
  let μ : ℝ := expectFin μDK S
  let S₀ : (Fin K → D) → ℝ := fun y ↦ S y - μ
  let h : Fin K → D → ℝ := fun k x ↦ expectFin μDK fun y ↦ S₀ (Function.update y k x)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hμ_bounds : μ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨expectFin_nonneg μDK fun y ↦ (hS y).1, ?_⟩
    calc μ = expectFin μDK S := rfl
      _ ≤ expectFin μDK (fun _ ↦ 1) := expectFin_mono μDK fun y ↦ (hS y).2
      _ = 1 := expectFin_const μDK 1
  have hS₀_sq_le1 : ∀ y, (S₀ y) ^ 2 ≤ 1 := fun y ↦ by
    have h1 : |S₀ y| ≤ 1 := abs_le.mpr ⟨by linarith [(hS y).1, hμ_bounds.2],
      by linarith [(hS y).2, hμ_bounds.1]⟩
    nlinarith only [sq_abs (S₀ y), h1, abs_nonneg (S₀ y)]
  have hS₀_mean : expectFin μDK S₀ = 0 := by
    have he : expectFin μDK S₀ = expectFin μDK (fun y ↦ S y + (-μ)) := rfl
    rw [he, expectFin_add, expectFin_const]
    linarith
  have hh_diff : ∀ x, expectFin (directProductSampler K x) S - μ =
      (∑ k : Fin K, h k x) / (K : ℝ) := by
    intro x
    have hg : expectFin (directProductSampler K x) S - μ =
        expectFin (directProductSampler K x) S₀ := by
      have he : expectFin (directProductSampler K x) S₀ =
          expectFin (directProductSampler K x) (fun y ↦ S y + (-μ)) := rfl
      rw [he, expectFin_add, expectFin_const]
      ring
    rw [hg]
    simp only [directProductSampler, expectFin_bind, expectFin_map, expectFin_uniform,
      Fintype.card_fin, Function.comp_def, μDK, h]
  have hh_zero_mean : ∀ k : Fin K, expectFin μD (fun x ↦ h k x) = 0 := by
    intro k
    have hupd := Cslib.Probability.PMF.uniformOfFintype_update (ι := Fin K) (γ := D) k
    have hexp := congrArg (fun q ↦ expectFin q S₀) hupd
    simpa only [expectFin_bind, expectFin_map, Function.comp_def, μDK, μD, h] using
      hexp.trans hS₀_mean
  have hh_proj : ∀ k x,
      expectFin μDK (fun y ↦ if y k = x then S₀ y else 0) = h k x / (Fintype.card D : ℝ) := by
    intro k x
    have hupd := Cslib.Probability.PMF.uniformOfFintype_update (ι := Fin K) (γ := D) k
    have hexp := congrArg (fun q ↦ expectFin q (fun y ↦ if y k = x then S₀ y else 0)) hupd
    rw [expectFin_bind, expectFin_uniform] at hexp
    change (∑ v : D, expectFin (μDK.map fun y ↦ Function.update y k v)
      (fun y ↦ if y k = x then S₀ y else 0)) / (Fintype.card D : ℝ) = _ at hexp
    have hterm : ∀ v : D,
        expectFin (μDK.map fun y ↦ Function.update y k v)
          (fun y ↦ if y k = x then S₀ y else 0) = if v = x then h k x else 0 := by
      intro v
      rw [expectFin_map]
      simp only [Function.comp_def, Function.update_self]
      by_cases hv : v = x
      · subst hv
        simp only [↓reduceIte, h]
      · simp only [hv, ↓reduceIte]
        exact expectFin_const _ 0
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v] at hexp
    rw [Finset.sum_eq_single x] at hexp
    · simp only [↓reduceIte] at hexp
      exact hexp.symm
    · intro v _ hv
      simp [hv]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have hh_orth : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ →
      expectFin μDK (fun y ↦ h k₁ (y k₁) * h k₂ (y k₂)) = 0 := by
    intro k₁ k₂ hne
    have hupd := Cslib.Probability.PMF.uniformOfFintype_update (ι := Fin K) (γ := D) k₁
    have hexp := congrArg (fun q ↦ expectFin q (fun y ↦ h k₁ (y k₁) * h k₂ (y k₂))) hupd
    rw [expectFin_bind] at hexp
    change expectFin μD (fun v ↦ expectFin (μDK.map fun y ↦ Function.update y k₁ v)
      (fun y ↦ h k₁ (y k₁) * h k₂ (y k₂))) = _ at hexp
    have hinner : ∀ v : D,
        expectFin (μDK.map fun y ↦ Function.update y k₁ v)
          (fun y ↦ h k₁ (y k₁) * h k₂ (y k₂)) =
        h k₁ v * expectFin μDK (fun y ↦ h k₂ (y k₂)) := by
      intro v
      rw [expectFin_map]
      simp only [Function.comp_def, Function.update_self, Function.update_of_ne hne.symm]
      unfold expectFin
      rw [Finset.sum_congr rfl fun y _ ↦ mul_left_comm _ _ _]
      exact (Finset.mul_sum Finset.univ (fun y ↦ (μDK y).toReal * h k₂ (y k₂)) (h k₁ v)).symm
    change expectFin μD _ = _ at hexp
    rw [show (expectFin μD fun v ↦ expectFin (μDK.map fun y ↦ Function.update y k₁ v)
        (fun y ↦ h k₁ (y k₁) * h k₂ (y k₂))) =
      expectFin μD (fun v ↦ h k₁ v * expectFin μDK (fun y ↦ h k₂ (y k₂))) from by
        congr 1; ext v; exact hinner v] at hexp
    have hpull : expectFin μD (fun v ↦ h k₁ v * expectFin μDK fun y ↦ h k₂ (y k₂)) =
        expectFin μD (fun v ↦ h k₁ v) * expectFin μDK (fun y ↦ h k₂ (y k₂)) := by
      unfold expectFin
      simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [hpull, hh_zero_mean k₁, zero_mul] at hexp
    exact hexp.symm
  have hh_diag : ∀ k : Fin K,
      expectFin μDK (fun y ↦ h k (y k) * S₀ y) =
        expectFin μDK (fun y ↦ (h k (y k)) ^ 2) := by
    intro k
    have hupd := Cslib.Probability.PMF.uniformOfFintype_update (ι := Fin K) (γ := D) k
    have hsq_eq : expectFin μDK (fun y ↦ (h k (y k)) ^ 2) =
        expectFin μD (fun x ↦ (h k x) ^ 2) := by
      have hexp := congrArg (fun q ↦ expectFin q (fun y ↦ (h k (y k)) ^ 2)) hupd
      rw [expectFin_bind] at hexp
      change expectFin μD (fun v ↦ expectFin (μDK.map fun y ↦ Function.update y k v)
        (fun y ↦ (h k (y k)) ^ 2)) = _ at hexp
      have hi : ∀ v : D,
          expectFin (μDK.map fun y ↦ Function.update y k v) (fun y ↦ (h k (y k)) ^ 2) =
            (h k v) ^ 2 := fun v ↦ by
        rw [expectFin_map]
        simp only [Function.comp_def, Function.update_self, expectFin_const]
      rw [show (expectFin μD fun v ↦ expectFin (μDK.map fun y ↦ Function.update y k v)
          (fun y ↦ (h k (y k)) ^ 2)) = expectFin μD (fun v ↦ (h k v) ^ 2) from by
            congr 1; ext v; exact hi v] at hexp
      exact hexp.symm
    rw [hsq_eq]
    have hsplit : ∀ y : Fin K → D, h k (y k) * S₀ y =
        ∑ x : D, h k x * (if y k = x then S₀ y else 0) := fun y ↦ by
      rw [Finset.sum_eq_single (y k)]
      · simp
      · intro x _ hx
        simp [Ne.symm hx]
      · intro hmem
        exact absurd (Finset.mem_univ (y k)) hmem
    simp_rw [hsplit]
    have hswap : expectFin μDK (fun y ↦ ∑ x : D, h k x * (if y k = x then S₀ y else 0)) =
        ∑ x : D, h k x * expectFin μDK (fun y ↦ if y k = x then S₀ y else 0) := by
      unfold expectFin
      conv_lhs =>
        arg 2; ext y
        rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hswap]
    have hswap2 : (∑ x : D, h k x * expectFin μDK (fun y ↦ if y k = x then S₀ y else 0)) =
        ∑ x : D, h k x * (h k x / (Fintype.card D : ℝ)) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hh_proj k x]
    rw [hswap2, expectFin_uniform, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hbessel : ∑ k : Fin K, expectFin μD (fun x ↦ (h k x) ^ 2) ≤ 1 := by
    have hnonneg : 0 ≤ expectFin μDK (fun y ↦ (S₀ y - ∑ k : Fin K, h k (y k)) ^ 2) :=
      expectFin_nonneg μDK fun _ ↦ sq_nonneg _
    have hexpand :
        expectFin μDK (fun y ↦ (S₀ y - ∑ k : Fin K, h k (y k)) ^ 2) =
        expectFin μDK (fun y ↦ (S₀ y) ^ 2) -
          2 * ∑ k : Fin K, expectFin μDK (fun y ↦ h k (y k) * S₀ y) +
          ∑ k₁ : Fin K, ∑ k₂ : Fin K, expectFin μDK (fun y ↦ h k₁ (y k₁) * h k₂ (y k₂)) := by
      have hp : ∀ y, (S₀ y - ∑ k : Fin K, h k (y k)) ^ 2 =
          (S₀ y) ^ 2 + ((-2) * ∑ k : Fin K, h k (y k) * S₀ y +
            ∑ k₁ : Fin K, ∑ k₂ : Fin K, h k₁ (y k₁) * h k₂ (y k₂)) := fun y ↦ by
        have hsq : (∑ k : Fin K, h k (y k)) ^ 2 =
            ∑ k₁ : Fin K, ∑ k₂ : Fin K, h k₁ (y k₁) * h k₂ (y k₂) := by
          rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        have hcross : 2 * S₀ y * ∑ k : Fin K, h k (y k) =
            2 * ∑ k : Fin K, h k (y k) * S₀ y := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [sub_sq, hsq]
        linarith
      have hpull : ∀ {ι : Type} [Fintype ι] (F : ι → (Fin K → D) → ℝ),
          expectFin μDK (fun y ↦ ∑ i : ι, F i y) = ∑ i : ι, expectFin μDK (F i) := by
        intro ι _ F
        unfold expectFin
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      simp_rw [hp, expectFin_add, expectFin_mul_const, hpull]
      ring
    have hdiag_sum :
        ∑ k₁ : Fin K, ∑ k₂ : Fin K, expectFin μDK (fun y ↦ h k₁ (y k₁) * h k₂ (y k₂)) =
        ∑ k : Fin K, expectFin μDK (fun y ↦ (h k (y k)) ^ 2) := by
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_eq_single k₁]
      · simp_rw [sq]
      · intro k₂ _ hne
        exact hh_orth k₁ k₂ hne.symm
      · intro hm
        exact absurd (Finset.mem_univ k₁) hm
    have hsq_eq_D : ∀ k : Fin K,
        expectFin μDK (fun y ↦ (h k (y k)) ^ 2) = expectFin μD (fun x ↦ (h k x) ^ 2) := by
      intro k
      have hupd := Cslib.Probability.PMF.uniformOfFintype_update (ι := Fin K) (γ := D) k
      have hexp := congrArg (fun q ↦ expectFin q (fun y ↦ (h k (y k)) ^ 2)) hupd
      rw [expectFin_bind] at hexp
      change expectFin μD (fun v ↦ expectFin (μDK.map fun y ↦ Function.update y k v)
        (fun y ↦ (h k (y k)) ^ 2)) = _ at hexp
      have hi : ∀ v : D,
          expectFin (μDK.map fun y ↦ Function.update y k v) (fun y ↦ (h k (y k)) ^ 2) =
            (h k v) ^ 2 := fun v ↦ by
        rw [expectFin_map]
        simp only [Function.comp_def, Function.update_self, expectFin_const]
      rw [show (expectFin μD fun v ↦ expectFin (μDK.map fun y ↦ Function.update y k v)
          (fun y ↦ (h k (y k)) ^ 2)) = expectFin μD (fun v ↦ (h k v) ^ 2) from by
            congr 1; ext v; exact hi v] at hexp
      exact hexp.symm
    have hS₀_exp_le1 : expectFin μDK (fun y ↦ (S₀ y) ^ 2) ≤ 1 := by
      calc expectFin μDK (fun y ↦ (S₀ y) ^ 2)
          ≤ expectFin μDK (fun _ ↦ 1) := expectFin_mono μDK hS₀_sq_le1
        _ = 1 := expectFin_const μDK 1
    simp_rw [hh_diag, hdiag_sum, hsq_eq_D] at hexpand
    linarith
  have hvar_le :
      expectFin μD (fun x ↦ (expectFin (directProductSampler K x) S - μ) ^ 2) ≤ 1 / (K : ℝ) := by
    have hpoint : ∀ x : D,
        (expectFin (directProductSampler K x) S - μ) ^ 2 ≤
          (∑ k : Fin K, (h k x) ^ 2) / (K : ℝ) := fun x ↦ by
      rw [hh_diff x, div_pow]
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K)))
        (f := fun k ↦ h k x)
      rw [Finset.card_univ, Fintype.card_fin] at hcs
      rw [div_le_div_iff₀ (sq_pos_of_pos hK_pos) hK_pos]
      nlinarith
    have hpull_div :
        expectFin μD (fun x ↦ (∑ k : Fin K, (h k x) ^ 2) / (K : ℝ)) =
          (∑ k : Fin K, expectFin μD (fun x ↦ (h k x) ^ 2)) / (K : ℝ) := by
      unfold expectFin
      simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
    calc expectFin μD (fun x ↦ (expectFin (directProductSampler K x) S - μ) ^ 2)
        ≤ expectFin μD (fun x ↦ (∑ k : Fin K, (h k x) ^ 2) / (K : ℝ)) :=
          expectFin_mono μD hpoint
      _ = (∑ k : Fin K, expectFin μD (fun x ↦ (h k x) ^ 2)) / (K : ℝ) := hpull_div
      _ ≤ 1 / (K : ℝ) := div_le_div_of_nonneg_right hbessel hK_pos.le
  have hbad_le : probFin μD
      (fun x ↦ ε < |expectFin (directProductSampler K x) S - μ|) ≤ δ := by
    have hsub : probFin μD (fun x ↦ ε < |expectFin (directProductSampler K x) S - μ|) ≤
        probFin μD (fun x ↦ ε ^ 2 < (expectFin (directProductSampler K x) S - μ) ^ 2) := by
      refine probFin_mono μD fun x hx ↦ ?_
      rw [← sq_abs (expectFin (directProductSampler K x) S - μ)]
      exact sq_lt_sq' (by linarith [abs_nonneg (expectFin (directProductSampler K x) S - μ)]) hx
    have hmk := probFin_markov_lt μD
      (fun x ↦ sq_nonneg (expectFin (directProductSampler K x) S - μ)) (sq_pos_of_pos hε)
    have hbound : (1 / (K : ℝ)) / ε ^ 2 ≤ δ := by
      have hK_mul : 1 ≤ (K : ℝ) * (δ * ε ^ 2) :=
        (div_le_iff₀ (mul_pos hδ (sq_pos_of_pos hε))).mp hK
      rw [div_le_iff₀ (sq_pos_of_pos hε), div_le_iff₀ hK_pos]
      nlinarith
    exact (hsub.trans hmk).trans
      ((div_le_div_of_nonneg_right hvar_le (sq_pos_of_pos hε).le).trans hbound)
  have hcompl := probFin_compl μD (fun x ↦ ε < |expectFin (directProductSampler K x) S - μ|)
  have heq_not : probFin μD (fun x ↦ |expectFin (directProductSampler K x) S - μ| ≤ ε) =
      probFin μD (fun x ↦ ¬ (ε < |expectFin (directProductSampler K x) S - μ|)) := by
    unfold probFin
    congr 1
    ext x
    simp [not_lt]
  have hprob_outer :
      (μD.toOuterMeasure
        {x | |∑ y, ((directProductSampler K x) y).toReal * S y -
          ∑ y, (μDK y).toReal * S y| ≤ ε}).toReal =
      probFin μD (fun x ↦ |expectFin (directProductSampler K x) S - μ| ≤ ε) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    unfold probFin
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (μD x).toReal * (if |expectFin (directProductSampler K x) S - μ| ≤ ε then 1 else 0) =
      if |expectFin (directProductSampler K x) S - μ| ≤ ε then (μD x).toReal else 0
    split_ifs <;> ring
  rw [hprob_outer, heq_not, hcompl]
  linarith

end CslibFrontier.Probability
