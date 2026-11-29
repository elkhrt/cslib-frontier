/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify


/-!
# Klivans–Spielman Isolation Lemma and Monomial Isolation

This module formalizes the counting and probabilistic Klivans–Spielman isolation lemma for finite
collections of linear forms with bounded nonnegative integer coefficients, together with its
monomial-isolation corollary for multivariate polynomials under random monomial substitutions
`y_i ↦ w^{z_i}`.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.card_minLinearForms_ne_one_mul_le`: counting
  bound on non-isolating weight vectors.
* `CslibFrontier.Computability.Circuit.Arithmetic.isolation_lemma_linear_forms`: probabilistic
  isolation lower bound `1 - ε` when `M ≥ K * ℓ / ε`.
* `CslibFrontier.Computability.Circuit.Arithmetic.exists_unique_min_linearForm`: deterministic
  existence of an isolating weight vector when `K * ℓ ≤ M`.
* `CslibFrontier.Computability.Circuit.Arithmetic.monomial_isolation`: probabilistic isolation
  of a unique minimum-degree monomial under `y_i ↦ w^{z_i}`.
* `CslibFrontier.Computability.Circuit.Arithmetic.exists_monomialSubst_unique_min`: deterministic
  monomial isolation preserving the leading-minimum coefficient.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Finset

/-! ### Linear forms and minimum-value isolation -/

/-- Evaluation of the linear form with coefficient vector `v : Fin ℓ → ℕ` at weights
`z : Fin ℓ → ℕ`. -/
@[expose] def linearFormVal {ℓ : ℕ} (z v : Fin ℓ → ℕ) : ℕ :=
  ∑ i : Fin ℓ, v i * z i

/-- The subcollection of linear forms in `C` attaining the minimum value at `z`. -/
noncomputable def minLinearForms {ℓ : ℕ} (C : Finset (Fin ℓ → ℕ)) (z : Fin ℓ → ℕ) :
    Finset (Fin ℓ → ℕ) := by
  classical
  exact C.filter fun v ↦ ∀ u ∈ C, linearFormVal z v ≤ linearFormVal z u

theorem mem_minLinearForms {ℓ : ℕ} {C : Finset (Fin ℓ → ℕ)} {z v : Fin ℓ → ℕ} :
    v ∈ minLinearForms C z ↔ v ∈ C ∧ ∀ u ∈ C, linearFormVal z v ≤ linearFormVal z u := by
  classical
  simp [minLinearForms]

theorem minLinearForms_nonempty {ℓ : ℕ} {C : Finset (Fin ℓ → ℕ)} (hC : C.Nonempty)
    (z : Fin ℓ → ℕ) : (minLinearForms C z).Nonempty := by
  obtain ⟨v, hv, hmin⟩ := C.exists_min_image (linearFormVal z) hC
  exact ⟨v, mem_minLinearForms.2 ⟨hv, hmin⟩⟩

/-- Coordinate `i` is ambiguous at weight vector `z` for `C` when two minimum-value linear forms in
`C` differ at coordinate `i`. -/
def AmbiguousCoord {ℓ : ℕ} (C : Finset (Fin ℓ → ℕ)) (z : Fin ℓ → ℕ) (i : Fin ℓ) : Prop :=
  ∃ u ∈ minLinearForms C z, ∃ v ∈ minLinearForms C z, u i < v i

private theorem exists_ambiguousCoord_of_card_ne_one {ℓ : ℕ} {C : Finset (Fin ℓ → ℕ)}
    (hC : C.Nonempty) {z : Fin ℓ → ℕ} (hcard : (minLinearForms C z).card ≠ 1) :
    ∃ i : Fin ℓ, AmbiguousCoord C z i := by
  have hgt : 1 < (minLinearForms C z).card :=
    lt_of_le_of_ne (card_pos.2 (minLinearForms_nonempty hC z)) (Ne.symm hcard)
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 hgt
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
    by_contra! h
    exact huv (funext h)
  rcases lt_or_gt_of_ne hi with hlt | hgt'
  · exact ⟨i, u, hu, v, hv, hlt⟩
  · exact ⟨i, v, hv, u, hu, hgt'⟩

private theorem linearFormVal_update {ℓ : ℕ} (z v : Fin ℓ → ℕ) (i : Fin ℓ) (x : ℕ) :
    linearFormVal (Function.update z i x) v =
      v i * x + ∑ j ∈ univ.erase i, v j * z j := by
  rw [linearFormVal, ← add_sum_erase univ _ (mem_univ i)]
  congr 1
  · simp
  · refine sum_congr rfl fun j hj ↦ ?_
    simp [ne_of_mem_erase hj]

/-- If `x₁ < x₂` and `u₁` minimizes at `update z i x₁` while `v₂` minimizes at `update z i x₂`,
then `v₂ i ≤ u₁ i`. -/
private theorem coeff_le_of_lt_update {ℓ : ℕ} {C : Finset (Fin ℓ → ℕ)} (z : Fin ℓ → ℕ)
    (i : Fin ℓ) {x₁ x₂ : ℕ} (hx : x₁ < x₂) {u₁ v₂ : Fin ℓ → ℕ}
    (hu₁ : u₁ ∈ minLinearForms C (Function.update z i x₁))
    (hv₂ : v₂ ∈ minLinearForms C (Function.update z i x₂)) :
    v₂ i ≤ u₁ i := by
  rw [mem_minLinearForms] at hu₁ hv₂
  have h1 := hu₁.2 v₂ hv₂.1
  have h2 := hv₂.2 u₁ hu₁.1
  rw [linearFormVal_update, linearFormVal_update] at h1 h2
  have hsum : u₁ i * x₁ + v₂ i * x₂ ≤ v₂ i * x₁ + u₁ i * x₂ := by linarith
  by_contra hlt
  push Not at hlt
  have hpos : 0 < (v₂ i - u₁ i) * (x₂ - x₁) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hlt) (Nat.sub_pos_of_lt hx)
  have hmul : v₂ i * x₁ + u₁ i * x₂ + (v₂ i - u₁ i) * (x₂ - x₁) = u₁ i * x₁ + v₂ i * x₂ := by
    zify [hlt.le, hx.le]
    ring
  omega

/-- Fixing all coordinates other than `i`, at most `K` choices of `x ∈ {0, ..., M}` make coordinate
`i` ambiguous. -/
private theorem card_ambiguousCoord_slice_le {ℓ K M : ℕ} {C : Finset (Fin ℓ → ℕ)}
    (hK : ∀ v ∈ C, ∀ j, v j ≤ K) (z : Fin ℓ → ℕ) (i : Fin ℓ) :
    (@Finset.filter (Fin (M + 1))
      (fun x : Fin (M + 1) ↦ AmbiguousCoord C (Function.update z i x.val) i)
      (Classical.decPred _) univ).card ≤ K := by
  classical
  set S := @Finset.filter (Fin (M + 1))
    (fun x : Fin (M + 1) ↦ AmbiguousCoord C (Function.update z i x.val) i)
    (Classical.decPred _) univ
  have hS_ex : ∀ x ∈ S,
      ∃ v ∈ minLinearForms C (Function.update z i x.val),
        (∃ u ∈ minLinearForms C (Function.update z i x.val), u i < v i) ∧
        ∀ w ∈ minLinearForms C (Function.update z i x.val), w i ≤ v i := by
    intro x hx
    have hamb : AmbiguousCoord C (Function.update z i x.val) i := (mem_filter.1 hx).2
    obtain ⟨u, hu, v₀, hv₀, huv₀⟩ := hamb
    have hne : (minLinearForms C (Function.update z i x.val)).Nonempty := ⟨u, hu⟩
    obtain ⟨v, hv, hvmax⟩ := (minLinearForms C (Function.update z i x.val)).exists_max_image
      (fun w ↦ w i) hne
    exact ⟨v, hv, ⟨u, hu, lt_of_lt_of_le huv₀ (hvmax v₀ hv₀)⟩, hvmax⟩
  let f : Fin (M + 1) → ℕ := fun x ↦
    if hx : x ∈ S then (hS_ex x hx).choose i else 0
  have hmaps : Set.MapsTo f (S : Set (Fin (M + 1))) (Icc 1 K : Set ℕ) := by
    intro x hx
    rw [mem_coe] at hx
    simp only [mem_coe, mem_Icc, f, hx, ↓reduceDIte]
    have hspec := (hS_ex x hx).choose_spec
    obtain ⟨u, _, huv⟩ := hspec.2.1
    exact ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) huv),
      hK _ (mem_minLinearForms.1 hspec.1).1 i⟩
  have hinj : Set.InjOn f (S : Set (Fin (M + 1))) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hlt_imp : ∀ a ∈ S, ∀ b ∈ S, a < b → f b < f a := by
      intro a ha b hb hab
      simp only [f, ha, hb, ↓reduceDIte]
      have ha_spec := (hS_ex a ha).choose_spec
      have hb_spec := (hS_ex b hb).choose_spec
      obtain ⟨u, hu, hu_lt⟩ := ha_spec.2.1
      have hle := coeff_le_of_lt_update z i hab hu hb_spec.1
      exact lt_of_le_of_lt hle hu_lt
    rcases lt_trichotomy x₁ x₂ with h | rfl | h
    · exact absurd heq.symm (ne_of_lt (hlt_imp x₁ hx₁ x₂ hx₂ h))
    · rfl
    · exact absurd heq (ne_of_lt (hlt_imp x₂ hx₂ x₁ hx₁ h))
  calc S.card ≤ (Icc 1 K).card := card_le_card_of_injOn f hmaps hinj
    _ = K := by simp

private theorem card_ambiguousCoord_mul_le {ℓ K M : ℕ} {C : Finset (Fin ℓ → ℕ)}
    (hK : ∀ v ∈ C, ∀ j, v j ≤ K) (i : Fin ℓ) :
    (@Finset.filter (Fin ℓ → Fin (M + 1))
      (fun z : Fin ℓ → Fin (M + 1) ↦ AmbiguousCoord C (fun j ↦ (z j).val) i)
      (Classical.decPred _) univ).card * (M + 1) ≤
      K * Fintype.card (Fin ℓ → Fin (M + 1)) := by
  classical
  set A := @Finset.filter (Fin ℓ → Fin (M + 1))
    (fun z : Fin ℓ → Fin (M + 1) ↦ AmbiguousCoord C (fun j ↦ (z j).val) i)
    (Classical.decPred _) univ
  have hfiber : ∀ z : Fin ℓ → Fin (M + 1),
      (univ.filter fun x : Fin (M + 1) ↦ Function.update z i x ∈ A).card ≤ K := by
    intro z
    have heq : (univ.filter fun x : Fin (M + 1) ↦ Function.update z i x ∈ A) =
        @Finset.filter (Fin (M + 1))
          (fun x : Fin (M + 1) ↦
            AmbiguousCoord C (Function.update (fun j ↦ (z j).val) i x.val) i)
          (Classical.decPred _) univ := by
      ext x
      simp only [A, mem_filter, mem_univ, true_and]
      have hfun : (fun j ↦ (Function.update z i x j).val) =
          Function.update (fun j ↦ (z j).val) i x.val := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      rw [hfun]
    rw [heq]
    exact card_ambiguousCoord_slice_le hK (fun j ↦ (z j).val) i
  let swap : (Fin ℓ → Fin (M + 1)) × Fin (M + 1) ≃ (Fin ℓ → Fin (M + 1)) × Fin (M + 1) :=
    { toFun := fun p ↦ (Function.update p.1 i p.2, p.1 i)
      invFun := fun p ↦ (Function.update p.1 i p.2, p.1 i)
      left_inv := fun ⟨z, y⟩ ↦ by simp [Function.update_idem, Function.update_eq_self]
      right_inv := fun ⟨z, y⟩ ↦ by simp [Function.update_idem, Function.update_eq_self] }
  have hdouble : A.card * (M + 1) =
      ∑ z : Fin ℓ → Fin (M + 1),
        (univ.filter fun x : Fin (M + 1) ↦ Function.update z i x ∈ A).card := by
    calc A.card * (M + 1)
        = (A ×ˢ (univ : Finset (Fin (M + 1)))).card := by simp
      _ = (univ.filter fun p : (Fin ℓ → Fin (M + 1)) × Fin (M + 1) ↦ p.1 ∈ A).card := by
          congr 1; ext ⟨z, y⟩; simp
      _ = (univ.filter fun p : (Fin ℓ → Fin (M + 1)) × Fin (M + 1) ↦ (swap p).1 ∈ A).card := by
          refine card_bij (fun p _ ↦ swap p) ?_ ?_ ?_
          · intro p hp
            simp only [mem_filter, mem_univ, true_and] at hp ⊢
            simpa [swap] using hp
          · intro p₁ _ p₂ _ h
            exact swap.injective h
          · intro q hq
            refine ⟨swap q, ?_, swap.right_inv q⟩
            simp only [mem_filter, mem_univ, true_and] at hq ⊢
            exact hq
      _ = ∑ z : Fin ℓ → Fin (M + 1),
            (univ.filter fun x : Fin (M + 1) ↦ Function.update z i x ∈ A).card := by
          simp_rw [card_filter]
          rw [← Finset.sum_product']
          rfl
  rw [hdouble]
  calc ∑ z : Fin ℓ → Fin (M + 1),
          (univ.filter fun x : Fin (M + 1) ↦ Function.update z i x ∈ A).card
      ≤ ∑ _z : Fin ℓ → Fin (M + 1), K := sum_le_sum fun z _ ↦ hfiber z
    _ = Fintype.card (Fin ℓ → Fin (M + 1)) * K := by simp
    _ = K * Fintype.card (Fin ℓ → Fin (M + 1)) := Nat.mul_comm _ _

/-- **Counting form of the Klivans–Spielman isolation lemma**: for a nonempty finite
collection `C` of linear forms with coefficients in `{0, ..., K}`, at most a `K * ℓ / (M + 1)`
fraction of weight vectors `z ∈ {0, ..., M}^ℓ` fail to isolate a unique minimum-value form. -/
theorem card_minLinearForms_ne_one_mul_le {ℓ K M : ℕ} {C : Finset (Fin ℓ → ℕ)} (hC : C.Nonempty)
    (hK : ∀ v ∈ C, ∀ j, v j ≤ K) :
    (univ.filter fun z : Fin ℓ → Fin (M + 1) ↦
      (minLinearForms C (fun j ↦ (z j).val)).card ≠ 1).card * (M + 1) ≤
      K * ℓ * Fintype.card (Fin ℓ → Fin (M + 1)) := by
  classical
  have hsub : (univ.filter fun z : Fin ℓ → Fin (M + 1) ↦
      (minLinearForms C (fun j ↦ (z j).val)).card ≠ 1) ⊆
      univ.biUnion fun i : Fin ℓ ↦
        univ.filter fun z : Fin ℓ → Fin (M + 1) ↦ AmbiguousCoord C (fun j ↦ (z j).val) i := by
    intro z hz
    obtain ⟨i, hi⟩ := exists_ambiguousCoord_of_card_ne_one hC (mem_filter.1 hz).2
    exact mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨mem_univ z, hi⟩⟩
  calc _ ≤ (∑ i : Fin ℓ, (univ.filter fun z : Fin ℓ → Fin (M + 1) ↦
              AmbiguousCoord C (fun j ↦ (z j).val) i).card) * (M + 1) :=
            Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ i : Fin ℓ, (univ.filter fun z : Fin ℓ → Fin (M + 1) ↦
          AmbiguousCoord C (fun j ↦ (z j).val) i).card * (M + 1) :=
          Finset.sum_mul _ _ _
    _ ≤ ∑ _i : Fin ℓ, K * Fintype.card (Fin ℓ → Fin (M + 1)) :=
          sum_le_sum fun i _ ↦ card_ambiguousCoord_mul_le hK i
    _ = ℓ * (K * Fintype.card (Fin ℓ → Fin (M + 1))) := by simp
    _ = K * ℓ * Fintype.card (Fin ℓ → Fin (M + 1)) := by ring

/-- **Klivans–Spielman isolation lemma**: for a nonempty finite collection `C` of linear
forms in `ℓ` variables with coefficients in `{0, ..., K}` and `ε > 0`, if `M ≥ K * ℓ / ε`, then
choosing `z₁, ..., z_ℓ` independently and uniformly from `{0, ..., M}` yields a unique minimum-value
form in `C` with probability at least `1 - ε`. -/
theorem isolation_lemma_linear_forms {ℓ K M : ℕ} {C : Finset (Fin ℓ → ℕ)} (hC : C.Nonempty)
    (hK : ∀ v ∈ C, ∀ j, v j ≤ K) {ε : ℝ} (hε : 0 < ε) (hM : (K * ℓ : ℝ) / ε ≤ M) :
    1 - ε ≤ ((univ.filter fun z : Fin ℓ → Fin (M + 1) ↦
        (minLinearForms C (fun j ↦ (z j).val)).card = 1).card : ℝ) /
      (Fintype.card (Fin ℓ → Fin (M + 1)) : ℝ) := by
  classical
  set good := univ.filter fun z : Fin ℓ → Fin (M + 1) ↦
    (minLinearForms C (fun j ↦ (z j).val)).card = 1
  set bad := univ.filter fun z : Fin ℓ → Fin (M + 1) ↦
    (minLinearForms C (fun j ↦ (z j).val)).card ≠ 1
  have htot : good.card + bad.card = Fintype.card (Fin ℓ → Fin (M + 1)) := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin ℓ → Fin (M + 1))))
      (p := fun z ↦ (minLinearForms C (fun j ↦ (z j).val)).card = 1)
    simpa [good, bad] using this
  have hposN : (0 : ℝ) < Fintype.card (Fin ℓ → Fin (M + 1)) := by
    exact_mod_cast Fintype.card_pos (α := Fin ℓ → Fin (M + 1))
  have hbad : (bad.card : ℝ) / (Fintype.card (Fin ℓ → Fin (M + 1)) : ℝ) ≤ ε := by
    have hcount : (bad.card : ℝ) * ((M + 1 : ℕ) : ℝ) ≤
        (K * ℓ : ℝ) * (Fintype.card (Fin ℓ → Fin (M + 1)) : ℝ) := by
      exact_mod_cast card_minLinearForms_ne_one_mul_le (M := M) hC hK
    have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hKε : (K * ℓ : ℝ) ≤ ε * ((M + 1 : ℕ) : ℝ) := by
      have h1 : (K * ℓ : ℝ) ≤ M * ε := (div_le_iff₀ hε).1 hM
      have h2 : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
      nlinarith
    have h3 : (bad.card : ℝ) * ((M + 1 : ℕ) : ℝ) ≤
        ε * ((M + 1 : ℕ) : ℝ) * (Fintype.card (Fin ℓ → Fin (M + 1)) : ℝ) :=
      hcount.trans (mul_le_mul_of_nonneg_right hKε hposN.le)
    rw [div_le_iff₀ hposN]
    nlinarith
  have hgood_eq : (good.card : ℝ) / (Fintype.card (Fin ℓ → Fin (M + 1)) : ℝ) =
      1 - (bad.card : ℝ) / (Fintype.card (Fin ℓ → Fin (M + 1)) : ℝ) := by
    have htotR : (good.card : ℝ) + (bad.card : ℝ) = (Fintype.card (Fin ℓ → Fin (M + 1)) : ℝ) := by
      exact_mod_cast htot
    field_simp [hposN.ne']
    linarith
  linarith

/-- Deterministic existence corollary of the isolation lemma: whenever `K * ℓ ≤ M`, there exists a
weight vector `z : Fin ℓ → ℕ` with `∀ i, z i ≤ M` isolating a unique minimum-value linear form in
`C`. -/
theorem exists_unique_min_linearForm {ℓ K M : ℕ} {C : Finset (Fin ℓ → ℕ)} (hC : C.Nonempty)
    (hK : ∀ v ∈ C, ∀ j, v j ≤ K) (hM : K * ℓ ≤ M) :
    ∃ z : Fin ℓ → ℕ, (∀ i, z i ≤ M) ∧
      ∃ v₀ ∈ C, ∀ v ∈ C, v ≠ v₀ → linearFormVal z v₀ < linearFormVal z v := by
  classical
  have hcount := card_minLinearForms_ne_one_mul_le (M := M) hC hK
  have htot_pos : 0 < Fintype.card (Fin ℓ → Fin (M + 1)) := Fintype.card_pos
  have hbad_lt : (univ.filter fun z : Fin ℓ → Fin (M + 1) ↦
      (minLinearForms C (fun j ↦ (z j).val)).card ≠ 1).card <
      Fintype.card (Fin ℓ → Fin (M + 1)) := by
    have hstrict : K * ℓ * Fintype.card (Fin ℓ → Fin (M + 1)) <
        Fintype.card (Fin ℓ → Fin (M + 1)) * (M + 1) := by
      rw [Nat.mul_comm (Fintype.card _)]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hM) htot_pos
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hcount hstrict)
  have hgood_pos : 0 < (univ.filter fun z : Fin ℓ → Fin (M + 1) ↦
      (minLinearForms C (fun j ↦ (z j).val)).card = 1).card := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin ℓ → Fin (M + 1))))
      (p := fun z ↦ (minLinearForms C (fun j ↦ (z j).val)).card = 1)
    simp only [card_univ] at hsum
    simp only [ne_eq] at hbad_lt
    omega
  obtain ⟨z, hz⟩ := card_pos.1 hgood_pos
  have hcard1 : (minLinearForms C (fun j ↦ (z j).val)).card = 1 := (mem_filter.1 hz).2
  obtain ⟨v₀, hv₀_eq⟩ := card_eq_one.1 hcard1
  have hv₀_mem : v₀ ∈ minLinearForms C (fun j ↦ (z j).val) := by simp [hv₀_eq]
  refine ⟨fun j ↦ (z j).val, fun j ↦ Nat.lt_succ_iff.1 (z j).isLt,
    v₀, (mem_minLinearForms.1 hv₀_mem).1, fun v hv hne ↦ ?_⟩
  have hle := (mem_minLinearForms.1 hv₀_mem).2 v hv
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hv_mem : v ∈ minLinearForms C (fun j ↦ (z j).val) :=
    mem_minLinearForms.2 ⟨hv, fun u hu ↦ heq ▸ (mem_minLinearForms.1 hv₀_mem).2 u hu⟩
  rw [hv₀_eq, mem_singleton] at hv_mem
  exact hv_mem

/-! ### Monomial substitution isolation -/

/-- The ring homomorphism `φ : A[y₁, ..., y_ℓ] →+* A[w]` sending `y_i ↦ w^{z_i}`. -/
noncomputable def monomialSubst {A : Type*} [CommRing A] {ℓ : ℕ} (z : Fin ℓ → ℕ) :
    MvPolynomial (Fin ℓ) A →+* Polynomial A :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i ↦ Polynomial.X ^ z i)

@[simp] theorem monomialSubst_C {A : Type*} [CommRing A] {ℓ : ℕ} (z : Fin ℓ → ℕ) (a : A) :
    monomialSubst z (MvPolynomial.C a) = Polynomial.C a := by
  simp [monomialSubst]

@[simp] theorem monomialSubst_X {A : Type*} [CommRing A] {ℓ : ℕ} (z : Fin ℓ → ℕ) (i : Fin ℓ) :
    monomialSubst z (MvPolynomial.X i) = (Polynomial.X : Polynomial A) ^ z i := by
  simp [monomialSubst]

theorem monomialSubst_monomial {A : Type*} [CommRing A] {ℓ : ℕ} (z : Fin ℓ → ℕ)
    (e : Fin ℓ →₀ ℕ) (a : A) :
    monomialSubst z (MvPolynomial.monomial e a) =
      Polynomial.C a * Polynomial.X ^ (linearFormVal z fun i ↦ e i) := by
  rw [monomialSubst, MvPolynomial.eval₂Hom_monomial, linearFormVal]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ e.support) _ (fun _ _ ↦ by simp)]
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Nat.mul_comm _ _

theorem coeff_monomialSubst {A : Type*} [CommRing A] {ℓ : ℕ} (z : Fin ℓ → ℕ)
    (f : MvPolynomial (Fin ℓ) A) (d : ℕ) :
    (monomialSubst z f).coeff d =
      ∑ e ∈ f.support, if linearFormVal z (fun i ↦ e i) = d then f.coeff e else 0 := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  have hsum : (∑ e ∈ f.support,
      monomialSubst z (MvPolynomial.monomial e (f.coeff e))).coeff d =
      ∑ e ∈ f.support, (monomialSubst z (MvPolynomial.monomial e (f.coeff e))).coeff d := by
    simp
  rw [hsum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [monomialSubst_monomial, Polynomial.coeff_C_mul_X_pow]
  by_cases h : linearFormVal z (fun i ↦ e i) = d
  · simp [h]
  · simp [h, Ne.symm h]

/-- If `e₀ ∈ f.support` is the unique minimum-weight exponent of `f` under `z`, then the
coefficient of `w^{linearFormVal z e₀}` in `monomialSubst z f` equals `f.coeff e₀` (nonzero),
and all lower-degree coefficients vanish. -/
theorem coeff_monomialSubst_of_unique_min {A : Type*} [CommRing A] {ℓ : ℕ} {z : Fin ℓ → ℕ}
    {f : MvPolynomial (Fin ℓ) A} {e₀ : Fin ℓ →₀ ℕ} (he₀ : e₀ ∈ f.support)
    (hmin : ∀ e ∈ f.support, e ≠ e₀ →
      linearFormVal z (fun i ↦ e₀ i) < linearFormVal z (fun i ↦ e i)) :
    (monomialSubst z f).coeff (linearFormVal z (fun i ↦ e₀ i)) = f.coeff e₀ ∧
      ∀ d < linearFormVal z (fun i ↦ e₀ i), (monomialSubst z f).coeff d = 0 := by
  constructor
  · rw [coeff_monomialSubst, Finset.sum_eq_single e₀]
    · simp
    · intro e he hne
      have hlt := hmin e he hne
      simp [ne_of_gt hlt]
    · intro hnot
      exact absurd he₀ hnot
  · intro d hd
    rw [coeff_monomialSubst]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    by_cases hne : e = e₀
    · subst hne
      simp [ne_of_gt hd]
    · have hlt := hmin e he hne
      simp [ne_of_gt (lt_trans hd hlt)]

/-- **Monomial isolation for multivariate polynomials**: let `f ∈ A[y₁, ..., y_ℓ]`
be a nonzero polynomial with individual degree at most `K` in each variable. For `ε > 0` and
`M ≥ K * ℓ / ε`, choosing `z₁, ..., z_ℓ` independently and uniformly from `{0, ..., M}` isolates a
unique minimum-degree monomial of `f` under `y_i ↦ w^{z_i}` with probability at least `1 - ε`. -/
theorem monomial_isolation {A : Type*} [CommRing A] {ℓ K M : ℕ}
    {f : MvPolynomial (Fin ℓ) A} (hf : f ≠ 0) (hK : ∀ i : Fin ℓ, f.degreeOf i ≤ K)
    {ε : ℝ} (hε : 0 < ε) (hM : (K * ℓ : ℝ) / ε ≤ M) :
    1 - ε ≤ ((@Finset.filter (Fin ℓ → Fin (M + 1)) (fun z : Fin ℓ → Fin (M + 1) ↦
        ∃! e₀ ∈ f.support, ∀ e ∈ f.support,
          linearFormVal (fun i ↦ (z i).val) (fun i ↦ e₀ i) ≤
            linearFormVal (fun i ↦ (z i).val) (fun i ↦ e i))
        (Classical.decPred _) univ).card : ℝ) /
      (Fintype.card (Fin ℓ → Fin (M + 1)) : ℝ) := by
  classical
  let toVec : (Fin ℓ →₀ ℕ) → (Fin ℓ → ℕ) := fun e i ↦ e i
  have htoVec_inj : Function.Injective toVec := fun e₁ e₂ h ↦ Finsupp.ext fun i ↦ congrFun h i
  set C : Finset (Fin ℓ → ℕ) := f.support.image toVec
  have hC : C.Nonempty := (MvPolynomial.support_nonempty.2 hf).image toVec
  have hCK : ∀ v ∈ C, ∀ j, v j ≤ K := by
    intro v hv j
    obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    exact le_trans (MvPolynomial.le_degreeOf_of_mem_support j he) (hK j)
  refine le_trans (isolation_lemma_linear_forms (M := M) hC hCK hε hM) ?_
  have hsub : (univ.filter fun z : Fin ℓ → Fin (M + 1) ↦
      (minLinearForms C (fun j ↦ (z j).val)).card = 1) ⊆
      @Finset.filter (Fin ℓ → Fin (M + 1)) (fun z : Fin ℓ → Fin (M + 1) ↦
        ∃! e₀ ∈ f.support, ∀ e ∈ f.support,
          linearFormVal (fun i ↦ (z i).val) (fun i ↦ e₀ i) ≤
            linearFormVal (fun i ↦ (z i).val) (fun i ↦ e i))
        (Classical.decPred _) univ := by
    intro z hz
    have h1 : (minLinearForms C (fun j ↦ (z j).val)).card = 1 := (mem_filter.1 hz).2
    obtain ⟨v₀, hv₀⟩ := card_eq_one.1 h1
    have hv₀_mem : v₀ ∈ minLinearForms C (fun j ↦ (z j).val) := by simp [hv₀]
    obtain ⟨hv₀C, hv₀min⟩ := mem_minLinearForms.1 hv₀_mem
    obtain ⟨e₀, he₀, rfl⟩ := mem_image.1 hv₀C
    refine mem_filter.2 ⟨mem_univ z, e₀, ⟨he₀, fun e he ↦ hv₀min (toVec e) (mem_image_of_mem _ he)⟩,
      fun e ⟨he, hemin⟩ ↦ htoVec_inj ?_⟩
    have hv_mem : toVec e ∈ minLinearForms C (fun j ↦ (z j).val) := by
      refine mem_minLinearForms.2 ⟨mem_image_of_mem _ he, fun u hu ↦ ?_⟩
      obtain ⟨e', he', rfl⟩ := mem_image.1 hu
      exact hemin e' he'
    rw [hv₀, mem_singleton] at hv_mem
    exact hv_mem
  have hle : (univ.filter fun z : Fin ℓ → Fin (M + 1) ↦
      (minLinearForms C (fun j ↦ (z j).val)).card = 1).card ≤
      (@Finset.filter (Fin ℓ → Fin (M + 1)) (fun z : Fin ℓ → Fin (M + 1) ↦
        ∃! e₀ ∈ f.support, ∀ e ∈ f.support,
          linearFormVal (fun i ↦ (z i).val) (fun i ↦ e₀ i) ≤
            linearFormVal (fun i ↦ (z i).val) (fun i ↦ e i))
        (Classical.decPred _) univ).card :=
    card_le_card hsub
  have hposN : (0 : ℝ) < Fintype.card (Fin ℓ → Fin (M + 1)) := by
    exact_mod_cast Fintype.card_pos (α := Fin ℓ → Fin (M + 1))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hposN.le

/-- Deterministic monomial isolation for multivariate polynomials: when `K * ℓ ≤ M`, there exists
`z : Fin ℓ → ℕ` with `∀ i, z i ≤ M` and an exponent `e₀ ∈ f.support` whose substituted monomial
is uniquely minimized in `w`-degree, so `(monomialSubst z f).coeff d' = f.coeff e₀ ≠ 0`. -/
theorem exists_monomialSubst_unique_min {A : Type*} [CommRing A] {ℓ K M : ℕ}
    {f : MvPolynomial (Fin ℓ) A} (hf : f ≠ 0) (hK : ∀ i : Fin ℓ, f.degreeOf i ≤ K)
    (hM : K * ℓ ≤ M) :
    ∃ z : Fin ℓ → ℕ, (∀ i, z i ≤ M) ∧
      ∃ e₀ ∈ f.support,
        (∀ e ∈ f.support, e ≠ e₀ →
          linearFormVal z (fun i ↦ e₀ i) < linearFormVal z (fun i ↦ e i)) ∧
        (monomialSubst z f).coeff (linearFormVal z (fun i ↦ e₀ i)) = f.coeff e₀ := by
  classical
  let toVec : (Fin ℓ →₀ ℕ) → (Fin ℓ → ℕ) := fun e i ↦ e i
  have htoVec_inj : Function.Injective toVec := fun e₁ e₂ h ↦ Finsupp.ext fun i ↦ congrFun h i
  set C : Finset (Fin ℓ → ℕ) := f.support.image toVec
  have hC : C.Nonempty := (MvPolynomial.support_nonempty.2 hf).image toVec
  have hCK : ∀ v ∈ C, ∀ j, v j ≤ K := by
    intro v hv j
    obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    exact le_trans (MvPolynomial.le_degreeOf_of_mem_support j he) (hK j)
  obtain ⟨z, hz, v₀, hv₀C, hv₀min⟩ := exists_unique_min_linearForm hC hCK hM
  obtain ⟨e₀, he₀, rfl⟩ := mem_image.1 hv₀C
  have hmin : ∀ e ∈ f.support, e ≠ e₀ →
      linearFormVal z (fun i ↦ e₀ i) < linearFormVal z (fun i ↦ e i) := fun e he hne ↦
    hv₀min (toVec e) (mem_image_of_mem _ he) fun heq ↦ hne (htoVec_inj heq)
  exact ⟨z, hz, e₀, he₀, hmin, (coeff_monomialSubst_of_unique_min he₀ hmin).1⟩

end CslibFrontier.Computability.Circuit.Arithmetic
