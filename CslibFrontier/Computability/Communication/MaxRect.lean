module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum-Rectangle Measure for Boolean Communication Matrices

This module defines the maximum-rectangle measure `maxRect A = α(A) / (√β(A) * ((|X| + |Y|) / 2))`
of a finite Boolean matrix `A : X → Y → Bool`, where `α(A) = onesCount A` is the number of
`true` entries and `β(A) = maxOneRectSize A` is the maximum area of a `1`-monochromatic
combinatorial rectangle. It also proves the universal upper bound `maxRect A ≤ √|X|` for square
Boolean matrices.
-/

public section

namespace CslibFrontier.Communication

/-- Number of `true` entries `α(A)` of a Boolean matrix `A : X → Y → Bool`. -/
@[expose] def onesCount {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) : ℕ :=
  (Finset.univ.filter fun p : X × Y => A p.1 p.2 = true).card

/-- Predicate that `S × T` is a `1`-monochromatic combinatorial rectangle in `A`. -/
@[expose] def IsOneRect {X Y : Type*} (A : X → Y → Bool) (S : Finset X) (T : Finset Y) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, A x y = true

/-- Maximum area `β(A)` of a `1`-monochromatic rectangle in `A : X → Y → Bool`. -/
noncomputable def maxOneRectSize {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Finset X × Finset Y => IsOneRect A p.1 p.2).sup
    fun p => p.1.card * p.2.card

/-- Maximum-rectangle measure `α(A) / (√β(A) * ((|X| + |Y|) / 2))` of a Boolean matrix. -/
noncomputable def maxRect {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) : ℝ :=
  (onesCount A : ℝ) /
    (Real.sqrt (maxOneRectSize A : ℝ) * (((Fintype.card X : ℝ) + Fintype.card Y) / 2))

/-- Every `1`-monochromatic rectangle has area at most `maxOneRectSize A`. -/
theorem card_mul_le_maxOneRectSize {X Y : Type*} [Fintype X] [Fintype Y]
    {A : X → Y → Bool} {S : Finset X} {T : Finset Y} (h : IsOneRect A S T) :
    S.card * T.card ≤ maxOneRectSize A := by
  classical
  unfold maxOneRectSize
  exact Finset.le_sup (f := fun p : Finset X × Finset Y => p.1.card * p.2.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (S, T), h⟩)

/-- Upper bound criterion for `maxOneRectSize A`. -/
theorem maxOneRectSize_le_iff {X Y : Type*} [Fintype X] [Fintype Y]
    {A : X → Y → Bool} {M : ℕ} :
    maxOneRectSize A ≤ M ↔ ∀ (S : Finset X) (T : Finset Y), IsOneRect A S T →
      S.card * T.card ≤ M := by
  classical
  constructor
  · intro h S T hrect
    exact (card_mul_le_maxOneRectSize hrect).trans h
  · intro h
    unfold maxOneRectSize
    refine Finset.sup_le fun p hp => ?_
    exact h p.1 p.2 (Finset.mem_filter.mp hp).2

/-- `maxRect A` is always nonnegative. -/
theorem maxRect_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) :
    0 ≤ maxRect A := by
  unfold maxRect
  positivity

/-- Universal square upper bound `maxRect A ≤ √|X|` on any `|X| × |X|` Boolean matrix. -/
theorem maxRect_le_sqrt_card {X : Type*} [Fintype X] (A : X → X → Bool) :
    maxRect A ≤ Real.sqrt (Fintype.card X : ℝ) := by
  unfold maxRect
  by_cases hα : onesCount A = 0
  · simp only [hα, Nat.cast_zero, zero_div]
    exact Real.sqrt_nonneg _
  have hα_pos : 0 < onesCount A := Nat.pos_of_ne_zero hα
  have hX_pos : 0 < Fintype.card X := by
    obtain ⟨p, _⟩ := Finset.card_pos.mp hα_pos
    exact Fintype.card_pos_iff.mpr ⟨p.1⟩
  have hα_eq : onesCount A = ∑ x : X, (Finset.univ.filter fun y : X => A x y = true).card := by
    unfold onesCount
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hex_row : ∃ x₀ : X,
      onesCount A ≤ Fintype.card X * (Finset.univ.filter fun y : X => A x₀ y = true).card := by
    by_contra hn
    push Not at hn
    have hlt : ∑ x : X, (Finset.univ.filter fun y : X => A x y = true).card * Fintype.card X <
        ∑ _x : X, onesCount A := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp hX_pos)) fun x _ => ?_
      have hx := hn x
      rw [Nat.mul_comm]
      exact hx
    rw [← Finset.sum_mul, ← hα_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [Nat.mul_comm] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨x₀, hx₀⟩ := hex_row
  let T₀ : Finset X := Finset.univ.filter fun y : X => A x₀ y = true
  have hrect : IsOneRect A {x₀} T₀ := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx]
    exact (Finset.mem_filter.mp hy).2
  have hβ_ge : T₀.card ≤ maxOneRectSize A := by
    have := card_mul_le_maxOneRectSize hrect
    simpa using this
  have hα_le_Xβ : (onesCount A : ℝ) ≤ (Fintype.card X : ℝ) * (maxOneRectSize A : ℝ) := by
    have hnat : onesCount A ≤ Fintype.card X * maxOneRectSize A :=
      hx₀.trans (Nat.mul_le_mul_left _ hβ_ge)
    exact_mod_cast hnat
  have hα_le_X2 : (onesCount A : ℝ) ≤ (Fintype.card X : ℝ) * (Fintype.card X : ℝ) := by
    have hnat : onesCount A ≤ Fintype.card (X × X) := Finset.card_le_univ _
    rw [Fintype.card_prod] at hnat
    exact_mod_cast hnat
  have hX_rpos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast hX_pos
  have hα_rpos : (0 : ℝ) < (onesCount A : ℝ) := by exact_mod_cast hα_pos
  have hβ_rpos : (0 : ℝ) < (maxOneRectSize A : ℝ) := by
    by_contra hle
    push Not at hle
    have h0 : (maxOneRectSize A : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hα_le_Xβ
    linarith
  have hhalf : (((Fintype.card X : ℝ) + (Fintype.card X : ℝ)) / 2) = (Fintype.card X : ℝ) := by ring
  rw [hhalf, div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hβ_rpos) hX_rpos)]
  have hsq : ((onesCount A : ℝ)) ^ 2 ≤
      (Real.sqrt (Fintype.card X : ℝ) *
        (Real.sqrt (maxOneRectSize A : ℝ) * (Fintype.card X : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hX_rpos.le, Real.sq_sqrt hβ_rpos.le]
    nlinarith
  have hrhs_nn : 0 ≤ Real.sqrt (Fintype.card X : ℝ) *
      (Real.sqrt (maxOneRectSize A : ℝ) * (Fintype.card X : ℝ)) := by positivity
  nlinarith

end CslibFrontier.Communication

end
