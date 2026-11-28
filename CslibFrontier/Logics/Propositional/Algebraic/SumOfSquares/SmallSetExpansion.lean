module

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Parity
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small-Set Boundary Expansion and Sum-of-Squares Degree Lower Bounds for Parity Systems

This module formalizes the boundary-expansion criterion for bounded-width parity proof systems
and Sum-of-Squares degree lower bounds over inhomogeneous linear equations modulo 2.

Given a `Cslib.Logic.PL.ParitySystem α`, the XOR-boundary `paritySymmDiff P y` of a subset of
equations `y : Finset (Fin P.length)` is the set of variables occurring in an odd number of
equations in `y`. A parity system is `(ρ₁, ρ₂)`-small-set expanding (`SmallSetExpanding P ρ₁ ρ₂`)
if every subset `y` of size at most `ρ₁ * P.length` has XOR-boundary of size at least
`ρ₂ * y.card`.

Whenever `0 < ρ₂`, `1 ≤ ρ₁ * P.length`, and `w < ρ₁ * ρ₂ * P.length / 2`, small-set expansion
prevents width-`w` parity derivations from reaching the contradiction `0 = 1`
(`not_derives_empty_true_of_smallSetExpanding`). Combining this with Schoenebeck's
pseudo-expectation construction (`Cslib.Logic.PL.ParitySystem.not_sos_refutableInDegree_toPolys`)
yields positive semidefiniteness of the parity moment matrix and degree-`d` Sum-of-Squares
refutation lower bounds (`not_sos_refutableInDegree_toPolys_of_smallSetExpanding`).

## Main definitions

* `CslibFrontier.SumOfSquares.paritySymmDiff`: XOR-boundary of a subset of parity equations.
* `CslibFrontier.SumOfSquares.SmallSetExpanding`: `(ρ₁, ρ₂)`-small-set boundary expansion.

## Main results

* `CslibFrontier.SumOfSquares.not_derives_empty_true_of_smallSetExpanding`: small-set boundary
  expansion rules out bounded-width parity derivations of `0 = 1`.
* `CslibFrontier.SumOfSquares.sum_sum_mul_parityValue_nonneg_of_smallSetExpanding`: positive
  semidefiniteness of the parity moment matrix under small-set expansion.
* `CslibFrontier.SumOfSquares.not_sos_refutableInDegree_toPolys_of_smallSetExpanding`:
  Sum-of-Squares refutation degree lower bound for small-set expanding parity systems.
-/

public section

namespace CslibFrontier.SumOfSquares

open Finset Cslib.Logic.PL
open scoped BigOperators symmDiff

/-- XOR-boundary of a subset `y` of equations in a parity system `P`: the variables occurring in
an odd number of equations indexed by `y`. -/
@[expose] def paritySymmDiff {α : Type*} [DecidableEq α] (P : ParitySystem α)
    (y : Finset (Fin P.length)) : Finset α :=
  (y.biUnion fun c ↦ (P.get c).vars).filter fun a ↦
    Odd (y.filter fun c ↦ a ∈ (P.get c).vars).card

/-- Membership characterization for `paritySymmDiff`. -/
theorem mem_paritySymmDiff_iff {α : Type*} [DecidableEq α] (P : ParitySystem α)
    (y : Finset (Fin P.length)) (a : α) :
    a ∈ paritySymmDiff P y ↔ Odd (y.filter fun c ↦ a ∈ (P.get c).vars).card := by
  simp only [paritySymmDiff, Finset.mem_filter, Finset.mem_biUnion, and_iff_right_iff_imp]
  intro hodd
  have hpos : 0 < (y.filter fun c ↦ a ∈ (P.get c).vars).card := by
    obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  exact ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩

/-- The XOR-boundary of the empty subset of equations is empty. -/
theorem paritySymmDiff_empty {α : Type*} [DecidableEq α] (P : ParitySystem α) :
    paritySymmDiff P ∅ = ∅ := by
  ext a; simp [mem_paritySymmDiff_iff]

/-- The XOR-boundary of a singleton `{c}` is the variable set of equation `c`. -/
theorem paritySymmDiff_singleton {α : Type*} [DecidableEq α] (P : ParitySystem α)
    (c : Fin P.length) :
    paritySymmDiff P {c} = (P.get c).vars := by
  ext a
  simp only [mem_paritySymmDiff_iff, Finset.filter_singleton]
  by_cases ha : a ∈ P[c.1].vars
  · simp [ha, odd_one]
  · simp [ha]

/-- `paritySymmDiff` is additive with respect to symmetric difference. -/
theorem paritySymmDiff_symmDiff {α : Type*} [DecidableEq α] (P : ParitySystem α)
    (y₁ y₂ : Finset (Fin P.length)) :
    paritySymmDiff P (y₁ ∆ y₂) = paritySymmDiff P y₁ ∆ paritySymmDiff P y₂ := by
  ext a
  simp only [mem_paritySymmDiff_iff, Finset.mem_symmDiff]
  let A : Finset (Fin P.length) := y₁.filter fun c ↦ a ∈ (P.get c).vars
  let B : Finset (Fin P.length) := y₂.filter fun c ↦ a ∈ (P.get c).vars
  have hfilt : (y₁ ∆ y₂).filter (fun c ↦ a ∈ (P.get c).vars) = A ∆ B := by
    ext c
    simp only [A, B, Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hfilt]
  have hcard : (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
    have hdisj : Disjoint (A \ B) (B \ A) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hunion : A ∆ B = (A \ B) ∪ (B \ A) := rfl
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    omega
  change Odd (A ∆ B).card ↔ (Odd A.card ∧ ¬ Odd B.card) ∨ (Odd B.card ∧ ¬ Odd A.card)
  simp only [Nat.odd_iff]
  omega

/-- `(ρ₁, ρ₂)`-small-set boundary expansion of a parity system `P`: every subset `y` of equations
of size at most `ρ₁ * P.length` has XOR-boundary of size at least `ρ₂ * y.card`. -/
@[expose] def SmallSetExpanding {α : Type*} [DecidableEq α] (P : ParitySystem α)
    (ρ₁ ρ₂ : ℝ) : Prop :=
  ∀ y : Finset (Fin P.length), (y.card : ℝ) ≤ ρ₁ * (P.length : ℝ) →
    ρ₂ * (y.card : ℝ) ≤ ((paritySymmDiff P y).card : ℝ)

/-- Small-set boundary expansion rules out bounded-width parity refutations: if `P` is
`(ρ₁, ρ₂)`-small-set expanding with `0 < ρ₂`, `1 ≤ ρ₁ * P.length`, and
`w < ρ₁ * ρ₂ * P.length / 2`, then width-`w` parity derivations from `P` cannot derive `0 = 1`. -/
theorem not_derives_empty_true_of_smallSetExpanding {α : Type*} [DecidableEq α]
    {w : ℕ} (P : ParitySystem α) {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂)
    (hρ₁m : 1 ≤ ρ₁ * (P.length : ℝ)) (hw : (w : ℝ) < ρ₁ * ρ₂ * (P.length : ℝ) / 2)
    (hexp : SmallSetExpanding P ρ₁ ρ₂) :
    ¬ P.Derives w ∅ true := by
  have hinv : ∀ S b, P.Derives w S b →
      ∃ y : Finset (Fin P.length),
        paritySymmDiff P y = S ∧
        (Odd (y.filter fun c ↦ (P.get c).rhs = true).card ↔ b = true) ∧
        (y.card : ℝ) ≤ ρ₁ * (P.length : ℝ) / 2 := by
    intro S b hder
    induction hder with
    | empty =>
      refine ⟨∅, paritySymmDiff_empty P, by simp, ?_⟩
      simp only [Finset.card_empty, Nat.cast_zero]; linarith
    | @mem S b hmem hSw =>
      obtain ⟨c, hc⟩ := List.mem_iff_get.mp hmem
      have hSc : (P.get c).vars = S := congrArg ParityEquation.vars hc
      have hbc : (P.get c).rhs = b := congrArg ParityEquation.rhs hc
      refine ⟨{c}, ?_, ?_, ?_⟩
      · rw [paritySymmDiff_singleton, hSc]
      · rw [Finset.filter_singleton, hbc]
        cases b <;> simp [odd_one]
      · by_contra hgt
        push Not at hgt
        have h1 : (({c} : Finset (Fin P.length)).card : ℝ) = 1 := by simp
        rw [h1] at hgt
        have hexp_c := hexp {c} (by rw [h1]; exact hρ₁m)
        rw [h1, mul_one, paritySymmDiff_singleton, hSc] at hexp_c
        have hSwR : (S.card : ℝ) ≤ (w : ℝ) := by exact_mod_cast hSw
        nlinarith
    | @symmDiff S₁ S₂ b₁ b₂ _ _ hcard ih₁ ih₂ =>
      obtain ⟨y₁, hS₁, hb₁, hy₁⟩ := ih₁
      obtain ⟨y₂, hS₂, hb₂, hy₂⟩ := ih₂
      refine ⟨y₁ ∆ y₂, ?_, ?_, ?_⟩
      · rw [paritySymmDiff_symmDiff, hS₁, hS₂]
      · let A : Finset (Fin P.length) := y₁.filter fun c ↦ (P.get c).rhs = true
        let B : Finset (Fin P.length) := y₂.filter fun c ↦ (P.get c).rhs = true
        have hfilt : (y₁ ∆ y₂).filter (fun c ↦ (P.get c).rhs = true) = A ∆ B := by
          ext c; simp only [A, B, Finset.mem_filter, Finset.mem_symmDiff]; tauto
        rw [hfilt]
        have hcardAB : (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
          have hdisj : Disjoint (A \ B) (B \ A) :=
            Finset.disjoint_left.mpr fun x h1 h2 ↦
              (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
          have hunion : A ∆ B = (A \ B) ∪ (B \ A) := rfl
          have h1 := Finset.card_sdiff_add_card_inter A B
          have h2 := Finset.card_sdiff_add_card_inter B A
          rw [Finset.inter_comm] at h2
          rw [hunion, Finset.card_union_of_disjoint hdisj]
          omega
        change Odd A.card ↔ b₁ = true at hb₁
        change Odd B.card ↔ b₂ = true at hb₂
        cases b₁ <;> cases b₂ <;> simp [Nat.odd_iff] at hb₁ hb₂ ⊢ <;> omega
      · have hy_le : ((y₁ ∆ y₂).card : ℝ) ≤ ρ₁ * (P.length : ℝ) := by
          have htri : (y₁ ∆ y₂).card ≤ y₁.card + y₂.card :=
            (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le y₁ y₂)
          have htriR : ((y₁ ∆ y₂).card : ℝ) ≤ (y₁.card : ℝ) + (y₂.card : ℝ) := by
            exact_mod_cast htri
          linarith
        have hexp_y := hexp (y₁ ∆ y₂) hy_le
        rw [paritySymmDiff_symmDiff, hS₁, hS₂] at hexp_y
        have hcardR : ((S₁ ∆ S₂).card : ℝ) ≤ (w : ℝ) := by exact_mod_cast hcard
        nlinarith
  intro hder
  obtain ⟨y, hSy, hby, hy_le⟩ := hinv ∅ true hder
  have hne : y.Nonempty := by
    have hodd : Odd (y.filter fun c ↦ (P.get c).rhs = true).card := hby.mpr rfl
    have hpos : 0 < (y.filter fun c ↦ (P.get c).rhs = true).card := by
      obtain ⟨t, ht⟩ := hodd; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    exact ⟨c, (Finset.mem_filter.mp hc).1⟩
  have hy1 : (1 : ℝ) ≤ (y.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hne
  have hexp_y := hexp y (by linarith)
  rw [hSy] at hexp_y
  simp only [Finset.card_empty, Nat.cast_zero] at hexp_y
  nlinarith

/-- Positive semidefiniteness of the width-`w` parity moment matrix for any `(ρ₁, ρ₂)`-small-set
expanding parity system with `w < ρ₁ * ρ₂ * P.length / 2`. -/
theorem sum_sum_mul_parityValue_nonneg_of_smallSetExpanding {α : Type*} [DecidableEq α]
    {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {w : ℕ} (P : ParitySystem α) {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂)
    (hρ₁m : 1 ≤ ρ₁ * (P.length : ℝ)) (hw : (w : ℝ) < ρ₁ * ρ₂ * (P.length : ℝ) / 2)
    (hexp : SmallSetExpanding P ρ₁ ρ₂)
    {ι : Type*} (s : Finset ι) (A : ι → Finset α) (hA : ∀ i ∈ s, 2 * #(A i) ≤ w) (a : ι → R) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * ParitySystem.parityValue P w (A i ∆ A j) :=
  ParitySystem.sum_sum_mul_parityValue_nonneg
    (not_derives_empty_true_of_smallSetExpanding P hρ₂ hρ₁m hw hexp) s A hA a

/-- **Small-set expansion Sum-of-Squares degree lower bound**: over any strictly ordered
commutative ring `R`, a `(ρ₁, ρ₂)`-small-set expanding parity system on finitely many variables
has no Sum-of-Squares refutation of degree `d < ρ₁ * ρ₂ * P.length / 2`. -/
theorem not_sos_refutableInDegree_toPolys_of_smallSetExpanding {α : Type*} [DecidableEq α]
    [Fintype α] {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {d : ℕ} (P : ParitySystem α) {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂)
    (hρ₁m : 1 ≤ ρ₁ * (P.length : ℝ)) (hd : (d : ℝ) < ρ₁ * ρ₂ * (P.length : ℝ) / 2)
    (hexp : SmallSetExpanding P ρ₁ ρ₂) :
    ¬ SOS.RefutableInDegree (P.toPolys R) d :=
  ParitySystem.not_sos_refutableInDegree_toPolys
    (not_derives_empty_true_of_smallSetExpanding P hρ₂ hρ₁m hd hexp)

end CslibFrontier.SumOfSquares
