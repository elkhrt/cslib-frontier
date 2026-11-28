/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Extremal-Degree Filtering for Monomial Isolation

Given a nonempty finite set `M` of multivariate monomials (represented as `Fin n →₀ ℕ`),
an extremal-degree filter on a variable `i` restricts `M` either to the monomials achieving
minimum degree in `i` (`minDegFilter`) or to those achieving maximum degree in `i`
(`maxDegFilter`).

This module establishes the tight combinatorial bound `exists_minMaxSeq_singleton`: any nonempty
set of fewer than `Nat.choose (k + l + 2) (l + 1)` monomials can be reduced to a singleton by
applying a sequence of at most `k` minimum-degree filters and at most `l` maximum-degree filters.
Every eliminated monomial strictly exceeds the surviving monomial in some down-filtered coordinate
or lies strictly below it in some up-filtered coordinate (`applyMinMaxSeq_elim`), providing a
reusable combinatorial primitive for sparse polynomial identity testing and hitting-set
constructions.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.MinMaxOp`: choice of minimum-degree
  or maximum-degree variable filter.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.minDegFilter`, `maxDegFilter`:
  coordinatewise extremal-degree filters on finite sets of monomials.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.applyMinMaxSeq`: sequential
  application of a list of extremal-degree filters.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.downCount`, `upCount`, `downSet`,
  `upSet`: operation counts and variable sets of a filter sequence.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.applyMinMaxSeq_elim`: every
  eliminated monomial is separated from any surviving monomial in a filtered variable.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.exists_minMaxSeq_singleton`:
  any nonempty set of fewer than `Nat.choose (k + l + 2) (l + 1)` monomials is reduced to a
  singleton by at most `k` minimum-degree and `l` maximum-degree filters.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.HittingSet

open Finset

/-- An operation selecting either minimal (`down i`) or maximal (`up i`) degree monomials
in variable `i`. -/
inductive MinMaxOp (n : ℕ) where
  /-- Select monomials of minimal degree in variable `i`. -/
  | down (i : Fin n)
  /-- Select monomials of maximal degree in variable `i`. -/
  | up (i : Fin n)

/-- Filter `M` to monomials minimizing degree in variable `i`. -/
noncomputable def minDegFilter {n : ℕ} (i : Fin n) (M : Finset (Fin n →₀ ℕ)) :
    Finset (Fin n →₀ ℕ) := by
  classical
  exact M.filter fun m => ∀ m' ∈ M, m i ≤ m' i

/-- Filter `M` to monomials maximizing degree in variable `i`. -/
noncomputable def maxDegFilter {n : ℕ} (i : Fin n) (M : Finset (Fin n →₀ ℕ)) :
    Finset (Fin n →₀ ℕ) := by
  classical
  exact M.filter fun m => ∀ m' ∈ M, m' i ≤ m i

/-- Apply a single `MinMaxOp` to a finite set of monomials. -/
noncomputable def applyMinMaxOp {n : ℕ} (op : MinMaxOp n) (M : Finset (Fin n →₀ ℕ)) :
    Finset (Fin n →₀ ℕ) :=
  match op with
  | .down i => minDegFilter i M
  | .up i => maxDegFilter i M

/-- Apply a sequence of `MinMaxOp`s from left to right. -/
noncomputable def applyMinMaxSeq {n : ℕ} :
    List (MinMaxOp n) → Finset (Fin n →₀ ℕ) → Finset (Fin n →₀ ℕ)
  | [], M => M
  | op :: ops, M => applyMinMaxSeq ops (applyMinMaxOp op M)

/-- Number of `down` operations in a filter sequence. -/
def downCount {n : ℕ} : List (MinMaxOp n) → ℕ
  | [] => 0
  | .down _ :: ops => downCount ops + 1
  | .up _ :: ops => downCount ops

/-- Number of `up` operations in a filter sequence. -/
def upCount {n : ℕ} : List (MinMaxOp n) → ℕ
  | [] => 0
  | .down _ :: ops => upCount ops
  | .up _ :: ops => upCount ops + 1

/-- Set of variable indices used in `down` operations of a filter sequence. -/
def downSet {n : ℕ} : List (MinMaxOp n) → Finset (Fin n)
  | [] => ∅
  | .down i :: ops => insert i (downSet ops)
  | .up _ :: ops => downSet ops

/-- Set of variable indices used in `up` operations of a filter sequence. -/
def upSet {n : ℕ} : List (MinMaxOp n) → Finset (Fin n)
  | [] => ∅
  | .down _ :: ops => upSet ops
  | .up i :: ops => insert i (upSet ops)

/-- The number of distinct `down` variables is bounded by `downCount`. -/
theorem card_downSet_le {n : ℕ} (ops : List (MinMaxOp n)) :
    (downSet ops).card ≤ downCount ops := by
  induction ops with
  | nil => simp [downSet, downCount]
  | cons op ops ih =>
    cases op with
    | down i =>
      simp only [downSet, downCount]
      exact (Finset.card_insert_le i _).trans (Nat.add_le_add_right ih 1)
    | up i => simpa [downSet, downCount] using ih

/-- The number of distinct `up` variables is bounded by `upCount`. -/
theorem card_upSet_le {n : ℕ} (ops : List (MinMaxOp n)) :
    (upSet ops).card ≤ upCount ops := by
  induction ops with
  | nil => simp [upSet, upCount]
  | cons op ops ih =>
    cases op with
    | down i => simpa [upSet, upCount] using ih
    | up i =>
      simp only [upSet, upCount]
      exact (Finset.card_insert_le i _).trans (Nat.add_le_add_right ih 1)

/-- Filtering a nonempty monomial set to minimal degree in variable `i` remains nonempty. -/
theorem minDegFilter_nonempty {n : ℕ} {i : Fin n} {M : Finset (Fin n →₀ ℕ)}
    (hM : M.Nonempty) : (minDegFilter i M).Nonempty := by
  classical
  obtain ⟨m, hm, hmin⟩ := M.exists_min_image (fun m : Fin n →₀ ℕ => m i) hM
  exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmin⟩⟩

/-- Filtering a nonempty monomial set to maximal degree in variable `i` remains nonempty. -/
theorem maxDegFilter_nonempty {n : ℕ} {i : Fin n} {M : Finset (Fin n →₀ ℕ)}
    (hM : M.Nonempty) : (maxDegFilter i M).Nonempty := by
  classical
  obtain ⟨m, hm, hmax⟩ := M.exists_max_image (fun m : Fin n →₀ ℕ => m i) hM
  exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmax⟩⟩

/-- Applying a filter sequence yields a subset of the original monomial set. -/
theorem applyMinMaxSeq_subset {n : ℕ} (ops : List (MinMaxOp n))
    (M : Finset (Fin n →₀ ℕ)) : applyMinMaxSeq ops M ⊆ M := by
  induction ops generalizing M with
  | nil => exact Finset.Subset.rfl
  | cons op ops ih =>
    refine (ih _).trans ?_
    cases op <;> simp [applyMinMaxOp, minDegFilter, maxDegFilter]

/-- Every monomial eliminated by `applyMinMaxSeq ops` is separated from any surviving monomial `m0`
by a strict inequality in some variable of `downSet ops` or `upSet ops`. -/
theorem applyMinMaxSeq_elim {n : ℕ} (ops : List (MinMaxOp n))
    {M : Finset (Fin n →₀ ℕ)} {m0 : Fin n →₀ ℕ} (hm0 : m0 ∈ applyMinMaxSeq ops M) :
    ∀ m ∈ M, m ∈ applyMinMaxSeq ops M ∨
      (∃ i ∈ downSet ops, m0 i < m i) ∨ (∃ i ∈ upSet ops, m i < m0 i) := by
  induction ops generalizing M with
  | nil => intro m hm; exact Or.inl hm
  | cons op ops ih =>
    intro m hm
    have hm0_step : m0 ∈ applyMinMaxOp op M := applyMinMaxSeq_subset ops _ hm0
    by_cases hm_step : m ∈ applyMinMaxOp op M
    · rcases ih hm0 m hm_step with h | ⟨i, hi, hlt⟩ | ⟨i, hi, hlt⟩
      · exact Or.inl h
      · refine Or.inr (Or.inl ⟨i, ?_, hlt⟩)
        cases op <;> simp [downSet, hi]
      · refine Or.inr (Or.inr ⟨i, ?_, hlt⟩)
        cases op <;> simp [upSet, hi]
    · cases op with
      | down i =>
        simp only [applyMinMaxOp, minDegFilter, Finset.mem_filter] at hm0_step hm_step
        have hle : m0 i ≤ m i := hm0_step.2 m hm
        have hlt : m0 i < m i := by
          by_contra hnot
          have heq : m i = m0 i := by omega
          exact hm_step ⟨hm, fun m' hm' => by rw [heq]; exact hm0_step.2 m' hm'⟩
        exact Or.inr (Or.inl ⟨i, by simp [downSet], hlt⟩)
      | up i =>
        simp only [applyMinMaxOp, maxDegFilter, Finset.mem_filter] at hm0_step hm_step
        have hle : m i ≤ m0 i := hm0_step.2 m hm
        have hlt : m i < m0 i := by
          by_contra hnot
          have heq : m i = m0 i := by omega
          exact hm_step ⟨hm, fun m' hm' => by rw [heq]; exact hm0_step.2 m' hm'⟩
        exact Or.inr (Or.inr ⟨i, by simp [upSet], hlt⟩)

/-- Any nonempty finite set `M` of fewer than `Nat.choose (k + l + 2) (l + 1)` monomials can be
reduced to a singleton by at most `k` minimum-degree filters and at most `l` maximum-degree
filters. -/
theorem exists_minMaxSeq_singleton {n : ℕ} :
    ∀ {N : ℕ} {k l : ℕ} {M : Finset (Fin n →₀ ℕ)},
      M.card = N → M.Nonempty → M.card < (k + l + 2).choose (l + 1) →
      ∃ ops : List (MinMaxOp n),
        downCount ops ≤ k ∧ upCount ops ≤ l ∧ (applyMinMaxSeq ops M).card = 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro k l M hN hne hlt
    by_cases h1 : M.card = 1
    · exact ⟨[], Nat.zero_le k, Nat.zero_le l, h1⟩
    · have hgt1 : 1 < M.card := by
        have := Finset.Nonempty.card_pos hne
        omega
      obtain ⟨m₁, hm₁, m₂, hm₂, hne12⟩ := Finset.one_lt_card.mp hgt1
      obtain ⟨i, hi⟩ : ∃ i : Fin n, m₁ i ≠ m₂ i := by
        by_contra hall
        push Not at hall
        exact hne12 (Finsupp.ext hall)
      let Mdown := minDegFilter i M
      let Mup := maxDegFilter i M
      have hdown_ne : Mdown.Nonempty := minDegFilter_nonempty hne
      have hup_ne : Mup.Nonempty := maxDegFilter_nonempty hne
      have hdisj : Disjoint Mdown Mup := by
        rw [Finset.disjoint_left]
        intro m hmd hmu
        simp only [Mdown, Mup, minDegFilter, maxDegFilter, Finset.mem_filter] at hmd hmu
        have h1le := hmd.2 m₁ hm₁
        have h2le := hmd.2 m₂ hm₂
        have h1ge := hmu.2 m₁ hm₁
        have h2ge := hmu.2 m₂ hm₂
        exact hi (by omega)
      have hsub : Mdown ∪ Mup ⊆ M :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsum : Mdown.card + Mup.card ≤ M.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub
      have hdown_lt_N : Mdown.card < N := by
        have := Finset.Nonempty.card_pos hup_ne
        omega
      have hup_lt_N : Mup.card < N := by
        have := Finset.Nonempty.card_pos hdown_ne
        omega
      have hpascal :
          (k + l + 2).choose (l + 1) =
            (k + l + 1).choose (l + 1) + (k + l + 1).choose l :=
        (Nat.choose_succ_succ (k + l + 1) l).trans (add_comm _ _)
      by_cases hbranch : Mdown.card < (k + l + 1).choose (l + 1)
      · have hk_pos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          subst hk0'
          rw [zero_add, Nat.choose_self] at hbranch
          have := Finset.Nonempty.card_pos hdown_ne
          omega
        have hk_eq : (k - 1) + l + 2 = k + l + 1 := by omega
        obtain ⟨ops, hdk, hul, hcard⟩ :=
          ih Mdown.card hdown_lt_N (k := k - 1) (l := l) rfl hdown_ne (hk_eq ▸ hbranch)
        exact ⟨.down i :: ops, by simp [downCount]; omega, by simpa [upCount] using hul, hcard⟩
      · have hup_lt : Mup.card < (k + l + 1).choose l := by omega
        have hl_pos : 0 < l := by
          by_contra hl0
          have hl0' : l = 0 := by omega
          subst hl0'
          rw [Nat.choose_zero_right] at hup_lt
          have := Finset.Nonempty.card_pos hup_ne
          omega
        have hl_eq : k + (l - 1) + 2 = k + l + 1 := by omega
        have hl_sub : (l - 1) + 1 = l := by omega
        obtain ⟨ops, hdk, hul, hcard⟩ :=
          ih Mup.card hup_lt_N (k := k) (l := l - 1) rfl hup_ne (by rwa [hl_eq, hl_sub])
        exact ⟨.up i :: ops, by simpa [downCount] using hdk, by simp [upCount]; omega, hcard⟩

end CslibFrontier.Computability.Circuit.Arithmetic.HittingSet
