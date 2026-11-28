module

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Parameterized Promise Reductions and OR Functions

This module defines deterministic fixed-parameter tractable (FPT) many-one reductions between
parameterized promise problems, together with polynomial-time and FPT OR functions that compress a
nonempty list of promise-problem instances into a single instance whose promise membership reflects
the disjunction of the inputs.

## Main definitions

* `CslibFrontier.Complexity.PromiseProblem.PromiseFPTReducible`: deterministic FPT many-one
  reducibility between parameterized promise problems.
* `CslibFrontier.Complexity.PromiseProblem.IsPolyORFunction`,
  `CslibFrontier.Complexity.PromiseProblem.HasPolyORFunction`: deterministic polynomial-time OR
  functions for promise problems.
* `CslibFrontier.Complexity.PromiseProblem.maxParam`: maximum parameter value over a list of
  instances.
* `CslibFrontier.Complexity.PromiseProblem.IsFPTORFunction`,
  `CslibFrontier.Complexity.PromiseProblem.HasFPTORFunction`: deterministic FPT OR functions for
  parameterized promise problems.

## Main results

* `CslibFrontier.Complexity.PromiseProblem.PromiseFPTReducible.trans`: transitivity of deterministic
  FPT promise reductions.
* `CslibFrontier.Complexity.PromiseProblem.PromiseFPTReducible.of_fptReducible`: lifting decision
  problem FPT reductions to promise problems.
* `CslibFrontier.Complexity.PromiseProblem.le_maxParam_of_mem`,
  `CslibFrontier.Complexity.PromiseProblem.maxParam_le_of_forall`: monotonicity bounds for
  `maxParam`.
-/

public section

namespace CslibFrontier.Complexity.PromiseProblem

open Cslib.Complexity Cslib.Complexity.PromiseProblem Finset Turing.MultiTapeTM
open scoped BigOperators

/-- A deterministic FPT many-one reduction between parameterized promise problems. -/
@[expose] def PromiseFPTReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (κA : α → ℕ) (κB : β → ℕ) (X : PromiseProblem α) (Y : PromiseProblem β) : Prop :=
  ∃ f : α → β, ComputableInFPTWithParam encA encB κA κB f ∧
    Set.MapsTo f X.yes Y.yes ∧ Set.MapsTo f X.no Y.no

/-- Deterministic FPT reductions on promise problems compose. -/
theorem PromiseFPTReducible.trans {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ} {κC : γ → ℕ}
    {X : PromiseProblem α} {Y : PromiseProblem β} {Z : PromiseProblem γ}
    (hXY : PromiseFPTReducible encA encB κA κB X Y)
    (hYZ : PromiseFPTReducible encB encC κB κC Y Z) :
    PromiseFPTReducible encA encC κA κC X Z := by
  obtain ⟨f, ⟨hf, h₁, hκ₁⟩, hfyes, hfno⟩ := hXY
  obtain ⟨g, ⟨hg, h₂, hκ₂⟩, hgyes, hgno⟩ := hYZ
  refine ⟨g ∘ f, ⟨hg.comp hf hκ₁, fun k => ∑ j ∈ Finset.range (h₁ k + 1), h₂ j, fun a => ?_⟩,
    hgyes.comp hfyes, hgno.comp hfno⟩
  exact (hκ₂ (f a)).trans
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (hκ₁ a))))

/-- Lifting a decision-problem `FPTReducible` to `PromiseFPTReducible` on `ofSet`. -/
theorem PromiseFPTReducible.of_fptReducible {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {B : Set β}
    (h : FPTReducible encA encB κA κB A B) :
    PromiseFPTReducible encA encB κA κB (ofSet A) (ofSet B) := by
  obtain ⟨f, hf, hiff⟩ := h
  exact ⟨f, hf, fun a ha => (hiff a).1 ha, fun a ha hfa => ha ((hiff a).2 hfa)⟩

/-- A deterministic polynomial-time OR function for a promise problem `Y`. -/
structure IsPolyORFunction {β : Type} (encB : β ↪ List Bool) (Y : PromiseProblem β)
    (C : List β → β) : Prop where
  /-- `C` runs in deterministic polynomial time. -/
  polyTime : ComputableInPolyTime C (encList encB) encB
  /-- If any entry in a nonempty list is YES, the output is YES. -/
  yes_of_exists : ∀ l : List β, l ≠ [] → (∃ x ∈ l, x ∈ Y.yes) → C l ∈ Y.yes
  /-- If all entries in a nonempty list are NO, the output is NO. -/
  no_of_forall : ∀ l : List β, l ≠ [] → (∀ x ∈ l, x ∈ Y.no) → C l ∈ Y.no

/-- Existence of a deterministic polynomial-time OR function for `Y`. -/
@[expose] def HasPolyORFunction {β : Type} (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  ∃ C : List β → β, IsPolyORFunction encB Y C

/-- Maximum parameter across a list of instances. -/
@[expose] def maxParam {β : Type} (κ : β → ℕ) (l : List β) : ℕ :=
  l.foldl (fun acc x => max acc (κ x)) 0

/-- Every list member has parameter at most `maxParam κ l`. -/
theorem le_maxParam_of_mem {β : Type} (κ : β → ℕ) {l : List β} {x : β} (hx : x ∈ l) :
    κ x ≤ maxParam κ l := by
  have hgen : ∀ (l : List β) (acc : ℕ), acc ≤ l.foldl (fun a y => max a (κ y)) acc ∧
      ∀ y ∈ l, κ y ≤ l.foldl (fun a z => max a (κ z)) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons hd tl ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc (κ hd))
      refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | htl
      · exact (le_max_right _ _).trans h1
      · exact h2 y htl
  exact (hgen l 0).2 x hx

/-- `maxParam κ l` is at most `B` if every element of `l` has `κ x ≤ B`. -/
theorem maxParam_le_of_forall {β : Type} (κ : β → ℕ) {l : List β} {B : ℕ}
    (h : ∀ x ∈ l, κ x ≤ B) : maxParam κ l ≤ B := by
  have hgen : ∀ (l : List β) (acc : ℕ), acc ≤ B → (∀ x ∈ l, κ x ≤ B) →
      l.foldl (fun a y => max a (κ y)) acc ≤ B := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons hd tl ih =>
      intro acc hacc hall
      exact ih (max acc (κ hd)) (max_le hacc (hall hd (by simp)))
        (fun y hy => hall y (List.mem_cons_of_mem hd hy))
  exact hgen l 0 (Nat.zero_le B) h

/-- A deterministic FPT OR function for a parameterized promise problem `(Y, κ)`. -/
structure IsFPTORFunction {β : Type} (encB : β ↪ List Bool) (κ : β → ℕ) (Y : PromiseProblem β)
    (C : List β → β) : Prop where
  /-- `C` runs in FPT time with respect to `maxParam κ`. -/
  fptTime : ComputableInFPTTime C (encList encB) encB (maxParam κ)
  /-- Output parameter is bounded by a function of `maxParam κ l` on nonempty lists. -/
  param_bound : ∃ g : ℕ → ℕ, ∀ l : List β, l ≠ [] → κ (C l) ≤ g (maxParam κ l)
  /-- If any entry in a nonempty list is YES, the output is YES. -/
  yes_of_exists : ∀ l : List β, l ≠ [] → (∃ x ∈ l, x ∈ Y.yes) → C l ∈ Y.yes
  /-- If all entries in a nonempty list are NO, the output is NO. -/
  no_of_forall : ∀ l : List β, l ≠ [] → (∀ x ∈ l, x ∈ Y.no) → C l ∈ Y.no

/-- Existence of a deterministic FPT OR function for `(Y, κ)`. -/
@[expose] def HasFPTORFunction {β : Type} (encB : β ↪ List Bool) (κ : β → ℕ)
    (Y : PromiseProblem β) : Prop :=
  ∃ C : List β → β, IsFPTORFunction encB κ Y C

end CslibFrontier.Complexity.PromiseProblem
