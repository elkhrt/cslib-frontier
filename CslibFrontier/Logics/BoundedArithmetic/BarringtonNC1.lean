/-
Copyright (c) 2026 CSLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CSLib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.BranchingProgram.PolyLength
public import CslibFrontier.Computability.Circuit.Boolean.FormalComplexityMeasure
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Foundations.GroupTheory.Perm.FiveCycle
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Non-Solvable Group Commutators and Barrington's Width-5 Simulation

This module develops the group-theoretic commutator mechanism behind Barrington's theorem and
constructs an explicit, computable compiler from fan-in-2 De Morgan Boolean formulas to width-5
permutation branching programs over the symmetric group `S₅` (`Equiv.Perm (Fin 5)`) and its
alternating subgroup `A₅` (`alternatingGroup (Fin 5)`).

## Mathematical overview

1. **Non-solvable groups and commutator-reproducing subsets.** Any subset `C` of a group `G`
   in which every element is a commutator `⁅α, β⁆` of two elements of `C` is contained in every
   term of the derived series `Subgroup.derivedSeries G k`
   (`mem_derivedSeries_of_forall_commutator`). Consequently, if `C` contains a non-identity
   element, `G` cannot be solvable (`not_isSolvable_of_forall_commutator`). Conversely, in any
   finite non-solvable group `G`, the derived series stabilizes at a nontrivial normal perfect
   subgroup (`exists_perfect_derivedSeries_of_not_isSolvable`).
2. **Explicit computable 5-cycle commutators in `S₅` and `A₅`.** Starting from the explicit
   5-cycles `(0 1 2 3 4)`, `(0 2 4 3 1)`, and `(0 3 2 4 1)` satisfying
   `⁅(0 1 2 3 4), (0 2 4 3 1)⁆ = (0 3 2 4 1)` with explicit even 3-cycle conjugators `(1 2 4)`
   and `(1 3 4)`, we build a computable orbit bijection `fiveCycleOrbitPerm` conjugating
   `(0 1 2 3 4)` to any given 5-cycle `γ : Equiv.Perm (Fin 5)`. Conjugating the base identity
   produces explicit computable 5-cycles `commFactorLeft γ hγ` and `commFactorRight γ hγ`, both
   conjugate to `γ` inside `A₅`, whose commutator equals `γ`. As immediate corollaries, every
   5-cycle lies in every term of the derived series of `S₅` and `A₅`, neither `A₅` nor `S₅` is
   solvable, and `A₅` is perfect (`commutator (alternatingGroup (Fin 5)) = ⊤`).
3. **Constructive width-5 permutation branching program simulation.** Using
   `Cslib.BranchingPrograms.MonoidProgram`, program conjugation (`conjugateProgram`), negation
   (`negateProgram`), and commutator composition (`commutatorProgram`),
   `compileCanonicalAlternating` and `compileFormula` computably translate any fan-in-2 De Morgan
   formula `F` into a width-5 permutation branching program over `A₅` and `S₅` of length at most
   `4 ^ F.depthWith Cslib.Circuits.Boolean.binaryCost` (hence at most `4 ^ F.depth`). We also
   establish the layered state-transition semantics `runState` on `Fin 5` and remove the nonempty
   input hypothesis for constant-free formulas (`compileConstantFree`).

## Main definitions

* `Cslib.Logic.BoundedArithmetic.commLeftBase`,
  `Cslib.Logic.BoundedArithmetic.commRightBase`,
  `Cslib.Logic.BoundedArithmetic.commTargetBase`: base 5-cycles in `S₅` with
  `⁅commLeftBase, commRightBase⁆ = commTargetBase`.
* `Cslib.Logic.BoundedArithmetic.fiveCycleOrbitPerm`,
  `Cslib.Logic.BoundedArithmetic.conjFromCommTargetBase`: computable conjugators in `S₅` from
  the base 5-cycles to an arbitrary 5-cycle.
* `Cslib.Logic.BoundedArithmetic.commFactorLeft`,
  `Cslib.Logic.BoundedArithmetic.commFactorRight`: computable 5-cycle commutator factors for an
  arbitrary 5-cycle in `S₅`.
* `Cslib.Logic.BoundedArithmetic.conjugateProgram`,
  `Cslib.Logic.BoundedArithmetic.negateProgram`,
  `Cslib.Logic.BoundedArithmetic.commutatorProgram`,
  `Cslib.Logic.BoundedArithmetic.runState`: algebraic and state-level operations on permutation
  branching programs.
* `Cslib.Logic.BoundedArithmetic.compileCanonicalAlternating`,
  `Cslib.Logic.BoundedArithmetic.compileCanonical`,
  `Cslib.Logic.BoundedArithmetic.compileFormula`,
  `Cslib.Logic.BoundedArithmetic.compileConstantFree`: computable compilers from fan-in-2
  Boolean formulas to width-5 permutation branching programs.

## Main results

* `Cslib.Logic.BoundedArithmetic.mem_derivedSeries_of_forall_commutator`,
  `Cslib.Logic.BoundedArithmetic.not_isSolvable_of_forall_commutator`,
  `Cslib.Logic.BoundedArithmetic.exists_perfect_derivedSeries_of_not_isSolvable`: derived-series
  and non-solvability theorems for commutator-reproducing subsets and finite non-solvable groups.
* `Cslib.Logic.BoundedArithmetic.commutator_commFactorLeft_commFactorRight`,
  `Cslib.Logic.BoundedArithmetic.isFiveCycle_commFactorLeft`,
  `Cslib.Logic.BoundedArithmetic.isFiveCycle_commFactorRight`: explicit 5-cycle commutator
  factorization of every 5-cycle in `S₅`.
* `Cslib.Logic.BoundedArithmetic.not_isSolvable_alternatingGroup_fin_five`,
  `Cslib.Logic.BoundedArithmetic.commutator_alternatingGroup_fin_five_eq_top`: non-solvability
  and perfection of `A₅`.
* `Cslib.Logic.BoundedArithmetic.compileFormula_computes`,
  `Cslib.Logic.BoundedArithmetic.compileFormula_length_le_binaryDepth`,
  `Cslib.Logic.BoundedArithmetic.compileFormula_length_le_depth`,
  `Cslib.Logic.BoundedArithmetic.barrington_simulation_of_depth_le`,
  `Cslib.Logic.BoundedArithmetic.barrington_constantFree`: Barrington's width-5 permutation
  branching program simulation with the unconditional `4 ^ d` length bound.
* `Cslib.Logic.BoundedArithmetic.compileFormula_runState_accept_iff`,
  `Cslib.Logic.BoundedArithmetic.compileFormula_runState_reject_iff`: layered state-transition
  acceptance and rejection characterizations on `Fin 5`.
-/

public section

namespace Cslib.Logic.BoundedArithmetic

open Equiv Equiv.Perm Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Boolean
open scoped commutatorElement

/-! ### Non-solvable groups and derived-series commutator invariants -/

/-- If every element of `C` is a commutator of two elements of `C`, then `C` is contained in every
term of the derived series of `G`. -/
theorem mem_derivedSeries_of_forall_commutator {G : Type*} [Group G] {C : Set G}
    (hcomm : ∀ σ ∈ C, ∃ α ∈ C, ∃ β ∈ C, ⁅α, β⁆ = σ) {σ : G} (hσ : σ ∈ C) (k : ℕ) :
    σ ∈ Subgroup.derivedSeries G k := by
  induction k generalizing σ with
  | zero => exact Subgroup.mem_top σ
  | succ k ih =>
    obtain ⟨α, hα, β, hβ, rfl⟩ := hcomm σ hσ
    exact Subgroup.commutator_mem_commutator (ih hα) (ih hβ)

/-- A group containing a non-identity element in a commutator-reproducing subset is not solvable. -/
theorem not_isSolvable_of_forall_commutator {G : Type*} [Group G] {C : Set G}
    (hcomm : ∀ σ ∈ C, ∃ α ∈ C, ∃ β ∈ C, ⁅α, β⁆ = σ) {σ : G} (hσ : σ ∈ C) (hne : σ ≠ 1) :
    ¬ Group.IsSolvable G :=
  Group.not_isSolvable_of_mem_derivedSeries hne (mem_derivedSeries_of_forall_commutator hcomm hσ)

/-- No solvable group admits a commutator-reproducing subset containing a non-identity element. -/
theorem not_exists_commutator_subset_of_isSolvable {G : Type*} [Group G] [Group.IsSolvable G] :
    ¬ ∃ C : Set G, (∃ σ ∈ C, σ ≠ 1) ∧ ∀ σ ∈ C, ∃ α ∈ C, ∃ β ∈ C, ⁅α, β⁆ = σ := by
  rintro ⟨C, ⟨σ, hσ, hne⟩, hcomm⟩
  exact not_isSolvable_of_forall_commutator hcomm hσ hne inferInstance

/-- In any finite non-solvable group, the derived series stabilizes at a nontrivial normal perfect
subgroup. -/
theorem exists_perfect_derivedSeries_of_not_isSolvable (G : Type*) [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) :
    ∃ k : ℕ, Subgroup.derivedSeries G k ≠ ⊥ ∧
      ⁅Subgroup.derivedSeries G k, Subgroup.derivedSeries G k⁆ = Subgroup.derivedSeries G k := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hstab : ∀ m k, Fintype.card (Subgroup.derivedSeries G k) ≤ m →
      ∃ j, Subgroup.derivedSeries G (j + 1) = Subgroup.derivedSeries G j := by
    intro m
    induction m with
    | zero =>
      intro k hk
      exact absurd (hk.trans_lt' Fintype.card_pos) (Nat.not_lt_zero _)
    | succ m ih =>
      intro k hk
      have hle : Subgroup.derivedSeries G (k + 1) ≤ Subgroup.derivedSeries G k :=
        Subgroup.derivedSeries_antitone G (Nat.le_succ k)
      by_cases heq : Subgroup.derivedSeries G (k + 1) = Subgroup.derivedSeries G k
      · exact ⟨k, heq⟩
      · have hnotSurj : ¬ Function.Surjective (Subgroup.inclusion hle) := by
          intro hsurj
          apply heq
          refine le_antisymm hle fun x hx => ?_
          obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
          have hval : (y : G) = x := congrArg Subtype.val hy
          exact hval ▸ y.2
        have hlt : Fintype.card (Subgroup.derivedSeries G (k + 1)) <
            Fintype.card (Subgroup.derivedSeries G k) :=
          Fintype.card_lt_of_injective_not_surjective (Subgroup.inclusion hle)
            (Subgroup.inclusion_injective hle) hnotSurj
        exact ih (k + 1) (Nat.le_of_lt_succ (hlt.trans_le hk))
  obtain ⟨k, hk⟩ := hstab (Fintype.card (Subgroup.derivedSeries G 0)) 0 le_rfl
  refine ⟨k, fun hbot => hG ⟨⟨k, hbot⟩⟩, hk⟩

/-! ### Explicit 5-cycle commutators and computable conjugacy in `S₅` -/

/-- The canonical 5-cycle `(0 1 2 3 4)` in `S₅`. -/
@[expose] def commLeftBase : Perm (Fin 5) :=
  ([0, 1, 2, 3, 4] : List (Fin 5)).formPerm

/-- The conjugate 5-cycle `(0 2 4 3 1)` in `S₅`. -/
@[expose] def commRightBase : Perm (Fin 5) :=
  ([0, 2, 4, 3, 1] : List (Fin 5)).formPerm

/-- The 5-cycle `(0 3 2 4 1)` in `S₅`, equal to `⁅commLeftBase, commRightBase⁆`. -/
@[expose] def commTargetBase : Perm (Fin 5) :=
  ([0, 3, 2, 4, 1] : List (Fin 5)).formPerm

/-- Explicit even 3-cycle `(1 2 4)` conjugating `commLeftBase` to `commRightBase`. -/
@[expose] def conjLeftToRight : Perm (Fin 5) :=
  ([1, 2, 4] : List (Fin 5)).formPerm

/-- Explicit even 3-cycle `(1 3 4)` conjugating `commLeftBase` to `commTargetBase`. -/
@[expose] def conjLeftToTarget : Perm (Fin 5) :=
  ([1, 3, 4] : List (Fin 5)).formPerm

/-- `commLeftBase` is a 5-cycle. -/
theorem isFiveCycle_commLeftBase : IsFiveCycle commLeftBase :=
  isFiveCycle_formPerm (by decide) rfl

/-- `commRightBase` is a 5-cycle. -/
theorem isFiveCycle_commRightBase : IsFiveCycle commRightBase :=
  isFiveCycle_formPerm (by decide) rfl

/-- `commTargetBase` is a 5-cycle. -/
theorem isFiveCycle_commTargetBase : IsFiveCycle commTargetBase :=
  isFiveCycle_formPerm (by decide) rfl

/-- Explicit commutator identity `⁅(0 1 2 3 4), (0 2 4 3 1)⁆ = (0 3 2 4 1)` in `S₅`. -/
theorem commutator_commLeftBase_commRightBase :
    ⁅commLeftBase, commRightBase⁆ = commTargetBase := by
  decide

/-- `conjLeftToRight` conjugates `commLeftBase` to `commRightBase`. -/
theorem conjLeftToRight_conj :
    conjLeftToRight * commLeftBase * conjLeftToRight⁻¹ = commRightBase := by
  decide

/-- `conjLeftToTarget` conjugates `commLeftBase` to `commTargetBase`. -/
theorem conjLeftToTarget_conj :
    conjLeftToTarget * commLeftBase * conjLeftToTarget⁻¹ = commTargetBase := by
  decide

/-- `conjLeftToTarget⁻¹` conjugates `commTargetBase` back to `commLeftBase`. -/
theorem conjTargetToLeft_conj :
    conjLeftToTarget⁻¹ * commTargetBase * conjLeftToTarget = commLeftBase := by
  decide

/-- `conjLeftToRight * conjLeftToTarget⁻¹` conjugates `commTargetBase` to `commRightBase`. -/
theorem conjTargetToRight_conj :
    (conjLeftToRight * conjLeftToTarget⁻¹) * commTargetBase *
      (conjLeftToRight * conjLeftToTarget⁻¹)⁻¹ = commRightBase := by
  decide

/-- `conjLeftToRight` is an even permutation in `A₅`. -/
theorem conjLeftToRight_mem_alternatingGroup : conjLeftToRight ∈ alternatingGroup (Fin 5) := by
  rw [Perm.mem_alternatingGroup]
  decide

/-- `conjLeftToTarget` is an even permutation in `A₅`. -/
theorem conjLeftToTarget_mem_alternatingGroup : conjLeftToTarget ∈ alternatingGroup (Fin 5) := by
  rw [Perm.mem_alternatingGroup]
  decide

/-- Every 5-cycle is a single cycle. -/
theorem isCycle_of_isFiveCycle {α : Type*} [DecidableEq α] [Fintype α] {σ : Perm α}
    (hσ : IsFiveCycle σ) : σ.IsCycle :=
  card_cycleType_eq_one.mp (by rw [hσ.cycleType]; rfl)

/-- Every 5-cycle has order `5`. -/
theorem orderOf_eq_five_of_isFiveCycle {α : Type*} [DecidableEq α] [Fintype α] {σ : Perm α}
    (hσ : IsFiveCycle σ) : orderOf σ = 5 := by
  rw [← lcm_cycleType, hσ.cycleType]
  simp

/-- The fifth power of any 5-cycle is the identity. -/
theorem pow_five_eq_one_of_isFiveCycle {α : Type*} [DecidableEq α] [Fintype α] {σ : Perm α}
    (hσ : IsFiveCycle σ) : σ ^ 5 = 1 := by
  rw [← orderOf_eq_five_of_isFiveCycle hσ]
  exact pow_orderOf_eq_one σ

/-- The support of a 5-cycle on `Fin 5` is the entire type `Fin 5`. -/
theorem support_eq_univ_of_isFiveCycle {σ : Perm (Fin 5)} (hσ : IsFiveCycle σ) :
    σ.support = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [← sum_cycleType, hσ.cycleType]
  simp

/-- A 5-cycle on `Fin 5` has no fixed points. -/
theorem apply_ne_self_of_isFiveCycle {σ : Perm (Fin 5)} (hσ : IsFiveCycle σ) (s : Fin 5) :
    σ s ≠ s := by
  have hs : s ∈ σ.support := by
    rw [support_eq_univ_of_isFiveCycle hσ]
    exact Finset.mem_univ s
  exact mem_support.mp hs

/-- For any 5-cycle `σ` on `Fin 5` and base point `s`, the orbit map `k ↦ (σ ^ k) s` is
injective. -/
theorem pow_apply_injective_of_isFiveCycle {σ : Perm (Fin 5)} (hσ : IsFiveCycle σ) (s : Fin 5) :
    Function.Injective fun k : Fin 5 => (σ ^ k.val) s := by
  have hfix : ∀ m < 5, (σ ^ m) s = s → m = 0 := by
    intro m hm hms
    have hpow : σ ^ m = 1 := by
      refine Perm.ext fun t => ?_
      have hc := isCycle_of_isFiveCycle hσ
      have hsame : σ.SameCycle s t :=
        hc.sameCycle (apply_ne_self_of_isFiveCycle hσ s) (apply_ne_self_of_isFiveCycle hσ t)
      obtain ⟨r, rfl⟩ := hsame
      have hcomm : (σ ^ m : Perm (Fin 5)) * (σ ^ r) = (σ ^ r) * (σ ^ m) := by
        rw [← zpow_natCast, ← zpow_add, add_comm, zpow_add]
      change ((σ ^ m) * (σ ^ r)) s = (σ ^ r) s
      rw [hcomm]
      change (σ ^ r) ((σ ^ m) s) = (σ ^ r) s
      rw [hms]
    have hdvd : 5 ∣ m := by
      rw [← orderOf_eq_five_of_isFiveCycle hσ]
      exact orderOf_dvd_of_pow_eq_one hpow
    exact Nat.eq_zero_of_dvd_of_lt hdvd hm
  intro i j hij
  dsimp only at hij
  rcases le_total i.val j.val with hle | hle
  · have hsub : (σ ^ (j.val - i.val)) s = s := by
      apply (σ ^ i.val).injective
      change ((σ ^ i.val) * (σ ^ (j.val - i.val))) s = (σ ^ i.val) s
      rw [← pow_add, Nat.add_sub_of_le hle, hij]
    have hzero : j.val - i.val = 0 := hfix (j.val - i.val) (by omega) hsub
    exact Fin.ext (by omega)
  · have hsub : (σ ^ (i.val - j.val)) s = s := by
      apply (σ ^ j.val).injective
      change ((σ ^ j.val) * (σ ^ (i.val - j.val))) s = (σ ^ j.val) s
      rw [← pow_add, Nat.add_sub_of_le hle, ← hij]
    have hzero : i.val - j.val = 0 := hfix (i.val - j.val) (by omega) hsub
    exact Fin.ext (by omega)

/-- The orbit map `k ↦ (γ ^ k) 0` is surjective for every 5-cycle `γ` on `Fin 5`. -/
theorem pow_zero_surjective_of_isFiveCycle {γ : Perm (Fin 5)} (hγ : IsFiveCycle γ) :
    Function.Surjective fun k : Fin 5 => (γ ^ k.val) 0 :=
  Finite.injective_iff_surjective.mp (pow_apply_injective_of_isFiveCycle hγ 0)

/-- Computable orbit permutation sending `k : Fin 5` to `(γ ^ k) 0` for any 5-cycle `γ`. Its
conjugation transports `commLeftBase = (0 1 2 3 4)` to `γ`. -/
@[expose] def fiveCycleOrbitPerm (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) : Perm (Fin 5) where
  toFun k := (γ ^ k.val) 0
  invFun y :=
    if y = 0 then 0
    else if y = γ 0 then 1
    else if y = (γ ^ 2) 0 then 2
    else if y = (γ ^ 3) 0 then 3
    else 4
  left_inv k := by
    have hinj := pow_apply_injective_of_isFiveCycle hγ 0
    have hne : ∀ a b : Fin 5, a ≠ b → (γ ^ a.val) 0 ≠ (γ ^ b.val) 0 :=
      fun a b hab h => hab (hinj h)
    have h10 : γ 0 ≠ 0 := by simpa using hne 1 0 (by decide)
    have h20 : (γ ^ 2) 0 ≠ 0 := by simpa using hne 2 0 (by decide)
    have h21 : (γ ^ 2) 0 ≠ γ 0 := by simpa using hne 2 1 (by decide)
    have h30 : (γ ^ 3) 0 ≠ 0 := by simpa using hne 3 0 (by decide)
    have h31 : (γ ^ 3) 0 ≠ γ 0 := by simpa using hne 3 1 (by decide)
    have h32 : (γ ^ 3) 0 ≠ (γ ^ 2) 0 := by simpa using hne 3 2 (by decide)
    have h40 : (γ ^ 4) 0 ≠ 0 := by simpa using hne 4 0 (by decide)
    have h41 : (γ ^ 4) 0 ≠ γ 0 := by simpa using hne 4 1 (by decide)
    have h42 : (γ ^ 4) 0 ≠ (γ ^ 2) 0 := by simpa using hne 4 2 (by decide)
    have h43 : (γ ^ 4) 0 ≠ (γ ^ 3) 0 := by simpa using hne 4 3 (by decide)
    fin_cases k
    · simp
    · simp [h10]
    · simp [h20, h21]
    · simp [h30, h31, h32]
    · simp [h40, h41, h42, h43]
  right_inv y := by
    obtain ⟨k, rfl⟩ := pow_zero_surjective_of_isFiveCycle hγ y
    dsimp only
    have hinj := pow_apply_injective_of_isFiveCycle hγ 0
    have hne : ∀ a b : Fin 5, a ≠ b → (γ ^ a.val) 0 ≠ (γ ^ b.val) 0 :=
      fun a b hab h => hab (hinj h)
    have h10 : γ 0 ≠ 0 := by simpa using hne 1 0 (by decide)
    have h20 : (γ ^ 2) 0 ≠ 0 := by simpa using hne 2 0 (by decide)
    have h21 : (γ ^ 2) 0 ≠ γ 0 := by simpa using hne 2 1 (by decide)
    have h30 : (γ ^ 3) 0 ≠ 0 := by simpa using hne 3 0 (by decide)
    have h31 : (γ ^ 3) 0 ≠ γ 0 := by simpa using hne 3 1 (by decide)
    have h32 : (γ ^ 3) 0 ≠ (γ ^ 2) 0 := by simpa using hne 3 2 (by decide)
    have h40 : (γ ^ 4) 0 ≠ 0 := by simpa using hne 4 0 (by decide)
    have h41 : (γ ^ 4) 0 ≠ γ 0 := by simpa using hne 4 1 (by decide)
    have h42 : (γ ^ 4) 0 ≠ (γ ^ 2) 0 := by simpa using hne 4 2 (by decide)
    have h43 : (γ ^ 4) 0 ≠ (γ ^ 3) 0 := by simpa using hne 4 3 (by decide)
    fin_cases k
    · simp
    · simp [h10]
    · simp [h20, h21]
    · simp [h30, h31, h32]
    · simp [h40, h41, h42, h43]

/-- `fiveCycleOrbitPerm γ hγ` conjugates `commLeftBase = (0 1 2 3 4)` to `γ`. -/
theorem fiveCycleOrbitPerm_conj (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    fiveCycleOrbitPerm γ hγ * commLeftBase * (fiveCycleOrbitPerm γ hγ)⁻¹ = γ := by
  refine Perm.ext fun y => ?_
  obtain ⟨k, rfl⟩ := pow_zero_surjective_of_isFiveCycle hγ y
  dsimp only
  have hinv : (fiveCycleOrbitPerm γ hγ)⁻¹ ((γ ^ k.val) 0) = k :=
    (fiveCycleOrbitPerm γ hγ).left_inv k
  change (fiveCycleOrbitPerm γ hγ) (commLeftBase ((fiveCycleOrbitPerm γ hγ)⁻¹ ((γ ^ k.val) 0))) =
    γ ((γ ^ k.val) 0)
  rw [hinv]
  have h5 : (γ ^ 5) 0 = 0 := by rw [pow_five_eq_one_of_isFiveCycle hγ]; rfl
  fin_cases k
  · have hstep : commLeftBase 0 = 1 := by decide
    simp [fiveCycleOrbitPerm, hstep]
  · have hstep : commLeftBase 1 = 2 := by decide
    simp [fiveCycleOrbitPerm, hstep, pow_succ']
  · have hstep : commLeftBase 2 = 3 := by decide
    simp [fiveCycleOrbitPerm, hstep, pow_succ']
  · have hstep : commLeftBase 3 = 4 := by decide
    simp [fiveCycleOrbitPerm, hstep, pow_succ']
  · change 0 = (γ * γ ^ 4) 0
    rw [← pow_succ']
    exact h5.symm

/-- Computable conjugating permutation sending `commTargetBase` to an arbitrary 5-cycle `γ`. -/
@[expose] def conjFromCommTargetBase (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) : Perm (Fin 5) :=
  fiveCycleOrbitPerm γ hγ * conjLeftToTarget⁻¹

/-- `conjFromCommTargetBase γ hγ` conjugates `commTargetBase` to `γ`. -/
theorem conjFromCommTargetBase_conj (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    conjFromCommTargetBase γ hγ * commTargetBase * (conjFromCommTargetBase γ hγ)⁻¹ = γ := by
  rw [conjFromCommTargetBase, mul_inv_rev, inv_inv]
  calc fiveCycleOrbitPerm γ hγ * conjLeftToTarget⁻¹ * commTargetBase *
        (conjLeftToTarget * (fiveCycleOrbitPerm γ hγ)⁻¹)
      = fiveCycleOrbitPerm γ hγ * (conjLeftToTarget⁻¹ * commTargetBase * conjLeftToTarget) *
          (fiveCycleOrbitPerm γ hγ)⁻¹ := by group
    _ = fiveCycleOrbitPerm γ hγ * commLeftBase * (fiveCycleOrbitPerm γ hγ)⁻¹ := by
        rw [conjTargetToLeft_conj]
    _ = γ := fiveCycleOrbitPerm_conj γ hγ

/-- Explicit computable left 5-cycle commutator factor of a 5-cycle `γ` in `S₅`. -/
@[expose] def commFactorLeft (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) : Perm (Fin 5) :=
  conjFromCommTargetBase γ hγ * commLeftBase * (conjFromCommTargetBase γ hγ)⁻¹

/-- Explicit computable right 5-cycle commutator factor of a 5-cycle `γ` in `S₅`. -/
@[expose] def commFactorRight (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) : Perm (Fin 5) :=
  conjFromCommTargetBase γ hγ * commRightBase * (conjFromCommTargetBase γ hγ)⁻¹

/-- `commFactorLeft γ hγ` is a 5-cycle. -/
theorem isFiveCycle_commFactorLeft (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    IsFiveCycle (commFactorLeft γ hγ) :=
  isFiveCycle_commLeftBase.conj _

/-- `commFactorRight γ hγ` is a 5-cycle. -/
theorem isFiveCycle_commFactorRight (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    IsFiveCycle (commFactorRight γ hγ) :=
  isFiveCycle_commRightBase.conj _

/-- Explicit commutator factorization `⁅commFactorLeft γ hγ, commFactorRight γ hγ⁆ = γ` for
every 5-cycle `γ` in `S₅`. -/
theorem commutator_commFactorLeft_commFactorRight (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    ⁅commFactorLeft γ hγ, commFactorRight γ hγ⁆ = γ := by
  unfold commFactorLeft commFactorRight
  have hconj : ⁅conjFromCommTargetBase γ hγ * commLeftBase * (conjFromCommTargetBase γ hγ)⁻¹,
      conjFromCommTargetBase γ hγ * commRightBase * (conjFromCommTargetBase γ hγ)⁻¹⁆ =
      conjFromCommTargetBase γ hγ * ⁅commLeftBase, commRightBase⁆ *
        (conjFromCommTargetBase γ hγ)⁻¹ := by
    simp only [commutatorElement_def]
    group
  rw [hconj, commutator_commLeftBase_commRightBase, conjFromCommTargetBase_conj]

/-- `commFactorLeft γ hγ` is explicitly conjugate to `γ` by an even permutation in `A₅`. -/
theorem conj_commFactorLeft (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    let τ := conjFromCommTargetBase γ hγ * conjLeftToTarget⁻¹ * (conjFromCommTargetBase γ hγ)⁻¹
    τ ∈ alternatingGroup (Fin 5) ∧ τ * γ * τ⁻¹ = commFactorLeft γ hγ := by
  let ρ := conjFromCommTargetBase γ hγ
  refine ⟨?_, ?_⟩
  · have hmem : conjLeftToTarget⁻¹ ∈ alternatingGroup (Fin 5) :=
      (alternatingGroup (Fin 5)).inv_mem conjLeftToTarget_mem_alternatingGroup
    exact (alternatingGroup.normal).conj_mem _ hmem ρ
  · calc (ρ * conjLeftToTarget⁻¹ * ρ⁻¹) * γ * (ρ * conjLeftToTarget⁻¹ * ρ⁻¹)⁻¹
        = (ρ * conjLeftToTarget⁻¹ * ρ⁻¹) * (ρ * commTargetBase * ρ⁻¹) *
            (ρ * conjLeftToTarget⁻¹ * ρ⁻¹)⁻¹ := by rw [conjFromCommTargetBase_conj γ hγ]
      _ = ρ * (conjLeftToTarget⁻¹ * commTargetBase * conjLeftToTarget) * ρ⁻¹ := by group
      _ = ρ * commLeftBase * ρ⁻¹ := by rw [conjTargetToLeft_conj]
      _ = commFactorLeft γ hγ := rfl

/-- `commFactorRight γ hγ` is explicitly conjugate to `γ` by an even permutation in `A₅`. -/
theorem conj_commFactorRight (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    let τ := conjFromCommTargetBase γ hγ * (conjLeftToRight * conjLeftToTarget⁻¹) *
      (conjFromCommTargetBase γ hγ)⁻¹
    τ ∈ alternatingGroup (Fin 5) ∧ τ * γ * τ⁻¹ = commFactorRight γ hγ := by
  let ρ := conjFromCommTargetBase γ hγ
  refine ⟨?_, ?_⟩
  · have hmem : conjLeftToRight * conjLeftToTarget⁻¹ ∈ alternatingGroup (Fin 5) :=
      (alternatingGroup (Fin 5)).mul_mem conjLeftToRight_mem_alternatingGroup
        ((alternatingGroup (Fin 5)).inv_mem conjLeftToTarget_mem_alternatingGroup)
    exact (alternatingGroup.normal).conj_mem _ hmem ρ
  · calc (ρ * (conjLeftToRight * conjLeftToTarget⁻¹) * ρ⁻¹) * γ *
          (ρ * (conjLeftToRight * conjLeftToTarget⁻¹) * ρ⁻¹)⁻¹
        = (ρ * (conjLeftToRight * conjLeftToTarget⁻¹) * ρ⁻¹) * (ρ * commTargetBase * ρ⁻¹) *
            (ρ * (conjLeftToRight * conjLeftToTarget⁻¹) * ρ⁻¹)⁻¹ := by
          rw [conjFromCommTargetBase_conj γ hγ]
      _ = ρ * ((conjLeftToRight * conjLeftToTarget⁻¹) * commTargetBase *
            (conjLeftToRight * conjLeftToTarget⁻¹)⁻¹) * ρ⁻¹ := by group
      _ = ρ * commRightBase * ρ⁻¹ := by rw [conjTargetToRight_conj]
      _ = commFactorRight γ hγ := rfl

/-- Every 5-cycle in `S₅` lies in every term of the derived series of `S₅`. -/
theorem isFiveCycle_mem_derivedSeries {γ : Perm (Fin 5)} (hγ : IsFiveCycle γ) (k : ℕ) :
    γ ∈ Subgroup.derivedSeries (Perm (Fin 5)) k :=
  mem_derivedSeries_of_forall_commutator (C := {σ : Perm (Fin 5) | IsFiveCycle σ})
    (fun σ hσ => ⟨commFactorLeft σ hσ, isFiveCycle_commFactorLeft σ hσ,
      commFactorRight σ hσ, isFiveCycle_commFactorRight σ hσ,
      commutator_commFactorLeft_commFactorRight σ hσ⟩) hγ k

/-- Every 5-cycle in `A₅` lies in every term of the derived series of `A₅`. -/
theorem isFiveCycle_mem_derivedSeries_alternatingGroup {γ : alternatingGroup (Fin 5)}
    (hγ : IsFiveCycle (γ : Perm (Fin 5))) (k : ℕ) :
    γ ∈ Subgroup.derivedSeries (alternatingGroup (Fin 5)) k :=
  mem_derivedSeries_of_forall_commutator
    (C := {σ : alternatingGroup (Fin 5) | IsFiveCycle (σ : Perm (Fin 5))})
    (fun σ hσ =>
      ⟨⟨commFactorLeft (σ : Perm (Fin 5)) hσ,
          (isFiveCycle_commFactorLeft (σ : Perm (Fin 5)) hσ).mem_alternatingGroup⟩,
        isFiveCycle_commFactorLeft (σ : Perm (Fin 5)) hσ,
        ⟨commFactorRight (σ : Perm (Fin 5)) hσ,
          (isFiveCycle_commFactorRight (σ : Perm (Fin 5)) hσ).mem_alternatingGroup⟩,
        isFiveCycle_commFactorRight (σ : Perm (Fin 5)) hσ,
        Subtype.ext (by
          simpa [commutatorElement_def] using
            commutator_commFactorLeft_commFactorRight (σ : Perm (Fin 5)) hσ)⟩) hγ k

/-- The alternating group `A₅` is not solvable, witnessed directly by its 5-cycle commutators. -/
theorem not_isSolvable_alternatingGroup_fin_five : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) :=
  Group.not_isSolvable_of_mem_derivedSeries
    (g := ⟨commTargetBase, isFiveCycle_commTargetBase.mem_alternatingGroup⟩)
    (fun h => isFiveCycle_commTargetBase.ne_one (congrArg Subtype.val h))
    (isFiveCycle_mem_derivedSeries_alternatingGroup isFiveCycle_commTargetBase)

/-- The symmetric group `S₅` is not solvable, witnessed directly by its 5-cycle commutators. -/
theorem not_isSolvable_perm_fin_five : ¬ Group.IsSolvable (Perm (Fin 5)) :=
  Group.not_isSolvable_of_mem_derivedSeries isFiveCycle_commTargetBase.ne_one
    (isFiveCycle_mem_derivedSeries isFiveCycle_commTargetBase)

/-- The alternating group `A₅` is perfect: its commutator subgroup is the whole group `A₅`. -/
theorem commutator_alternatingGroup_fin_five_eq_top :
    commutator (alternatingGroup (Fin 5)) = ⊤ := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hnorm : (commutator (alternatingGroup (Fin 5))).Normal :=
    Subgroup.commutator_normal ⊤ ⊤
  rcases hnorm.eq_bot_or_eq_top with hbot | htop
  · exfalso
    have hmem : (⟨commTargetBase, isFiveCycle_commTargetBase.mem_alternatingGroup⟩ :
        alternatingGroup (Fin 5)) ∈ commutator (alternatingGroup (Fin 5)) := by
      rw [← Subgroup.derivedSeries_one]
      exact isFiveCycle_mem_derivedSeries_alternatingGroup isFiveCycle_commTargetBase 1
    rw [hbot, Subgroup.mem_bot] at hmem
    exact isFiveCycle_commTargetBase.ne_one (congrArg Subtype.val hmem)
  · exact htop

/-! ### Algebraic and state-level operations on permutation branching programs -/

/-- Conjugate every instruction of a group-valued branching program by `ρ`. -/
@[expose] def conjugateProgram {ι α G : Type*} [Group G] (ρ : G) (P : MonoidProgram ι α G) :
    MonoidProgram ι α G :=
  P.map (MulAut.conj ρ).toMonoidHom

/-- Conjugating a program preserves its length. -/
@[simp] theorem length_conjugateProgram {ι α G : Type*} [Group G] (ρ : G)
    (P : MonoidProgram ι α G) : (conjugateProgram ρ P).toList.length = P.toList.length :=
  MonoidProgram.length_map _ P

/-- Evaluating a conjugated program conjugates its output by `ρ`. -/
@[simp] theorem eval_conjugateProgram {ι α G : Type*} [Group G] (ρ : G)
    (P : MonoidProgram ι α G) (x : ι → α) :
    (conjugateProgram ρ P).eval x = ρ * P.eval x * ρ⁻¹ := by
  simp only [conjugateProgram, MonoidProgram.eval_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]

/-- Conjugating a program that `σ`-computes `f` produces a program that `(ρ * σ * ρ⁻¹)`-computes
`f`. -/
theorem computes_conjugateProgram {ι α G : Type*} [Group G] {P : MonoidProgram ι α G} {σ : G}
    {f : (ι → α) → Bool} (hP : P.Computes σ f) (ρ : G) :
    (conjugateProgram ρ P).Computes (ρ * σ * ρ⁻¹) f :=
  hP.map (MulAut.conj ρ).toMonoidHom

/-- Negate a `σ`-computing program by inverting it and left-multiplying by `σ`. -/
@[expose] def negateProgram {ι G : Type*} [Group G] [Inhabited ι] (σ : G)
    (P : MonoidProgram ι Bool G) : MonoidProgram ι Bool G :=
  MonoidProgram.mulLeft σ P.inv

/-- `negateProgram σ P` has length `max 1 P.toList.length`. -/
@[simp] theorem length_negateProgram {ι G : Type*} [Group G] [Inhabited ι] (σ : G)
    (P : MonoidProgram ι Bool G) :
    (negateProgram σ P).toList.length = max 1 P.toList.length := by
  simp only [negateProgram, MonoidProgram.length_mulLeft, MonoidProgram.length_inv]

/-- If `P` `σ`-computes `f`, then `negateProgram σ P` `σ`-computes `!f`. -/
theorem computes_negateProgram {ι G : Type*} [Group G] [Inhabited ι] {σ : G}
    {f : (ι → Bool) → Bool} {P : MonoidProgram ι Bool G} (hP : P.Computes σ f) :
    (negateProgram σ P).Computes σ fun x => !f x := by
  have hinv : P.inv.Computes σ⁻¹ f := fun x => by
    rw [MonoidProgram.eval_inv, hP x]
    cases f x <;> simp
  exact hinv.not

/-- The commutator program `P * Q * P.inv * Q.inv`. -/
@[expose] def commutatorProgram {ι α G : Type*} [Group G] (P Q : MonoidProgram ι α G) :
    MonoidProgram ι α G :=
  P * Q * P.inv * Q.inv

/-- The commutator program has length `2 * len(P) + 2 * len(Q)`. -/
@[simp] theorem length_commutatorProgram {ι α G : Type*} [Group G] (P Q : MonoidProgram ι α G) :
    (commutatorProgram P Q).toList.length = 2 * P.toList.length + 2 * Q.toList.length := by
  simp only [commutatorProgram, FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv]
  omega

/-- Evaluating `commutatorProgram P Q` produces the group commutator `⁅P.eval x, Q.eval x⁆`. -/
@[simp] theorem eval_commutatorProgram {ι α G : Type*} [Group G] (P Q : MonoidProgram ι α G)
    (x : ι → α) : (commutatorProgram P Q).eval x = ⁅P.eval x, Q.eval x⁆ := by
  simp only [commutatorProgram, MonoidProgram.eval_mul, MonoidProgram.eval_inv,
    commutatorElement_def]

/-- If `P` `α`-computes `f` and `Q` `β`-computes `g`, then `commutatorProgram P Q`
`⁅α, β⁆`-computes `f && g`. -/
theorem computes_commutatorProgram {ι α G : Type*} [Group G] {σ τ : G} {f g : (ι → α) → Bool}
    {P Q : MonoidProgram ι α G} (hP : P.Computes σ f) (hQ : Q.Computes τ g) :
    (commutatorProgram P Q).Computes ⁅σ, τ⁆ fun x => f x && g x :=
  hP.and hQ

/-- Layered state transition of a width-`w` permutation branching program on input `x` starting at
state `s : Fin w`. -/
@[expose] def runState {n w : ℕ} (P : MonoidProgram (Fin n) Bool (Perm (Fin w)))
    (x : BitString n) (s : Fin w) : Fin w :=
  (P.eval x) s

/-- State execution folds the permutation of each instruction across the program layers. -/
theorem runState_eq_foldr {n w : ℕ} (P : MonoidProgram (Fin n) Bool (Perm (Fin w)))
    (x : BitString n) (s : Fin w) :
    runState P x s = P.toList.foldr (fun I state => (I.eval x) state) s := by
  rw [runState, MonoidProgram.eval_eq_prod]
  induction P.toList with
  | nil => rfl
  | cons I l ih =>
    simp only [List.map_cons, List.prod_cons, Perm.coe_mul, Function.comp_apply, List.foldr_cons,
      ih]

/-- When a width-5 permutation branching program `γ`-computes `f` for a 5-cycle `γ`, starting from
any state `s : Fin 5` reaches `γ s` if and only if `f x = true`. -/
theorem runState_accept_iff_of_computes {n : ℕ}
    {P : MonoidProgram (Fin n) Bool (Perm (Fin 5))} {γ : Perm (Fin 5)} (hγ : IsFiveCycle γ)
    {f : BitString n → Bool} (hP : P.Computes γ f) (x : BitString n) (s : Fin 5) :
    runState P x s = γ s ↔ f x = true := by
  rw [runState, hP x]
  cases hx : f x
  · simp [Ne.symm (apply_ne_self_of_isFiveCycle hγ s)]
  · simp

/-- When a width-5 permutation branching program `γ`-computes `f` for a 5-cycle `γ`, starting from
any state `s : Fin 5` returns to `s` if and only if `f x = false`. -/
theorem runState_reject_iff_of_computes {n : ℕ}
    {P : MonoidProgram (Fin n) Bool (Perm (Fin 5))} {γ : Perm (Fin 5)} (hγ : IsFiveCycle γ)
    {f : BitString n → Bool} (hP : P.Computes γ f) (x : BitString n) (s : Fin 5) :
    runState P x s = s ↔ f x = false := by
  rw [runState, hP x]
  cases hx : f x
  · simp
  · simp [apply_ne_self_of_isFiveCycle hγ s]

/-! ### Constructive Barrington compiler for fan-in-2 Boolean formulas -/

/-- The base target 5-cycle `(0 3 2 4 1)` viewed inside `A₅`. -/
@[expose] def commTargetBaseA5 : alternatingGroup (Fin 5) :=
  ⟨commTargetBase, isFiveCycle_commTargetBase.mem_alternatingGroup⟩

/-- The base left 5-cycle `(0 1 2 3 4)` viewed inside `A₅`. -/
@[expose] def commLeftBaseA5 : alternatingGroup (Fin 5) :=
  ⟨commLeftBase, isFiveCycle_commLeftBase.mem_alternatingGroup⟩

/-- The base right 5-cycle `(0 2 4 3 1)` viewed inside `A₅`. -/
@[expose] def commRightBaseA5 : alternatingGroup (Fin 5) :=
  ⟨commRightBase, isFiveCycle_commRightBase.mem_alternatingGroup⟩

/-- Even conjugator in `A₅` sending `commTargetBaseA5` to `commLeftBaseA5`. -/
@[expose] def conjTargetToLeftA5 : alternatingGroup (Fin 5) :=
  ⟨conjLeftToTarget⁻¹, (alternatingGroup (Fin 5)).inv_mem conjLeftToTarget_mem_alternatingGroup⟩

/-- Even conjugator in `A₅` sending `commTargetBaseA5` to `commRightBaseA5`. -/
@[expose] def conjTargetToRightA5 : alternatingGroup (Fin 5) :=
  ⟨conjLeftToRight * conjLeftToTarget⁻¹,
    (alternatingGroup (Fin 5)).mul_mem conjLeftToRight_mem_alternatingGroup
      ((alternatingGroup (Fin 5)).inv_mem conjLeftToTarget_mem_alternatingGroup)⟩

private theorem conjTargetToLeftA5_conj :
    conjTargetToLeftA5 * commTargetBaseA5 * conjTargetToLeftA5⁻¹ = commLeftBaseA5 :=
  Subtype.ext (by simpa [conjTargetToLeftA5, commTargetBaseA5, commLeftBaseA5] using
    conjTargetToLeft_conj)

private theorem conjTargetToRightA5_conj :
    conjTargetToRightA5 * commTargetBaseA5 * conjTargetToRightA5⁻¹ = commRightBaseA5 :=
  Subtype.ext (by simpa [conjTargetToRightA5, commTargetBaseA5, commRightBaseA5] using
    conjTargetToRight_conj)

private theorem commutator_commLeftBaseA5_commRightBaseA5 :
    ⁅commLeftBaseA5, commRightBaseA5⁆ = commTargetBaseA5 :=
  Subtype.ext (by simpa [commLeftBaseA5, commRightBaseA5, commTargetBaseA5,
    commutatorElement_def] using commutator_commLeftBase_commRightBase)

/-- Computable Barrington compiler from fan-in-2 De Morgan formulas to programs over `A₅` that
`commTargetBaseA5`-compute the formula. -/
@[expose] def compileCanonicalAlternating {n : ℕ} [NeZero n] :
    Formula Boolean.signature n → MonoidProgram (Fin n) Bool (alternatingGroup (Fin 5))
  | .input i => FreeMonoid.of (.cond i commTargetBaseA5 1)
  | .gate (.const false) _ => 1
  | .gate (.const true) _ => FreeMonoid.of (.const 0 commTargetBaseA5)
  | .gate .not args =>
    negateProgram commTargetBaseA5 (compileCanonicalAlternating (args 0))
  | .gate .and args =>
    let P := conjugateProgram conjTargetToLeftA5 (compileCanonicalAlternating (args 0))
    let Q := conjugateProgram conjTargetToRightA5 (compileCanonicalAlternating (args 1))
    commutatorProgram P Q
  | .gate .or args =>
    let Pn := negateProgram commTargetBaseA5 (compileCanonicalAlternating (args 0))
    let Qn := negateProgram commTargetBaseA5 (compileCanonicalAlternating (args 1))
    let P := conjugateProgram conjTargetToLeftA5 Pn
    let Q := conjugateProgram conjTargetToRightA5 Qn
    negateProgram commTargetBaseA5 (commutatorProgram P Q)

/-- `compileCanonicalAlternating F` `commTargetBaseA5`-computes `F`. -/
theorem compileCanonicalAlternating_computes {n : ℕ} [NeZero n] (F : Formula Boolean.signature n) :
    (compileCanonicalAlternating F).Computes commTargetBaseA5 (F.eval Boolean.interpretation) := by
  induction F with
  | input i =>
    intro x
    cases hx : x i <;> simp [compileCanonicalAlternating, hx]
  | gate op args ih =>
    cases op with
    | const c =>
      cases c <;> intro x <;> simp [compileCanonicalAlternating, Boolean.interpretation]
    | not =>
      exact fun x => (computes_negateProgram (ih 0) x).trans (by simp [Boolean.interpretation])
    | and =>
      have hP : (conjugateProgram conjTargetToLeftA5
          (compileCanonicalAlternating (args 0))).Computes commLeftBaseA5
          ((args 0).eval Boolean.interpretation) := by
        simpa only [conjTargetToLeftA5_conj] using
          computes_conjugateProgram (ih 0) conjTargetToLeftA5
      have hQ : (conjugateProgram conjTargetToRightA5
          (compileCanonicalAlternating (args 1))).Computes commRightBaseA5
          ((args 1).eval Boolean.interpretation) := by
        simpa only [conjTargetToRightA5_conj] using
          computes_conjugateProgram (ih 1) conjTargetToRightA5
      intro x
      have hPQ := computes_commutatorProgram hP hQ x
      rw [commutator_commLeftBaseA5_commRightBaseA5] at hPQ
      exact hPQ.trans rfl
    | or =>
      have hPn := computes_negateProgram (ih 0)
      have hQn := computes_negateProgram (ih 1)
      have hP : (conjugateProgram conjTargetToLeftA5
          (negateProgram commTargetBaseA5 (compileCanonicalAlternating (args 0)))).Computes
          commLeftBaseA5 (fun x => !((args 0).eval Boolean.interpretation x)) := by
        simpa only [conjTargetToLeftA5_conj] using
          computes_conjugateProgram hPn conjTargetToLeftA5
      have hQ : (conjugateProgram conjTargetToRightA5
          (negateProgram commTargetBaseA5 (compileCanonicalAlternating (args 1)))).Computes
          commRightBaseA5 (fun x => !((args 1).eval Boolean.interpretation x)) := by
        simpa only [conjTargetToRightA5_conj] using
          computes_conjugateProgram hQn conjTargetToRightA5
      have hR := computes_commutatorProgram hP hQ
      rw [commutator_commLeftBaseA5_commRightBaseA5] at hR
      intro x
      exact (computes_negateProgram hR x).trans (by simp [Boolean.interpretation])

/-- `compileCanonicalAlternating F` has length at most `4 ^ F.depthWith Boolean.binaryCost`. -/
theorem compileCanonicalAlternating_length_le_binaryDepth {n : ℕ} [NeZero n]
    (F : Formula Boolean.signature n) :
    (compileCanonicalAlternating F).toList.length ≤ 4 ^ F.depthWith Boolean.binaryCost := by
  induction F with
  | input i => simp [compileCanonicalAlternating]
  | gate op args ih =>
    cases op with
    | const c => cases c <;> simp [compileCanonicalAlternating]
    | not =>
      have h0 := ih 0
      have hpow : 1 ≤ 4 ^ (args 0).depthWith Boolean.binaryCost :=
        Nat.one_le_pow _ _ (by decide)
      have hdepth : (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).depthWith
          Boolean.binaryCost = (args 0).depthWith Boolean.binaryCost := by
        simp [Formula.depthWith]
      rw [hdepth]
      simp only [compileCanonicalAlternating, length_negateProgram]
      omega
    | and =>
      have h0 : (compileCanonicalAlternating (args 0)).toList.length ≤
          4 ^ max ((args 0).depthWith Boolean.binaryCost)
            ((args 1).depthWith Boolean.binaryCost) :=
        (ih 0).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      have h1 : (compileCanonicalAlternating (args 1)).toList.length ≤
          4 ^ max ((args 0).depthWith Boolean.binaryCost)
            ((args 1).depthWith Boolean.binaryCost) :=
        (ih 1).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      have hdepth : (Formula.gate (σ := Boolean.signature) Boolean.Op.and args).depthWith
          Boolean.binaryCost =
          max ((args 0).depthWith Boolean.binaryCost)
            ((args 1).depthWith Boolean.binaryCost) + 1 := by
        simp [Formula.depthWith, Fin.univ_succ]
      rw [hdepth, pow_succ]
      simp only [compileCanonicalAlternating, length_commutatorProgram, length_conjugateProgram]
      omega
    | or =>
      have h0 : (compileCanonicalAlternating (args 0)).toList.length ≤
          4 ^ max ((args 0).depthWith Boolean.binaryCost)
            ((args 1).depthWith Boolean.binaryCost) :=
        (ih 0).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      have h1 : (compileCanonicalAlternating (args 1)).toList.length ≤
          4 ^ max ((args 0).depthWith Boolean.binaryCost)
            ((args 1).depthWith Boolean.binaryCost) :=
        (ih 1).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      have hpow : 1 ≤ 4 ^ max ((args 0).depthWith Boolean.binaryCost)
          ((args 1).depthWith Boolean.binaryCost) := Nat.one_le_pow _ _ (by decide)
      have hdepth : (Formula.gate (σ := Boolean.signature) Boolean.Op.or args).depthWith
          Boolean.binaryCost =
          max ((args 0).depthWith Boolean.binaryCost)
            ((args 1).depthWith Boolean.binaryCost) + 1 := by
        simp [Formula.depthWith, Fin.univ_succ]
      rw [hdepth, pow_succ]
      simp only [compileCanonicalAlternating, length_negateProgram, length_commutatorProgram,
        length_conjugateProgram]
      omega

/-- Computable Barrington compiler targeting `commTargetBase` in `S₅ = Equiv.Perm (Fin 5)`. -/
@[expose] def compileCanonical {n : ℕ} [NeZero n] (F : Formula Boolean.signature n) :
    MonoidProgram (Fin n) Bool (Perm (Fin 5)) :=
  (compileCanonicalAlternating F).map (alternatingGroup (Fin 5)).subtype

/-- Computable Barrington compiler from fan-in-2 Boolean formulas to width-5 permutation branching
programs in `S₅` targeting any specified 5-cycle `γ`. -/
@[expose] def compileFormula {n : ℕ} [NeZero n] (F : Formula Boolean.signature n)
    (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    MonoidProgram (Fin n) Bool (Perm (Fin 5)) :=
  conjugateProgram (conjFromCommTargetBase γ hγ) (compileCanonical F)

/-- `compileFormula F γ hγ` `γ`-computes the Boolean function of `F`. -/
theorem compileFormula_computes {n : ℕ} [NeZero n] (F : Formula Boolean.signature n)
    (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    (compileFormula F γ hγ).Computes γ (F.eval Boolean.interpretation) := by
  have hcan : (compileCanonical F).Computes commTargetBase (F.eval Boolean.interpretation) :=
    (compileCanonicalAlternating_computes F).map (alternatingGroup (Fin 5)).subtype
  simpa only [compileFormula, conjFromCommTargetBase_conj γ hγ] using
    computes_conjugateProgram hcan (conjFromCommTargetBase γ hγ)

/-- `compileFormula F γ hγ` has length at most `4 ^ F.depthWith Boolean.binaryCost`. -/
theorem compileFormula_length_le_binaryDepth {n : ℕ} [NeZero n] (F : Formula Boolean.signature n)
    (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    (compileFormula F γ hγ).toList.length ≤ 4 ^ F.depthWith Boolean.binaryCost := by
  simp only [compileFormula, compileCanonical, length_conjugateProgram, MonoidProgram.length_map]
  exact compileCanonicalAlternating_length_le_binaryDepth F

/-- `compileFormula F γ hγ` has length at most `4 ^ F.depth`. -/
theorem compileFormula_length_le_depth {n : ℕ} [NeZero n] (F : Formula Boolean.signature n)
    (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    (compileFormula F γ hγ).toList.length ≤ 4 ^ F.depth :=
  (compileFormula_length_le_binaryDepth F γ hγ).trans
    (Nat.pow_le_pow_right (by decide) (F.depthWith_le_depth Boolean.binaryCost_le_one))

/-- Every instruction of `compileFormula F γ hγ` selects only even permutations in `A₅`. -/
theorem compileFormula_instruction_mem_alternatingGroup {n : ℕ} [NeZero n]
    (F : Formula Boolean.signature n) (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ)
    {I : Instruction (Fin n) Bool (Perm (Fin 5))} (hI : I ∈ (compileFormula F γ hγ).toList)
    (b : Bool) : I.select b ∈ alternatingGroup (Fin 5) := by
  simp only [compileFormula, compileCanonical, conjugateProgram, MonoidProgram.map,
    FreeMonoid.toList_map, List.mem_map] at hI
  rcases hI with ⟨J, ⟨K, -, rfl⟩, rfl⟩
  simp only [Instruction.map_select, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, Subgroup.coe_subtype]
  exact alternatingGroup.normal.conj_mem _ (K.select b).2 _

/-- `compileFormula F γ hγ` decides the Boolean function of `F` with accepting set `{γ}`. -/
theorem compileFormula_decides {n : ℕ} [NeZero n] (F : Formula Boolean.signature n)
    (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    (compileFormula F γ hγ).Decides {γ} (F.eval Boolean.interpretation) :=
  (compileFormula_computes F γ hγ).decides hγ.ne_one

/-- Every evaluation of `compileFormula F γ hγ` lies in `A₅`. -/
theorem compileFormula_eval_mem_alternatingGroup {n : ℕ} [NeZero n]
    (F : Formula Boolean.signature n) (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) (x : BitString n) :
    (compileFormula F γ hγ).eval x ∈ alternatingGroup (Fin 5) := by
  rw [compileFormula_computes F γ hγ x]
  split_ifs
  · exact hγ.mem_alternatingGroup
  · exact (alternatingGroup (Fin 5)).one_mem

/-- **Barrington's theorem** for depth-`d` fan-in-2 Boolean formulas: every formula of depth at
most `d` (either under full tree depth or binary-gate depth) is simulated by an explicitly
constructed width-5 permutation branching program of length at most `4 ^ d`. -/
theorem barrington_simulation_of_depth_le {n d : ℕ} [NeZero n] (F : Formula Boolean.signature n)
    (hd : F.depth ≤ d) (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    (compileFormula F γ hγ).toList.length ≤ 4 ^ d ∧
      (compileFormula F γ hγ).Computes γ (F.eval Boolean.interpretation) :=
  ⟨(compileFormula_length_le_depth F γ hγ).trans (Nat.pow_le_pow_right (by decide) hd),
    compileFormula_computes F γ hγ⟩

/-- Sharper form of Barrington's theorem with negations and constants free (`binaryCost`). -/
theorem barrington_simulation_of_binaryDepth_le {n d : ℕ} [NeZero n]
    (F : Formula Boolean.signature n) (hd : F.depthWith Boolean.binaryCost ≤ d)
    (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    (compileFormula F γ hγ).toList.length ≤ 4 ^ d ∧
      (compileFormula F γ hγ).Computes γ (F.eval Boolean.interpretation) :=
  ⟨(compileFormula_length_le_binaryDepth F γ hγ).trans (Nat.pow_le_pow_right (by decide) hd),
    compileFormula_computes F γ hγ⟩

/-- State-level acceptance characterization for `compileFormula` from any start state
`s : Fin 5`. -/
theorem compileFormula_runState_accept_iff {n : ℕ} [NeZero n] (F : Formula Boolean.signature n)
    (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) (x : BitString n) (s : Fin 5) :
    runState (compileFormula F γ hγ) x s = γ s ↔ F.eval Boolean.interpretation x = true :=
  runState_accept_iff_of_computes hγ (compileFormula_computes F γ hγ) x s

/-- State-level rejection characterization for `compileFormula` from any start state
`s : Fin 5`. -/
theorem compileFormula_runState_reject_iff {n : ℕ} [NeZero n] (F : Formula Boolean.signature n)
    (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) (x : BitString n) (s : Fin 5) :
    runState (compileFormula F γ hγ) x s = s ↔ F.eval Boolean.interpretation x = false :=
  runState_reject_iff_of_computes hγ (compileFormula_computes F γ hγ) x s

/-- A constant-free De Morgan formula necessarily has at least one input variable. -/
theorem neZero_of_isConstantFree {n : ℕ} {F : Formula Boolean.signature n}
    (hcf : F.IsConstantFree) : NeZero n := by
  induction F with
  | input i => exact ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  | gate op args ih =>
    cases op with
    | const _ => exact False.elim hcf
    | not => exact ih 0 hcf
    | and => exact ih 0 hcf.1
    | or => exact ih 0 hcf.1

/-- Computable Barrington compiler for constant-free fan-in-2 Boolean formulas over any `n : ℕ`,
without requiring an external `[NeZero n]` hypothesis. -/
@[expose] def compileConstantFree {n : ℕ} (F : Formula Boolean.signature n)
    (hcf : F.IsConstantFree) (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    MonoidProgram (Fin n) Bool (Perm (Fin 5)) :=
  letI : NeZero n := neZero_of_isConstantFree hcf
  compileFormula F γ hγ

/-- **Barrington's theorem for constant-free formulas** (unconditional in `n`): every constant-free
fan-in-2 Boolean formula of depth at most `d` is simulated by an explicitly constructed width-5
permutation branching program of length at most `4 ^ d`. -/
theorem barrington_constantFree {n d : ℕ} (F : Formula Boolean.signature n)
    (hcf : F.IsConstantFree) (hd : F.depthWith Boolean.binaryCost ≤ d)
    (γ : Perm (Fin 5)) (hγ : IsFiveCycle γ) :
    (compileConstantFree F hcf γ hγ).toList.length ≤ 4 ^ d ∧
      (compileConstantFree F hcf γ hγ).Computes γ (F.eval Boolean.interpretation) := by
  let : NeZero n := neZero_of_isConstantFree hcf
  exact barrington_simulation_of_binaryDepth_le F hd γ hγ

/-! ### Concrete verified non-vacuity examples -/

/-- The 2-input conjunction formula `x₀ ∧ x₁`. -/
@[expose] def andTwoFormula : Formula Boolean.signature 2 :=
  (Formula.input 0).and (Formula.input 1)

/-- The 2-input disjunction formula `x₀ ∨ x₁`. -/
@[expose] def orTwoFormula : Formula Boolean.signature 2 :=
  (Formula.input 0).or (Formula.input 1)

/-- The 2-input exclusive-or formula `(x₀ ∧ ¬x₁) ∨ (¬x₀ ∧ x₁)`. -/
@[expose] def xorTwoFormula : Formula Boolean.signature 2 :=
  (Formula.input 0).xor (Formula.input 1)

/-- A 3-input majority formula `(x₀ ∧ x₁) ∨ (x₂ ∧ (x₀ ∨ x₁))` of binary-gate depth `3`. -/
@[expose] def majorityThreeFormula : Formula Boolean.signature 3 :=
  ((Formula.input 0).and (Formula.input 1)).or
    ((Formula.input 2).and ((Formula.input 0).or (Formula.input 1)))

/-- Non-vacuity witness: compiling `x₀ ∧ x₁` produces a width-5 permutation branching program of
exact length `4 = 4 ^ 1` that `commTargetBase`-computes conjunction. -/
theorem example_compile_andTwo :
    (compileFormula andTwoFormula commTargetBase isFiveCycle_commTargetBase).toList.length = 4 ∧
      (compileFormula andTwoFormula commTargetBase isFiveCycle_commTargetBase).Computes
        commTargetBase (fun x => x 0 && x 1) :=
  ⟨by decide, compileFormula_computes andTwoFormula commTargetBase isFiveCycle_commTargetBase⟩

/-- Non-vacuity witness: compiling `x₀ ∨ x₁` produces a width-5 permutation branching program of
exact length `4 = 4 ^ 1` that `commTargetBase`-computes disjunction. -/
theorem example_compile_orTwo :
    (compileFormula orTwoFormula commTargetBase isFiveCycle_commTargetBase).toList.length = 4 ∧
      (compileFormula orTwoFormula commTargetBase isFiveCycle_commTargetBase).Computes
        commTargetBase (fun x => x 0 || x 1) :=
  ⟨by decide, compileFormula_computes orTwoFormula commTargetBase isFiveCycle_commTargetBase⟩

/-- Non-vacuity witness: compiling `x₀ ⊕ x₁` produces a width-5 permutation branching program of
exact length `16 = 4 ^ 2` that `commTargetBase`-computes exclusive-or. -/
theorem example_compile_xorTwo :
    (compileFormula xorTwoFormula commTargetBase isFiveCycle_commTargetBase).toList.length = 16 ∧
      (compileFormula xorTwoFormula commTargetBase isFiveCycle_commTargetBase).Computes
        commTargetBase (fun x => x 0 ^^ x 1) := by
  refine ⟨by decide, fun x => ?_⟩
  simpa only [xorTwoFormula, Formula.eval_xor, Formula.eval_input] using
    compileFormula_computes xorTwoFormula commTargetBase isFiveCycle_commTargetBase x

/-- Non-vacuity witness: compiling 3-input majority (binary-gate depth `3`) produces a width-5
permutation branching program of length `≤ 64 = 4 ^ 3` computing 3-input majority. -/
theorem example_compile_majorityThree :
    (compileFormula majorityThreeFormula commTargetBase
        isFiveCycle_commTargetBase).toList.length ≤ 64 ∧
      (compileFormula majorityThreeFormula commTargetBase isFiveCycle_commTargetBase).Computes
        commTargetBase (fun x => (x 0 && x 1) || (x 2 && (x 0 || x 1))) := by
  have hd : majorityThreeFormula.depthWith Boolean.binaryCost ≤ 3 := by
    simp [majorityThreeFormula]
  exact barrington_simulation_of_binaryDepth_le majorityThreeFormula hd
    commTargetBase isFiveCycle_commTargetBase

/-- Non-vacuity witness for concrete state transitions of the compiled `x₀ ∧ x₁` program on `Fin 5`:
accepting input `![true, true]` moves state `0` to `commTargetBase 0 = 3`, while rejecting input
`![true, false]` fixes state `0`. -/
theorem example_runState_andTwo :
    runState (compileFormula andTwoFormula commTargetBase isFiveCycle_commTargetBase)
        ![true, true] 0 = 3 ∧
      runState (compileFormula andTwoFormula commTargetBase isFiveCycle_commTargetBase)
        ![true, false] 0 = 0 := by
  constructor
  · rw [(compileFormula_runState_accept_iff andTwoFormula commTargetBase
      isFiveCycle_commTargetBase ![true, true] 0).mpr rfl]
    decide
  · exact (compileFormula_runState_reject_iff andTwoFormula commTargetBase
      isFiveCycle_commTargetBase ![true, false] 0).mpr rfl

/-- Non-vacuity witness for the computable commutator factorization on a non-base 5-cycle
`γ = (0 4 3 2 1)`: `commFactorLeft` and `commFactorRight` are conjugate 5-cycles whose commutator
equals `γ`. -/
theorem example_nonbase_fiveCycle_commutator :
    let γ : Perm (Fin 5) := ([0, 4, 3, 2, 1] : List (Fin 5)).formPerm
    let hγ : IsFiveCycle γ := isFiveCycle_formPerm (by decide) rfl
    IsFiveCycle (commFactorLeft γ hγ) ∧ IsFiveCycle (commFactorRight γ hγ) ∧
      ⁅commFactorLeft γ hγ, commFactorRight γ hγ⁆ = γ :=
  let γ : Perm (Fin 5) := ([0, 4, 3, 2, 1] : List (Fin 5)).formPerm
  let hγ : IsFiveCycle γ := isFiveCycle_formPerm (by decide) rfl
  ⟨isFiveCycle_commFactorLeft γ hγ, isFiveCycle_commFactorRight γ hγ,
    commutator_commFactorLeft_commFactorRight γ hγ⟩

end Cslib.Logic.BoundedArithmetic
