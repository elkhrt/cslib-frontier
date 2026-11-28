/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.AssignmentTester
public import CslibFrontier.Computability.PCP.GenericComposition
public import CslibFrontier.Computability.PCP.LocalTest.Repetition
public import CslibFrontier.Foundations.Data.Code.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistically Checkable Proofs of Proximity and Robust Composition

This module formalizes **Probabilistically Checkable Proofs of Proximity (PCPPs)** with respect to
relative Hamming distance, **robust soundness** (expected distance of local views from accepting
transcripts), **Locally Testable Codes (LTCs)**, **robust outer–inner PCPP composition**, and
**code-encoded robustification** of local tests and constraint graphs.

All verifiers are represented directly via `Cslib.PCP.LocalTest` so that the library's existing
combinators (`LocalTest.map`, `LocalTest.mix`, `LocalTest.and`, `LocalTest.repeatAll`, and
`LocalTest.toConstraintGraph`) compose without adapter layers.

## Main definitions

* `Cslib.PCP.relHammingDist`, `Cslib.PCP.relDistToSet`, `Cslib.PCP.IsFar`,
  `Cslib.PCP.IsRelMinDist`: relative Hamming distance, distance to a set of words, proximity, and
  minimum relative distance of a code.
* `Cslib.PCP.LocalTest.view`, `Cslib.PCP.LocalTest.acceptSet`, `Cslib.PCP.LocalTest.localDist`,
  `Cslib.PCP.LocalTest.expectedLocalDist`: local query views, accepting transcript sets, and
  expected local view distance (robustness).
* `Cslib.PCP.PCPPVerifier`, `Cslib.PCP.IsPCPP`, `Cslib.PCP.IsRobustPCPP`,
  `Cslib.PCP.IsThresholdRobustPCPP`, `Cslib.PCP.IsLinearPCPP`, `Cslib.PCP.IsLinearRobustPCPP`,
  `Cslib.PCP.IsPromisePCPP`, `Cslib.PCP.IsPromiseRobustPCPP`: PCPP interfaces at standard,
  expected-robust, threshold-robust, linear, and promise soundness levels.
* `Cslib.PCP.IsLTC`, `Cslib.PCP.IsStrongLTC`, `Cslib.PCP.IsRobustLTC`,
  `Cslib.PCP.IsStrongRobustLTC`: locally testable code interfaces and their zero-proof PCPP bridge
  `Cslib.PCP.LocalTest.toPCPPVerifier`.
* `Cslib.PCP.composePos`, `Cslib.PCP.composePCPP`, `Cslib.PCP.composeProof`: outer–inner PCPP
  composition redirecting inner input queries through the outer verifier's local view.
* `Cslib.PCP.nearestDecode`, `Cslib.PCP.encodeLocalTest`,
  `Cslib.PCP.ConstraintGraph.encodedTest`: code-encoded robustification of local tests and
  constraint graphs.
* `Cslib.PCP.encodedConstraintLang`, `Cslib.PCP.ConstraintGraph.composedHadamardPCPP`: concrete
  Hadamard PCPP language and end-to-end composed 17-query robust verifier for constraint graphs.

## Main results

* `Cslib.PCP.LocalTest.expectedLocalDist_le_one_sub_acceptProb`,
  `Cslib.PCP.LocalTest.one_sub_acceptProb_div_card_le_expectedLocalDist`: robustness–rejection
  sandwich between expected local distance and rejection probability.
* `Cslib.PCP.LocalTest.mul_dens_localDist_le_expectedLocalDist`,
  `Cslib.PCP.LocalTest.sub_div_one_sub_le_dens_localDist`: Markov equivalence between expected
  robustness and threshold robustness.
* `Cslib.PCP.LocalTest.expectedLocalDist_le_unsatFrac`: expected local distance lower-bounds the
  constraint-graph unsatisfiability fraction with zero query-count loss.
* `Cslib.PCP.IsStrongLTC.existsUnique_relHammingDist_lt`: unique decoding from strong local
  testability and minimum relative distance.
* `Cslib.PCP.IsLTC.and_promisePCPP`, `Cslib.PCP.IsRobustLTC.and_promiseRobustPCPP`,
  `Cslib.PCP.IsRobustLTC.mix_promiseRobustPCPP`: combining an LTC with a promise PCPP yields a
  full PCPP (standard and robust).
* `Cslib.PCP.composePCPP_isPCPP_of_thresholdRobust`,
  `Cslib.PCP.composePCPP_isRobustPCPP_of_thresholdRobust`,
  `Cslib.PCP.composePCPP_isPCPP`, `Cslib.PCP.composePCPP_isRobustPCPP`,
  `Cslib.PCP.composePCPP_isLinearPCPP_of_linearRobust_linear`,
  `Cslib.PCP.composePCPP_isLinearRobustPCPP`: robust outer–inner PCPP composition theorems.
* `Cslib.PCP.mul_one_sub_acceptProb_le_expectedLocalDist_encodeLocalTest`,
  `Cslib.PCP.ConstraintGraph.mul_unsatVal_le_expectedLocalDist_encodedTest`: error-correcting
  encoding turns any local test or constraint graph into a robustly sound verifier.
* `Cslib.PCP.isStrongLTC_blrTest`, `Cslib.PCP.isStrongRobustLTC_blrTest`,
  `Cslib.PCP.isLinearPCPP_hadamardTester`, `Cslib.PCP.isLinearRobustPCPP_hadamardTester`,
  `Cslib.PCP.ConstraintGraph.isPCPP_composedHadamardPCPP`,
  `Cslib.PCP.ConstraintGraph.isRobustPCPP_composedHadamardPCPP`: concrete Hadamard LTC, 17-query
  robust PCPP, and end-to-end composed robust constraint-graph verifier instantiations, plus
  concrete satisfiable and unsatisfiable finite graph witnesses.
-/

@[expose] public section

namespace Cslib.PCP

open Finset
open scoped BigOperators

/-! ### Relative Hamming distance, distance to a set, and minimum relative distance -/

section RelativeDistance

variable {ι ι₁ ι₂ κ Γ : Type*}

/-- The **relative Hamming distance** between two words `x, y : ι → Γ` over a finite index type `ι`:
the fraction of coordinates where `x` and `y` disagree. -/
noncomputable def relHammingDist [Fintype ι] [DecidableEq Γ] (x y : ι → Γ) : ℝ :=
  (hammingDist x y : ℝ) / Fintype.card ι

section Basic

variable [Fintype ι] [DecidableEq Γ]

theorem relHammingDist_nonneg (x y : ι → Γ) : 0 ≤ relHammingDist x y := by
  unfold relHammingDist
  positivity

theorem relHammingDist_le_one (x y : ι → Γ) : relHammingDist x y ≤ 1 := by
  unfold relHammingDist
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast hammingDist_le_card_fintype (x := x) (y := y)

@[simp]
theorem relHammingDist_self (x : ι → Γ) : relHammingDist x x = 0 := by
  simp [relHammingDist]

theorem relHammingDist_comm (x y : ι → Γ) : relHammingDist x y = relHammingDist y x := by
  rw [relHammingDist, relHammingDist, hammingDist_comm]

theorem relHammingDist_triangle (x y z : ι → Γ) :
    relHammingDist x z ≤ relHammingDist x y + relHammingDist y z := by
  unfold relHammingDist
  rw [← add_div]
  gcongr
  exact_mod_cast hammingDist_triangle x y z

theorem relHammingDist_eq_zero_iff (x y : ι → Γ) : relHammingDist x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ relHammingDist_self x⟩
  rcases isEmpty_or_nonempty ι with hE | hNE
  · exact funext fun i => hE.elim i
  · have hpos : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [relHammingDist, div_eq_zero_iff] at h
    have h0 : hammingDist x y = 0 := Nat.cast_eq_zero.mp (h.resolve_right hpos)
    exact hammingDist_eq_zero.mp h0

theorem relHammingDist_eq_expect (x y : ι → Γ) :
    relHammingDist x y = 𝔼 i : ι, if x i ≠ y i then (1 : ℝ) else 0 :=
  hammingDist_div_eq_expect x y

theorem inv_card_le_relHammingDist_of_ne {x y : ι → Γ} (hxy : x ≠ y) :
    (1 : ℝ) / Fintype.card ι ≤ relHammingDist x y := by
  have hpos : 1 ≤ hammingDist x y := Nat.one_le_iff_ne_zero.mpr (mt hammingDist_eq_zero.mp hxy)
  unfold relHammingDist
  gcongr
  exact_mod_cast hpos

end Basic

/-- The relative Hamming distance on a product index type `κ × ι` is the uniform average over `κ`
of the relative Hamming distances on the blocks indexed by `ι`. -/
theorem relHammingDist_prod [Fintype κ] [Fintype ι] [DecidableEq Γ] (x y : κ × ι → Γ) :
    relHammingDist x y = 𝔼 k : κ, relHammingDist (fun i => x (k, i)) (fun i => y (k, i)) := by
  rw [relHammingDist_eq_expect, Fintype.expect_prod_type]
  exact expect_congr rfl fun k _ => (relHammingDist_eq_expect _ _).symm

/-- On a disjoint union `ι₁ ⊕ ι₂`, the Hamming distance splits additively across the two parts. -/
theorem hammingDist_sum [Fintype ι₁] [Fintype ι₂] [DecidableEq Γ] (x y : ι₁ ⊕ ι₂ → Γ) :
    hammingDist x y = hammingDist (x ∘ Sum.inl) (y ∘ Sum.inl) +
      hammingDist (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  simp only [hammingDist, card_filter, Fintype.sum_sum_type, Function.comp_apply]

/-- On a disjoint union `ι₁ ⊕ ι₂`, the relative Hamming distance is the cardinality-weighted average
of the relative Hamming distances on the two parts. -/
theorem relHammingDist_sum [Fintype ι₁] [Fintype ι₂] [DecidableEq Γ] (x y : ι₁ ⊕ ι₂ → Γ) :
    relHammingDist x y =
      ((Fintype.card ι₁ : ℝ) / Fintype.card (ι₁ ⊕ ι₂)) *
        relHammingDist (x ∘ Sum.inl) (y ∘ Sum.inl) +
      ((Fintype.card ι₂ : ℝ) / Fintype.card (ι₁ ⊕ ι₂)) *
        relHammingDist (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  unfold relHammingDist
  rw [hammingDist_sum, Nat.cast_add, add_div]
  congr 1
  · rcases Nat.eq_zero_or_pos (Fintype.card ι₁) with h0 | hpos
    · have hhd : hammingDist (x ∘ Sum.inl) (y ∘ Sum.inl) = 0 :=
        Nat.le_zero.mp (h0 ▸ hammingDist_le_card_fintype)
      simp [h0, hhd]
    · have hne : (Fintype.card ι₁ : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp [hne]
  · rcases Nat.eq_zero_or_pos (Fintype.card ι₂) with h0 | hpos
    · have hhd : hammingDist (x ∘ Sum.inr) (y ∘ Sum.inr) = 0 :=
        Nat.le_zero.mp (h0 ▸ hammingDist_le_card_fintype)
      simp [h0, hhd]
    · have hne : (Fintype.card ι₂ : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp [hne]

section SetDistance

variable [Fintype ι] [DecidableEq Γ]

open Classical in
/-- The **relative Hamming distance of a word `x` to a set `S`**: the minimum of
`relHammingDist x y` over `y ∈ S` when `S` is nonempty, and `1` when `S` is empty. -/
noncomputable def relDistToSet (S : Set (ι → Γ)) (x : ι → Γ) : ℝ :=
  if S.Nonempty then
    ((sInf {d : ℕ | ∃ y ∈ S, hammingDist x y = d} : ℕ) : ℝ) / Fintype.card ι
  else 1

@[simp]
theorem relDistToSet_empty (x : ι → Γ) : relDistToSet (∅ : Set (ι → Γ)) x = 1 := by
  simp [relDistToSet]

/-- When `S` is nonempty, the minimum relative distance to `S` is attained by some element of `S`.
-/
theorem exists_relDistToSet_eq {S : Set (ι → Γ)} (hS : S.Nonempty) (x : ι → Γ) :
    ∃ y ∈ S, relDistToSet S x = relHammingDist x y := by
  obtain ⟨y₀, hy₀⟩ := hS
  have hne : {d : ℕ | ∃ y ∈ S, hammingDist x y = d}.Nonempty := ⟨hammingDist x y₀, y₀, hy₀, rfl⟩
  obtain ⟨y, hy, hdy⟩ := Nat.sInf_mem hne
  refine ⟨y, hy, ?_⟩
  simp only [relDistToSet, Set.Nonempty, ite_true, show ∃ z, z ∈ S from ⟨y₀, hy₀⟩, relHammingDist]
  rw [hdy]

theorem relDistToSet_nonneg (S : Set (ι → Γ)) (x : ι → Γ) : 0 ≤ relDistToSet S x := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · obtain ⟨y, _, hy⟩ := exists_relDistToSet_eq hS x
    rw [hy]
    exact relHammingDist_nonneg x y

theorem relDistToSet_le_one (S : Set (ι → Γ)) (x : ι → Γ) : relDistToSet S x ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · obtain ⟨y, _, hy⟩ := exists_relDistToSet_eq hS x
    rw [hy]
    exact relHammingDist_le_one x y

theorem relDistToSet_le_relHammingDist {S : Set (ι → Γ)} {x y : ι → Γ} (hy : y ∈ S) :
    relDistToSet S x ≤ relHammingDist x y := by
  have hS : S.Nonempty := ⟨y, hy⟩
  simp only [relDistToSet, hS, ite_true, relHammingDist]
  gcongr
  exact_mod_cast Nat.sInf_le (s := {d : ℕ | ∃ z ∈ S, hammingDist x z = d}) ⟨y, hy, rfl⟩

theorem relDistToSet_eq_zero_of_mem {S : Set (ι → Γ)} {x : ι → Γ} (hx : x ∈ S) :
    relDistToSet S x = 0 :=
  le_antisymm ((relDistToSet_le_relHammingDist hx).trans_eq (relHammingDist_self x))
    (relDistToSet_nonneg S x)

theorem relDistToSet_eq_zero_iff (S : Set (ι → Γ)) (x : ι → Γ) :
    relDistToSet S x = 0 ↔ x ∈ S := by
  refine ⟨fun h => ?_, relDistToSet_eq_zero_of_mem⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp at h
  · obtain ⟨y, hy, hxy⟩ := exists_relDistToSet_eq hS x
    rw [hxy, relHammingDist_eq_zero_iff] at h
    rwa [h]

theorem inv_card_le_relDistToSet_of_not_mem [Nonempty ι] {S : Set (ι → Γ)} {x : ι → Γ}
    (hx : x ∉ S) : (1 : ℝ) / Fintype.card ι ≤ relDistToSet S x := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [relDistToSet_empty, div_le_one (by exact_mod_cast Fintype.card_pos)]
    exact_mod_cast Fintype.card_pos (α := ι)
  · obtain ⟨y, hy, hxy⟩ := exists_relDistToSet_eq hS x
    rw [hxy]
    exact inv_card_le_relHammingDist_of_ne fun heq => hx (heq ▸ hy)

theorem relDistToSet_anti {S₁ S₂ : Set (ι → Γ)} (h : S₁ ⊆ S₂) (x : ι → Γ) :
    relDistToSet S₂ x ≤ relDistToSet S₁ x := by
  rcases S₁.eq_empty_or_nonempty with rfl | hS₁
  · rw [relDistToSet_empty]
    exact relDistToSet_le_one S₂ x
  · obtain ⟨y, hy, hxy⟩ := exists_relDistToSet_eq hS₁ x
    rw [hxy]
    exact relDistToSet_le_relHammingDist (h hy)

theorem relDistToSet_triangle (S : Set (ι → Γ)) (x y : ι → Γ) :
    relDistToSet S x ≤ relHammingDist x y + relDistToSet S y := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [relHammingDist_nonneg]
  · obtain ⟨z, hz, hyz⟩ := exists_relDistToSet_eq hS y
    rw [hyz]
    exact (relDistToSet_le_relHammingDist hz).trans (relHammingDist_triangle x y z)

/-- A word `x` is **`δ`-far** from a set `S` when every word in `S` is at relative Hamming distance
at least `δ` from `x`. -/
def IsFar (S : Set (ι → Γ)) (δ : ℝ) (x : ι → Γ) : Prop :=
  ∀ y ∈ S, δ ≤ relHammingDist x y

theorem IsFar.mono_radius {S : Set (ι → Γ)} {δ δ' : ℝ} {x : ι → Γ} (hδ : δ' ≤ δ)
    (h : IsFar S δ x) : IsFar S δ' x :=
  fun y hy => hδ.trans (h y hy)

theorem IsFar.anti_set {S S' : Set (ι → Γ)} {δ : ℝ} {x : ι → Γ} (hsub : S' ⊆ S)
    (h : IsFar S δ x) : IsFar S' δ x :=
  fun y hy => h y (hsub hy)

theorem le_relDistToSet_of_isFar {S : Set (ι → Γ)} {δ : ℝ} {x : ι → Γ}
    (hfar : IsFar S δ x) (hδ : δ ≤ 1) : δ ≤ relDistToSet S x := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hδ
  · obtain ⟨y, hy, hxy⟩ := exists_relDistToSet_eq hS x
    rw [hxy]
    exact hfar y hy

theorem isFar_of_le_relDistToSet {S : Set (ι → Γ)} {δ : ℝ} {x : ι → Γ}
    (h : δ ≤ relDistToSet S x) : IsFar S δ x :=
  fun _ hy => h.trans (relDistToSet_le_relHammingDist hy)

theorem isFar_iff_le_relDistToSet {S : Set (ι → Γ)} {δ : ℝ} {x : ι → Γ} (hδ : δ ≤ 1) :
    IsFar S δ x ↔ δ ≤ relDistToSet S x :=
  ⟨fun h => le_relDistToSet_of_isFar h hδ, isFar_of_le_relDistToSet⟩

/-- A code `C : Set (ι → Γ)` has **relative minimum distance at least `Δ`** when distinct codewords
differ on at least a `Δ` fraction of coordinates. -/
def IsRelMinDist (C : Set (ι → Γ)) (Δ : ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Δ ≤ relHammingDist x y

/-- **Unique decoding below half the relative minimum distance**: at most one codeword of `C` lies
strictly within relative distance `Δ / 2` of any received word `w`. -/
theorem IsRelMinDist.unique_decode {C : Set (ι → Γ)} {Δ : ℝ} (hC : IsRelMinDist C Δ)
    {w x y : ι → Γ} (hx : x ∈ C) (hy : y ∈ C)
    (hdx : relHammingDist w x < Δ / 2) (hdy : relHammingDist w y < Δ / 2) : x = y := by
  by_contra hxy
  have hΔ := hC x hx y hy hxy
  have htri := relHammingDist_triangle x w y
  rw [relHammingDist_comm x w] at htri
  linarith

/-- A lower bound `d ≤ Cslib.Code.minDist C` yields relative minimum distance `d / |ι|`. -/
theorem isRelMinDist_of_le_minDist {C : Set (ι → Γ)} {d : ℕ}
    (hd : (d : ℕ∞) ≤ Cslib.Code.minDist C) :
    IsRelMinDist C ((d : ℝ) / Fintype.card ι) := by
  intro x hx y hy hxy
  have hle : d ≤ hammingDist x y := by
    exact_mod_cast (Cslib.Code.le_minDist_iff.mp hd) x hx y hy hxy
  unfold relHammingDist
  gcongr

/-- Over a nonempty coordinate type, relative minimum distance `d / |ι|` implies
`d ≤ Cslib.Code.minDist C`. -/
theorem le_minDist_of_isRelMinDist [Nonempty ι] {C : Set (ι → Γ)} {d : ℕ}
    (h : IsRelMinDist C ((d : ℝ) / Fintype.card ι)) :
    (d : ℕ∞) ≤ Cslib.Code.minDist C := by
  rw [Cslib.Code.le_minDist_iff]
  intro x hx y hy hxy
  have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hle := h x hx y hy hxy
  rw [relHammingDist, div_le_div_iff_of_pos_right hpos] at hle
  exact_mod_cast hle

end SetDistance

/-- Distance to a product of block sets is bounded below by the average of block distances. -/
theorem expect_relDistToSet_le_relDistToSet_pi [Fintype κ] [Fintype ι] [DecidableEq Γ]
    (S : κ → Set (ι → Γ)) (x : κ × ι → Γ) :
    𝔼 k : κ, relDistToSet (S k) (fun i => x (k, i)) ≤
      relDistToSet {y : κ × ι → Γ | ∀ k, (fun i => y (k, i)) ∈ S k} x := by
  set P : Set (κ × ι → Γ) := {y | ∀ k, (fun i => y (k, i)) ∈ S k}
  rcases P.eq_empty_or_nonempty with hP | hP
  · rw [hP, relDistToSet_empty]
    rcases isEmpty_or_nonempty κ with hE | hNE
    · simp
    · exact expect_le univ_nonempty fun k _ => relDistToSet_le_one (S k) _
  · obtain ⟨y, hy, hxy⟩ := exists_relDistToSet_eq hP x
    rw [hxy, relHammingDist_prod]
    exact expect_le_expect fun k _ => relDistToSet_le_relHammingDist (hy k)

/-- When every block set `S k` is nonempty, the relative distance to the block product equals the
average of the block distances. -/
theorem relDistToSet_pi_eq_expect [Fintype κ] [Fintype ι] [DecidableEq Γ]
    (S : κ → Set (ι → Γ)) (hS : ∀ k, (S k).Nonempty) (x : κ × ι → Γ) :
    relDistToSet {y : κ × ι → Γ | ∀ k, (fun i => y (k, i)) ∈ S k} x =
      𝔼 k : κ, relDistToSet (S k) (fun i => x (k, i)) := by
  refine le_antisymm ?_ (expect_relDistToSet_le_relDistToSet_pi S x)
  choose y hy hdy using fun k => exists_relDistToSet_eq (hS k) (fun i => x (k, i))
  have hmem : (fun p : κ × ι => y p.1 p.2) ∈ {z : κ × ι → Γ | ∀ k, (fun i => z (k, i)) ∈ S k} :=
    fun k => hy k
  calc relDistToSet {z : κ × ι → Γ | ∀ k, (fun i => z (k, i)) ∈ S k} x
      ≤ relHammingDist x (fun p : κ × ι => y p.1 p.2) := relDistToSet_le_relHammingDist hmem
    _ = 𝔼 k : κ, relHammingDist (fun i => x (k, i)) (y k) := relHammingDist_prod _ _
    _ = 𝔼 k : κ, relDistToSet (S k) (fun i => x (k, i)) :=
        expect_congr rfl fun k _ => (hdy k).symm

/-- Distance to a disjoint-union product set is bounded below by the cardinality-weighted average
of the two component distances. -/
theorem weighted_relDistToSet_le_relDistToSet_sum [Fintype ι₁] [Fintype ι₂] [DecidableEq Γ]
    (S₁ : Set (ι₁ → Γ)) (S₂ : Set (ι₂ → Γ)) (x : ι₁ ⊕ ι₂ → Γ) :
    ((Fintype.card ι₁ : ℝ) / Fintype.card (ι₁ ⊕ ι₂)) * relDistToSet S₁ (x ∘ Sum.inl) +
      ((Fintype.card ι₂ : ℝ) / Fintype.card (ι₁ ⊕ ι₂)) * relDistToSet S₂ (x ∘ Sum.inr) ≤
      relDistToSet {y : ι₁ ⊕ ι₂ → Γ | y ∘ Sum.inl ∈ S₁ ∧ y ∘ Sum.inr ∈ S₂} x := by
  set P : Set (ι₁ ⊕ ι₂ → Γ) := {y | y ∘ Sum.inl ∈ S₁ ∧ y ∘ Sum.inr ∈ S₂}
  rcases P.eq_empty_or_nonempty with hP | hP
  · rw [hP, relDistToSet_empty]
    have h1 : ((Fintype.card ι₁ : ℝ) / Fintype.card (ι₁ ⊕ ι₂)) * relDistToSet S₁ (x ∘ Sum.inl) ≤
        (Fintype.card ι₁ : ℝ) / Fintype.card (ι₁ ⊕ ι₂) :=
      mul_le_of_le_one_right (by positivity) (relDistToSet_le_one _ _)
    have h2 : ((Fintype.card ι₂ : ℝ) / Fintype.card (ι₁ ⊕ ι₂)) * relDistToSet S₂ (x ∘ Sum.inr) ≤
        (Fintype.card ι₂ : ℝ) / Fintype.card (ι₁ ⊕ ι₂) :=
      mul_le_of_le_one_right (by positivity) (relDistToSet_le_one _ _)
    have hsum : (Fintype.card ι₁ : ℝ) / Fintype.card (ι₁ ⊕ ι₂) +
        (Fintype.card ι₂ : ℝ) / Fintype.card (ι₁ ⊕ ι₂) ≤ 1 := by
      rw [← add_div, Fintype.card_sum, Nat.cast_add]
      rcases Nat.eq_zero_or_pos (Fintype.card ι₁ + Fintype.card ι₂) with h0 | hpos
      · have h10 : Fintype.card ι₁ = 0 := by omega
        have h20 : Fintype.card ι₂ = 0 := by omega
        simp [h10, h20]
      · rw [div_self (by exact_mod_cast hpos.ne')]
    linarith
  · obtain ⟨y, hy, hxy⟩ := exists_relDistToSet_eq hP x
    rw [hxy, relHammingDist_sum]
    gcongr
    · exact relDistToSet_le_relHammingDist hy.1
    · exact relDistToSet_le_relHammingDist hy.2

/-- When both component sets are nonempty, the distance to a disjoint-union product set equals the
cardinality-weighted average of the two component distances. -/
theorem relDistToSet_sum_eq [Fintype ι₁] [Fintype ι₂] [DecidableEq Γ]
    {S₁ : Set (ι₁ → Γ)} {S₂ : Set (ι₂ → Γ)} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (x : ι₁ ⊕ ι₂ → Γ) :
    relDistToSet {y : ι₁ ⊕ ι₂ → Γ | y ∘ Sum.inl ∈ S₁ ∧ y ∘ Sum.inr ∈ S₂} x =
      ((Fintype.card ι₁ : ℝ) / Fintype.card (ι₁ ⊕ ι₂)) * relDistToSet S₁ (x ∘ Sum.inl) +
      ((Fintype.card ι₂ : ℝ) / Fintype.card (ι₁ ⊕ ι₂)) * relDistToSet S₂ (x ∘ Sum.inr) := by
  refine le_antisymm ?_ (weighted_relDistToSet_le_relDistToSet_sum S₁ S₂ x)
  obtain ⟨y₁, hy₁, hd₁⟩ := exists_relDistToSet_eq h₁ (x ∘ Sum.inl)
  obtain ⟨y₂, hy₂, hd₂⟩ := exists_relDistToSet_eq h₂ (x ∘ Sum.inr)
  have hmem : Sum.elim y₁ y₂ ∈ {y : ι₁ ⊕ ι₂ → Γ | y ∘ Sum.inl ∈ S₁ ∧ y ∘ Sum.inr ∈ S₂} :=
    ⟨hy₁, hy₂⟩
  calc relDistToSet {y : ι₁ ⊕ ι₂ → Γ | y ∘ Sum.inl ∈ S₁ ∧ y ∘ Sum.inr ∈ S₂} x
      ≤ relHammingDist x (Sum.elim y₁ y₂) := relDistToSet_le_relHammingDist hmem
    _ = ((Fintype.card ι₁ : ℝ) / Fintype.card (ι₁ ⊕ ι₂)) *
          relHammingDist (x ∘ Sum.inl) y₁ +
        ((Fintype.card ι₂ : ℝ) / Fintype.card (ι₁ ⊕ ι₂)) *
          relHammingDist (x ∘ Sum.inr) y₂ := by
          simpa [Sum.elim_comp_inl, Sum.elim_comp_inr] using relHammingDist_sum x (Sum.elim y₁ y₂)
    _ = _ := by rw [hd₁, hd₂]

end RelativeDistance

/-! ### Local views, local distance, and expected robustness of `LocalTest` -/

namespace LocalTest

variable {P P' R R' Q Q' Γ E : Type*} (T : LocalTest P R Q Γ)

/-- The **local view** read by `T` from the proof `π` on random string `r`. -/
def view (π : P → Γ) (r : R) : Q → Γ :=
  fun q => π (T.query r q)

/-- The set of **accepting local transcripts** of `T` on random string `r`. -/
def acceptSet (r : R) : Set (Q → Γ) :=
  {a | T.Accepts r a}

theorem passes_iff_view_mem_acceptSet (π : P → Γ) (r : R) :
    T.Passes π r ↔ T.view π r ∈ T.acceptSet r :=
  Iff.rfl

/-- The **local view distance** of `π` under `T` on random string `r`: the relative Hamming
distance of the view `T.view π r` to the set of accepting transcripts `T.acceptSet r`. -/
noncomputable def localDist [Fintype Q] [DecidableEq Γ] (π : P → Γ) (r : R) : ℝ :=
  relDistToSet (T.acceptSet r) (T.view π r)

/-- The **expected local view distance** (robustness) of `T` on `π`: the uniform expectation over
random strings `r : R` of `T.localDist π r`. -/
noncomputable def expectedLocalDist [Fintype R] [Fintype Q] [DecidableEq Γ] (π : P → Γ) : ℝ :=
  𝔼 r : R, T.localDist π r

section RobustnessBasics

variable [Fintype Q] [DecidableEq Γ]

theorem localDist_nonneg (π : P → Γ) (r : R) : 0 ≤ T.localDist π r :=
  relDistToSet_nonneg _ _

theorem localDist_le_one (π : P → Γ) (r : R) : T.localDist π r ≤ 1 :=
  relDistToSet_le_one _ _

theorem localDist_eq_zero_iff (π : P → Γ) (r : R) : T.localDist π r = 0 ↔ T.Passes π r :=
  relDistToSet_eq_zero_iff _ _

theorem inv_card_le_localDist_of_not_passes [Nonempty Q] {π : P → Γ} {r : R}
    (h : ¬ T.Passes π r) : (1 : ℝ) / Fintype.card Q ≤ T.localDist π r :=
  inv_card_le_relDistToSet_of_not_mem h

variable [Fintype R]

theorem expectedLocalDist_nonneg (π : P → Γ) : 0 ≤ T.expectedLocalDist π :=
  expect_nonneg fun r _ => T.localDist_nonneg π r

theorem expectedLocalDist_le_one [Nonempty R] (π : P → Γ) : T.expectedLocalDist π ≤ 1 :=
  expect_le univ_nonempty fun r _ => T.localDist_le_one π r

/-- **Upper half of the robustness–rejection sandwich**: expected local distance never exceeds
rejection probability. -/
theorem expectedLocalDist_le_one_sub_acceptProb [Nonempty R] (π : P → Γ) :
    T.expectedLocalDist π ≤ 1 - T.acceptProb π := by
  classical
  rw [expectedLocalDist, acceptProb]
  conv_rhs => arg 1; rw [← Fintype.expect_const (ι := R) (1 : ℝ)]
  rw [← expect_sub_distrib]
  refine expect_le_expect fun r _ => ?_
  by_cases hr : T.Passes π r
  · simp only [hr, ite_true, sub_self, (T.localDist_eq_zero_iff π r).mpr hr, le_refl]
  · simp only [hr, ite_false, sub_zero]
    exact T.localDist_le_one π r

/-- **Lower half of the robustness–rejection sandwich**: expected local distance is at least
rejection probability divided by the number of queries. -/
theorem one_sub_acceptProb_div_card_le_expectedLocalDist [Nonempty R] [Nonempty Q] (π : P → Γ) :
    (1 - T.acceptProb π) / Fintype.card Q ≤ T.expectedLocalDist π := by
  classical
  rw [expectedLocalDist, acceptProb]
  conv_lhs =>
    arg 1; arg 1; rw [← Fintype.expect_const (ι := R) (1 : ℝ)]
  rw [← expect_sub_distrib, div_eq_inv_mul, mul_expect]
  refine expect_le_expect fun r _ => ?_
  by_cases hr : T.Passes π r
  · simp only [hr, ite_true, sub_self, mul_zero]
    exact T.localDist_nonneg π r
  · simp only [hr, ite_false, sub_zero, mul_one, ← one_div]
    exact T.inv_card_le_localDist_of_not_passes hr

/-- Expected local distance vanishes iff the test passes on every random string. -/
theorem expectedLocalDist_eq_zero_iff [Nonempty R] [Nonempty Q] (π : P → Γ) :
    T.expectedLocalDist π = 0 ↔ ∀ r, T.Passes π r := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hle := T.one_sub_acceptProb_div_card_le_expectedLocalDist π
    rw [h] at hle
    have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
    have h1 : 1 ≤ T.acceptProb π := by
      have hsub : 1 - T.acceptProb π ≤ 0 := by simpa using (div_le_iff₀ hQ).mp hle
      linarith
    exact (T.acceptProb_eq_one_iff).mp (le_antisymm (T.acceptProb_le_one π) h1)
  · rw [expectedLocalDist]
    exact (expect_congr rfl fun r _ => (T.localDist_eq_zero_iff π r).mpr (h r)).trans
      (Finset.expect_const_zero univ)

open Classical in
/-- **Markov lower bound**: threshold robustness `(θ, s)` implies expected robustness `θ * s`. -/
theorem mul_dens_localDist_le_expectedLocalDist (θ : ℝ) (π : P → Γ) :
    θ * (dens {r : R | θ ≤ T.localDist π r} : ℝ) ≤ T.expectedLocalDist π := by
  rw [← Fintype.expect_boole, mul_expect, expectedLocalDist]
  refine expect_le_expect fun r _ => ?_
  split_ifs with hr
  · simpa only [mul_one] using hr
  · simpa only [mul_zero] using T.localDist_nonneg π r

open Classical in
/-- **Reverse Markov bound**: expected local distance `μ` implies that for any threshold `θ < 1`,
at least a `(μ - θ) / (1 - θ)` fraction of random strings have local view distance at least `θ`.
-/
theorem sub_div_one_sub_le_dens_localDist [Nonempty R] {θ : ℝ} (hθ : θ < 1) (π : P → Γ) :
    (T.expectedLocalDist π - θ) / (1 - θ) ≤ (dens {r : R | θ ≤ T.localDist π r} : ℝ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  rw [div_le_iff₀ h1θ]
  have hbound : T.expectedLocalDist π ≤
      θ + (1 - θ) * (dens {r : R | θ ≤ T.localDist π r} : ℝ) := by
    rw [← Fintype.expect_boole, mul_expect, expectedLocalDist]
    conv_rhs => arg 1; rw [← Fintype.expect_const (ι := R) θ]
    rw [← expect_add_distrib]
    refine expect_le_expect fun r _ => ?_
    split_ifs with hr
    · rw [mul_one, add_sub_cancel]
      exact T.localDist_le_one π r
    · rw [mul_zero, add_zero]
      exact le_of_not_ge hr
  linarith

end RobustnessBasics

/-! ### Combinator algebra for `localDist` and `expectedLocalDist` -/

section Combinators

variable [Fintype Q] [DecidableEq Γ]

@[simp]
theorem localDist_map (f : P → P') (π : P' → Γ) (r : R) :
    (T.map f).localDist π r = T.localDist (π ∘ f) r :=
  rfl

@[simp]
theorem expectedLocalDist_map [Fintype R] (f : P → P') (π : P' → Γ) :
    (T.map f).expectedLocalDist π = T.expectedLocalDist (π ∘ f) :=
  rfl

@[simp]
theorem localDist_mix (F : E → LocalTest P R Q Γ) (π : P → Γ) (r : E × R) :
    (mix F).localDist π r = (F r.1).localDist π r.2 :=
  rfl

theorem expectedLocalDist_mix [Fintype E] [Fintype R] (F : E → LocalTest P R Q Γ) (π : P → Γ) :
    (mix F).expectedLocalDist π = 𝔼 e : E, (F e).expectedLocalDist π := by
  simp only [expectedLocalDist, Fintype.expect_prod_type, localDist_mix]

theorem expectedLocalDist_comapRand_equiv [Fintype R] [Fintype R'] (e : R' ≃ R) (π : P → Γ) :
    (T.comapRand e).expectedLocalDist π = T.expectedLocalDist π :=
  Fintype.expect_equiv e _ _ fun _ => rfl

/-- The local view distance of a conjunction `T.and T'` is at least the query-weighted average of
the two local view distances. -/
theorem le_localDist_and [Fintype Q'] (T' : LocalTest P R' Q' Γ) (π : P → Γ) (r : R × R') :
    ((Fintype.card Q : ℝ) / Fintype.card (Q ⊕ Q')) * T.localDist π r.1 +
      ((Fintype.card Q' : ℝ) / Fintype.card (Q ⊕ Q')) * T'.localDist π r.2 ≤
      (T.and T').localDist π r :=
  weighted_relDistToSet_le_relDistToSet_sum (T.acceptSet r.1) (T'.acceptSet r.2)
    ((T.and T').view π r)

/-- When both tests have nonempty accepting sets on `r.1` and `r.2`, the local view distance of
`T.and T'` equals the query-weighted average. -/
theorem localDist_and_of_nonempty [Fintype Q'] (T' : LocalTest P R' Q' Γ) (π : P → Γ)
    {r : R × R'} (h₁ : (T.acceptSet r.1).Nonempty) (h₂ : (T'.acceptSet r.2).Nonempty) :
    (T.and T').localDist π r =
      ((Fintype.card Q : ℝ) / Fintype.card (Q ⊕ Q')) * T.localDist π r.1 +
      ((Fintype.card Q' : ℝ) / Fintype.card (Q ⊕ Q')) * T'.localDist π r.2 :=
  relDistToSet_sum_eq h₁ h₂ ((T.and T').view π r)

/-- Expected local distance of `T.and T'` is bounded below by the query-weighted average of the
expected local distances of `T` and `T'`. -/
theorem le_expectedLocalDist_and [Fintype R] [Fintype R'] [Fintype Q']
    [Nonempty R] [Nonempty R'] (T' : LocalTest P R' Q' Γ) (π : P → Γ) :
    ((Fintype.card Q : ℝ) / Fintype.card (Q ⊕ Q')) * T.expectedLocalDist π +
      ((Fintype.card Q' : ℝ) / Fintype.card (Q ⊕ Q')) * T'.expectedLocalDist π ≤
      (T.and T').expectedLocalDist π := by
  rw [expectedLocalDist, expectedLocalDist, expectedLocalDist]
  have h1 : 𝔼 r : R × R', ((Fintype.card Q : ℝ) / Fintype.card (Q ⊕ Q')) * T.localDist π r.1 =
      ((Fintype.card Q : ℝ) / Fintype.card (Q ⊕ Q')) * 𝔼 r : R, T.localDist π r := by
    rw [Fintype.expect_comp_fst (fun r => _ * T.localDist π r), mul_expect]
  have h2 : 𝔼 r : R × R', ((Fintype.card Q' : ℝ) / Fintype.card (Q ⊕ Q')) * T'.localDist π r.2 =
      ((Fintype.card Q' : ℝ) / Fintype.card (Q ⊕ Q')) * 𝔼 r' : R', T'.localDist π r' := by
    rw [Fintype.expect_comp_snd (fun r' => _ * T'.localDist π r'), mul_expect]
  rw [← h1, ← h2, ← expect_add_distrib]
  exact expect_le_expect fun r _ => T.le_localDist_and T' π r

/-- The local view distance of `k`-fold independent repetition is at least the average of the
per-trial local distances. -/
theorem le_localDist_repeatAll (k : ℕ) (π : P → Γ) (r : Fin k → R) :
    𝔼 i : Fin k, T.localDist π (r i) ≤ (T.repeatAll k).localDist π r :=
  expect_relDistToSet_le_relDistToSet_pi (fun i => T.acceptSet (r i)) ((T.repeatAll k).view π r)

/-- When every trial has a nonempty accepting transcript set, the local view distance of `k`-fold
repetition equals the average of the per-trial local distances. -/
theorem localDist_repeatAll_of_nonempty (k : ℕ) (π : P → Γ) {r : Fin k → R}
    (h : ∀ i, (T.acceptSet (r i)).Nonempty) :
    (T.repeatAll k).localDist π r = 𝔼 i : Fin k, T.localDist π (r i) :=
  relDistToSet_pi_eq_expect (fun i => T.acceptSet (r i)) h ((T.repeatAll k).view π r)

/-- Evaluating a uniform tuple at a fixed coordinate preserves expectation. -/
private theorem expect_localDist_eval [Fintype R] {k : ℕ} (π : P → Γ) (i : Fin k) :
    𝔼 r : Fin k → R, T.localDist π (r i) = T.expectedLocalDist π := by
  rw [expectedLocalDist]
  let e : (Fin k → R) ≃ R × ({j : Fin k // j ≠ i} → R) :=
    (Equiv.piEquivPiSubtypeProd (fun j : Fin k => j = i) (fun _ => R)).trans
      ((Equiv.funUnique {j : Fin k // j = i} R).prodCongr (Equiv.refl _))
  rw [← Fintype.expect_equiv e.symm (fun p => T.localDist π (e.symm p i)) _ (fun _ => rfl)]
  have he (a : R) (b : {j : Fin k // j ≠ i} → R) : e.symm (a, b) i = a :=
    congrArg Prod.fst (e.apply_symm_apply (a, b))
  have hconst : (fun p : R × ({j : Fin k // j ≠ i} → R) => T.localDist π (e.symm p i)) =
      fun p => T.localDist π p.1 := funext fun ⟨a, b⟩ => congrArg (T.localDist π) (he a b)
  rw [hconst]
  rcases isEmpty_or_nonempty R with hER | hNER
  · simp
  · exact Fintype.expect_comp_fst (fun a => T.localDist π a)

/-- Independent `k`-fold repetition (`k ≥ 1`) never decreases expected local distance. -/
theorem expectedLocalDist_le_repeatAll [Fintype R] {k : ℕ} (hk : 0 < k) (π : P → Γ) :
    T.expectedLocalDist π ≤ (T.repeatAll k).expectedLocalDist π := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  calc T.expectedLocalDist π
      = 𝔼 i : Fin k, 𝔼 r : Fin k → R, T.localDist π (r i) := by
          simp only [T.expect_localDist_eval π, Fintype.expect_const]
    _ = 𝔼 r : Fin k → R, 𝔼 i : Fin k, T.localDist π (r i) := by
          rw [Finset.expect_comm]
    _ ≤ (T.repeatAll k).expectedLocalDist π :=
          expect_le_expect fun r _ => T.le_localDist_repeatAll k π r

/-- When every coin has at least one accepting transcript, `k`-fold repetition (`k ≥ 1`) preserves
expected local distance identically. -/
theorem expectedLocalDist_repeatAll_of_nonempty [Fintype R] {k : ℕ} (hk : 0 < k) (π : P → Γ)
    (h : ∀ r, (T.acceptSet r).Nonempty) :
    (T.repeatAll k).expectedLocalDist π = T.expectedLocalDist π := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  calc (T.repeatAll k).expectedLocalDist π
      = 𝔼 r : Fin k → R, 𝔼 i : Fin k, T.localDist π (r i) :=
          expect_congr rfl fun r _ => T.localDist_repeatAll_of_nonempty k π (fun i => h (r i))
    _ = 𝔼 i : Fin k, 𝔼 r : Fin k → R, T.localDist π (r i) := by
          rw [Finset.expect_comm]
    _ = T.expectedLocalDist π := by
          simp only [T.expect_localDist_eval π, Fintype.expect_const]

/-! ### Zero-loss constraint-graph soundness from expected robustness -/

/-- **Robustness directly bounds constraint-graph unsatisfiability with zero query-count loss**:
for every labelling `A` of `T.toConstraintGraph`, the fraction of violated edges is at least the
expected local distance of the proof carried by `A`. -/
theorem expectedLocalDist_le_unsatFrac [Fintype R] [Nonempty Q]
    (A : P ⊕ R → Γ × (Q → Γ)) :
    T.expectedLocalDist (proofOf A) ≤ T.toConstraintGraph.unsatFrac A := by
  classical
  rcases isEmpty_or_nonempty R with hER | hNER
  · simp [expectedLocalDist, ConstraintGraph.unsatFrac]
  rw [← ConstraintGraph.expect_mem_unsatEdges, Fintype.expect_prod_type, expectedLocalDist]
  refine expect_le_expect fun r _ => ?_
  by_cases hacc : T.Accepts r (A (.inr r)).2
  · calc T.localDist (proofOf A) r
        ≤ relHammingDist (T.view (proofOf A) r) (A (.inr r)).2 :=
          relDistToSet_le_relHammingDist hacc
      _ = 𝔼 q : Q, if T.view (proofOf A) r q ≠ (A (.inr r)).2 q then (1 : ℝ) else 0 :=
          relHammingDist_eq_expect _ _
      _ = 𝔼 q : Q, if (r, q) ∈ T.toConstraintGraph.unsatEdges A then (1 : ℝ) else 0 := by
          refine expect_congr rfl fun q _ => ?_
          have hiff : T.view (proofOf A) r q ≠ (A (.inr r)).2 q ↔
              (r, q) ∈ T.toConstraintGraph.unsatEdges A := by
            simp only [ConstraintGraph.mem_unsatEdges, satisfies_toConstraintGraph, hacc, true_and,
              view, ne_comm]
          simp only [hiff]
  · calc T.localDist (proofOf A) r
        ≤ 1 := T.localDist_le_one _ _
      _ = 𝔼 q : Q, if (r, q) ∈ T.toConstraintGraph.unsatEdges A then (1 : ℝ) else 0 := by
          have hall : ∀ q : Q, (r, q) ∈ T.toConstraintGraph.unsatEdges A := fun q => by
            simp [ConstraintGraph.mem_unsatEdges, satisfies_toConstraintGraph, hacc]
          simp only [hall, ite_true, Fintype.expect_const]

end Combinators

end LocalTest

/-! ### Probabilistically Checkable Proofs of Proximity (PCPP) -/

section PCPP

variable {I P R Q Γ : Type*}

/-- A **PCPP verifier** for inputs indexed by `I` with auxiliary proof positions `P`, randomness
`R`, query indices `Q`, and alphabet `Γ` is a `LocalTest` over the combined oracle `I ⊕ P`. -/
abbrev PCPPVerifier (I P R Q Γ : Type*) : Type _ :=
  LocalTest (I ⊕ P) R Q Γ

/-- `V` is a **PCPP** for the language `L : Set (I → Γ)` with proximity parameter `δ` and
soundness (rejection probability) `s`: every `x ∈ L` has an auxiliary proof accepted on every coin,
and every word `δ`-far from `L` is rejected with probability at least `s` for every auxiliary proof.
-/
structure IsPCPP [Fintype I] [Fintype R] [DecidableEq Γ]
    (V : PCPPVerifier I P R Q Γ) (L : Set (I → Γ)) (δ s : ℝ) : Prop where
  /-- Perfect completeness: every `x ∈ L` admits a proof passing on every random string. -/
  complete : ∀ x ∈ L, ∃ π : P → Γ, ∀ r : R, V.Passes (Sum.elim x π) r
  /-- Proximity soundness: every `δ`-far input is rejected with probability at least `s`. -/
  sound : ∀ x, IsFar L δ x → ∀ π : P → Γ, s ≤ 1 - V.acceptProb (Sum.elim x π)

/-- `V` is a **robust PCPP** for `L` with proximity `δ` and expected robust soundness `ρ`: every
`x ∈ L` has an auxiliary proof accepted on every coin, and for every `δ`-far input and every
auxiliary proof, the expected relative distance of the local view from accepting transcripts is at
least `ρ`. -/
structure IsRobustPCPP [Fintype I] [Fintype R] [Fintype Q] [DecidableEq Γ]
    (V : PCPPVerifier I P R Q Γ) (L : Set (I → Γ)) (δ ρ : ℝ) : Prop where
  /-- Perfect completeness. -/
  complete : ∀ x ∈ L, ∃ π : P → Γ, ∀ r : R, V.Passes (Sum.elim x π) r
  /-- Expected robust soundness: expected local view distance is at least `ρ`. -/
  robustSound : ∀ x, IsFar L δ x → ∀ π : P → Γ, ρ ≤ V.expectedLocalDist (Sum.elim x π)

/-- `V` is a **threshold-robust PCPP** for `L` with proximity `δ`, local distance threshold `ρ`,
and soundness probability `s`: on every `δ`-far input and every proof, with probability at least
`s` over the coins, the local view is at relative distance at least `ρ` from every accepting
transcript. -/
structure IsThresholdRobustPCPP [Fintype I] [Fintype R] [Fintype Q] [DecidableEq Γ]
    (V : PCPPVerifier I P R Q Γ) (L : Set (I → Γ)) (δ ρ s : ℝ) : Prop where
  /-- Perfect completeness. -/
  complete : ∀ x ∈ L, ∃ π : P → Γ, ∀ r : R, V.Passes (Sum.elim x π) r
  /-- Threshold robust soundness. -/
  thresholdSound : ∀ x, IsFar L δ x → ∀ π : P → Γ,
    s ≤ (dens {r : R | ρ ≤ V.localDist (Sum.elim x π) r} : ℝ)

/-- `V` is a **linearly sound PCPP** for `L` with soundness slope `α`: for every input `x` and
proof `π`, rejection probability is at least `α * relDistToSet L x`. -/
structure IsLinearPCPP [Fintype I] [Fintype R] [DecidableEq Γ]
    (V : PCPPVerifier I P R Q Γ) (L : Set (I → Γ)) (α : ℝ) : Prop where
  /-- Perfect completeness. -/
  complete : ∀ x ∈ L, ∃ π : P → Γ, ∀ r : R, V.Passes (Sum.elim x π) r
  /-- Linear soundness: rejection probability scales linearly with distance to `L`. -/
  linearSound : ∀ x (π : P → Γ), α * relDistToSet L x ≤ 1 - V.acceptProb (Sum.elim x π)

/-- `V` is a **linearly robust PCPP** for `L` with robustness slope `α`: for every input `x` and
proof `π`, expected local view distance is at least `α * relDistToSet L x`. -/
structure IsLinearRobustPCPP [Fintype I] [Fintype R] [Fintype Q] [DecidableEq Γ]
    (V : PCPPVerifier I P R Q Γ) (L : Set (I → Γ)) (α : ℝ) : Prop where
  /-- Perfect completeness. -/
  complete : ∀ x ∈ L, ∃ π : P → Γ, ∀ r : R, V.Passes (Sum.elim x π) r
  /-- Linear robust soundness: expected local view distance scales linearly with distance to `L`.
  -/
  linearRobustSound : ∀ x (π : P → Γ), α * relDistToSet L x ≤ V.expectedLocalDist (Sum.elim x π)

/-- `V` is a **promise PCPP** for `L` under proximity promise `relDistToSet C x < δ_C`: it rejects
every input that is strictly within `δ_C` of `C` and `δ`-far from `L` with probability at least
`s`. -/
structure IsPromisePCPP [Fintype I] [Fintype R] [DecidableEq Γ]
    (V : PCPPVerifier I P R Q Γ) (C L : Set (I → Γ)) (δ_C δ s : ℝ) : Prop where
  /-- Perfect completeness on `L`. -/
  complete : ∀ x ∈ L, ∃ π : P → Γ, ∀ r : R, V.Passes (Sum.elim x π) r
  /-- Soundness on inputs within `δ_C` of `C` and `δ`-far from `L`. -/
  sound : ∀ x, relDistToSet C x < δ_C → IsFar L δ x → ∀ π : P → Γ,
    s ≤ 1 - V.acceptProb (Sum.elim x π)

/-- `V` is a **robust promise PCPP** for `L` under proximity promise `relDistToSet C x < δ_C`. -/
structure IsPromiseRobustPCPP [Fintype I] [Fintype R] [Fintype Q] [DecidableEq Γ]
    (V : PCPPVerifier I P R Q Γ) (C L : Set (I → Γ)) (δ_C δ ρ : ℝ) : Prop where
  /-- Perfect completeness on `L`. -/
  complete : ∀ x ∈ L, ∃ π : P → Γ, ∀ r : R, V.Passes (Sum.elim x π) r
  /-- Robust soundness on inputs within `δ_C` of `C` and `δ`-far from `L`. -/
  robustSound : ∀ x, relDistToSet C x < δ_C → IsFar L δ x → ∀ π : P → Γ,
    ρ ≤ V.expectedLocalDist (Sum.elim x π)

section PCPPHierarchy

variable [Fintype I] [Fintype R] [DecidableEq Γ]
variable {V : PCPPVerifier I P R Q Γ} {L : Set (I → Γ)}

theorem IsPCPP.mono {δ δ' s s' : ℝ} (hδ : δ ≤ δ') (hs : s' ≤ s) (h : IsPCPP V L δ s) :
    IsPCPP V L δ' s' where
  complete := h.complete
  sound x hfar π := hs.trans (h.sound x (hfar.mono_radius hδ) π)

theorem IsRobustPCPP.mono [Fintype Q] {δ δ' ρ ρ' : ℝ} (hδ : δ ≤ δ') (hρ : ρ' ≤ ρ)
    (h : IsRobustPCPP V L δ ρ) : IsRobustPCPP V L δ' ρ' where
  complete := h.complete
  robustSound x hfar π := hρ.trans (h.robustSound x (hfar.mono_radius hδ) π)

/-- Robust soundness immediately implies standard soundness with the same parameter. -/
theorem IsRobustPCPP.toIsPCPP [Fintype Q] [Nonempty R] {δ ρ : ℝ}
    (h : IsRobustPCPP V L δ ρ) : IsPCPP V L δ ρ where
  complete := h.complete
  sound x hfar π := (h.robustSound x hfar π).trans (V.expectedLocalDist_le_one_sub_acceptProb _)

/-- Every standard PCPP is automatically robust with loss at most the number of queries `|Q|`. -/
theorem IsPCPP.toIsRobustPCPP [Fintype Q] [Nonempty R] [Nonempty Q] {δ s : ℝ}
    (h : IsPCPP V L δ s) : IsRobustPCPP V L δ (s / Fintype.card Q) where
  complete := h.complete
  robustSound x hfar π :=
    (div_le_div_of_nonneg_right (h.sound x hfar π) (Nat.cast_nonneg _)).trans
      (V.one_sub_acceptProb_div_card_le_expectedLocalDist _)

/-- Threshold robustness `(ρ, s)` implies expected robustness `ρ * s`. -/
theorem IsThresholdRobustPCPP.toIsRobustPCPP [Fintype Q] {δ ρ s : ℝ} (hρ : 0 ≤ ρ)
    (h : IsThresholdRobustPCPP V L δ ρ s) : IsRobustPCPP V L δ (ρ * s) where
  complete := h.complete
  robustSound x hfar π :=
    (mul_le_mul_of_nonneg_left (h.thresholdSound x hfar π) hρ).trans
      (V.mul_dens_localDist_le_expectedLocalDist ρ _)

/-- Expected robustness `ρ` implies threshold robustness `(θ, (ρ - θ) / (1 - θ))` for any
`θ < 1`. -/
theorem IsRobustPCPP.toIsThresholdRobustPCPP [Fintype Q] [Nonempty R] {δ ρ θ : ℝ}
    (hθ : θ < 1) (h : IsRobustPCPP V L δ ρ) :
    IsThresholdRobustPCPP V L δ θ ((ρ - θ) / (1 - θ)) where
  complete := h.complete
  thresholdSound x hfar π :=
    (div_le_div_of_nonneg_right (sub_le_sub_right (h.robustSound x hfar π) θ)
      (sub_nonneg.mpr hθ.le)).trans (V.sub_div_one_sub_le_dens_localDist hθ _)

/-- A linearly sound PCPP gives a `(δ, α * δ)`-PCPP for every `δ ≤ 1`. -/
theorem IsLinearPCPP.toIsPCPP {α δ : ℝ} (hα : 0 ≤ α) (hδ : δ ≤ 1) (h : IsLinearPCPP V L α) :
    IsPCPP V L δ (α * δ) where
  complete := h.complete
  sound x hfar π :=
    (mul_le_mul_of_nonneg_left (le_relDistToSet_of_isFar hfar hδ) hα).trans (h.linearSound x π)

/-- A linearly sound PCPP is automatically linearly robust with factor `α / |Q|`. -/
theorem IsLinearPCPP.toIsLinearRobustPCPP [Fintype Q] [Nonempty R] [Nonempty Q] {α : ℝ}
    (h : IsLinearPCPP V L α) : IsLinearRobustPCPP V L (α / Fintype.card Q) where
  complete := h.complete
  linearRobustSound x π := by
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (h.linearSound x π) (Nat.cast_nonneg _)).trans
      (V.one_sub_acceptProb_div_card_le_expectedLocalDist _)

/-- Linear robust soundness implies linear standard soundness with the same slope. -/
theorem IsLinearRobustPCPP.toIsLinearPCPP [Fintype Q] [Nonempty R] {α : ℝ}
    (h : IsLinearRobustPCPP V L α) : IsLinearPCPP V L α where
  complete := h.complete
  linearSound x π :=
    (h.linearRobustSound x π).trans (V.expectedLocalDist_le_one_sub_acceptProb _)

/-- A linearly robust PCPP gives a `(δ, α * δ)`-robust PCPP for every `δ ≤ 1`. -/
theorem IsLinearRobustPCPP.toIsRobustPCPP [Fintype Q] {α δ : ℝ} (hα : 0 ≤ α) (hδ : δ ≤ 1)
    (h : IsLinearRobustPCPP V L α) : IsRobustPCPP V L δ (α * δ) where
  complete := h.complete
  robustSound x hfar π :=
    (mul_le_mul_of_nonneg_left (le_relDistToSet_of_isFar hfar hδ) hα).trans
      (h.linearRobustSound x π)

/-- **Soundness amplification of a PCPP by `k`-fold independent repetition**: repeating `V` `k`
times raises the acceptance error from `1 - s` to `(1 - s) ^ k`. -/
theorem IsPCPP.repeatAll {δ s : ℝ} (h : IsPCPP V L δ s) (k : ℕ) :
    IsPCPP (V.repeatAll k) L δ (1 - (1 - s) ^ k) where
  complete x hx := by
    obtain ⟨π, hπ⟩ := h.complete x hx
    exact ⟨π, fun r i => hπ (r i)⟩
  sound x hfar π := by
    rw [LocalTest.acceptProb_repeatAll]
    have hacc : V.acceptProb (Sum.elim x π) ≤ 1 - s := by linarith [h.sound x hfar π]
    have hpow : V.acceptProb (Sum.elim x π) ^ k ≤ (1 - s) ^ k :=
      pow_le_pow_left₀ (V.acceptProb_nonneg _) hacc k
    linarith

/-- Independent `k`-fold repetition (`k ≥ 1`) preserves expected robust soundness of a PCPP. -/
theorem IsRobustPCPP.repeatAll [Fintype Q] {δ ρ : ℝ} (h : IsRobustPCPP V L δ ρ)
    {k : ℕ} (hk : 0 < k) : IsRobustPCPP (V.repeatAll k) L δ ρ where
  complete x hx := by
    obtain ⟨π, hπ⟩ := h.complete x hx
    exact ⟨π, fun r i => hπ (r i)⟩
  robustSound x hfar π :=
    (h.robustSound x hfar π).trans (V.expectedLocalDist_le_repeatAll hk _)

end PCPPHierarchy

end PCPP

/-! ### Locally Testable Codes (LTCs) and PCPP–LTC Interfaces -/

section LTC

variable {I R Q Γ : Type*}

/-- `T` is a **`(δ, s)`-locally testable code (LTC) tester** for `C : Set (I → Γ)`: every codeword
in `C` passes on every random string, and every word `δ`-far from `C` is rejected with probability
at least `s`. -/
structure IsLTC [Fintype I] [Fintype R] [DecidableEq Γ]
    (T : LocalTest I R Q Γ) (C : Set (I → Γ)) (δ s : ℝ) : Prop where
  /-- Perfect completeness on codewords. -/
  complete : ∀ x ∈ C, ∀ r : R, T.Passes x r
  /-- Rejection probability at least `s` on `δ`-far words. -/
  sound : ∀ x, IsFar C δ x → s ≤ 1 - T.acceptProb x

/-- `T` is a **strong LTC tester** for `C` with soundness factor `ρ`: rejection probability is at
least `ρ * relDistToSet C x` for every received word `x`. -/
structure IsStrongLTC [Fintype I] [Fintype R] [DecidableEq Γ]
    (T : LocalTest I R Q Γ) (C : Set (I → Γ)) (ρ : ℝ) : Prop where
  /-- Perfect completeness on codewords. -/
  complete : ∀ x ∈ C, ∀ r : R, T.Passes x r
  /-- Linear soundness relative to distance to `C`. -/
  strongSound : ∀ x : I → Γ, ρ * relDistToSet C x ≤ 1 - T.acceptProb x

/-- `T` is a **robust LTC tester** for `C` with proximity `δ` and expected robust soundness `ρ`. -/
structure IsRobustLTC [Fintype I] [Fintype R] [Fintype Q] [DecidableEq Γ]
    (T : LocalTest I R Q Γ) (C : Set (I → Γ)) (δ ρ : ℝ) : Prop where
  /-- Perfect completeness on codewords. -/
  complete : ∀ x ∈ C, ∀ r : R, T.Passes x r
  /-- Expected local view distance at least `ρ` on `δ`-far words. -/
  robustSound : ∀ x, IsFar C δ x → ρ ≤ T.expectedLocalDist x

/-- `T` is a **strong robust LTC tester** for `C` with slope `ρ`: expected local view distance is
at least `ρ * relDistToSet C x` for every received word `x`. -/
structure IsStrongRobustLTC [Fintype I] [Fintype R] [Fintype Q] [DecidableEq Γ]
    (T : LocalTest I R Q Γ) (C : Set (I → Γ)) (ρ : ℝ) : Prop where
  /-- Perfect completeness on codewords. -/
  complete : ∀ x ∈ C, ∀ r : R, T.Passes x r
  /-- Linear expected local view distance relative to distance to `C`. -/
  strongRobustSound : ∀ x : I → Γ, ρ * relDistToSet C x ≤ T.expectedLocalDist x

/-- Viewing a local code tester `T : LocalTest I R Q Γ` as a zero-proof PCPP verifier
`PCPPVerifier I Empty R Q Γ`. -/
def LocalTest.toPCPPVerifier (T : LocalTest I R Q Γ) : PCPPVerifier I Empty R Q Γ :=
  T.map Sum.inl

section LTCHierarchy

variable [Fintype I] [Fintype R] [DecidableEq Γ]
variable {T : LocalTest I R Q Γ} {C : Set (I → Γ)}

theorem IsStrongLTC.toIsLTC {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : δ ≤ 1) (h : IsStrongLTC T C ρ) :
    IsLTC T C δ (ρ * δ) where
  complete := h.complete
  sound x hfar :=
    (mul_le_mul_of_nonneg_left (le_relDistToSet_of_isFar hfar hδ) hρ).trans (h.strongSound x)

theorem IsRobustLTC.toIsLTC [Fintype Q] [Nonempty R] {δ ρ : ℝ} (h : IsRobustLTC T C δ ρ) :
    IsLTC T C δ ρ where
  complete := h.complete
  sound x hfar := (h.robustSound x hfar).trans (T.expectedLocalDist_le_one_sub_acceptProb x)

theorem IsLTC.toIsRobustLTC [Fintype Q] [Nonempty R] [Nonempty Q] {δ s : ℝ} (h : IsLTC T C δ s) :
    IsRobustLTC T C δ (s / Fintype.card Q) where
  complete := h.complete
  robustSound x hfar :=
    (div_le_div_of_nonneg_right (h.sound x hfar) (Nat.cast_nonneg _)).trans
      (T.one_sub_acceptProb_div_card_le_expectedLocalDist x)

theorem IsStrongRobustLTC.toIsStrongLTC [Fintype Q] [Nonempty R] {ρ : ℝ}
    (h : IsStrongRobustLTC T C ρ) : IsStrongLTC T C ρ where
  complete := h.complete
  strongSound x :=
    (h.strongRobustSound x).trans (T.expectedLocalDist_le_one_sub_acceptProb x)

theorem IsStrongLTC.toIsStrongRobustLTC [Fintype Q] [Nonempty R] [Nonempty Q] {ρ : ℝ}
    (h : IsStrongLTC T C ρ) : IsStrongRobustLTC T C (ρ / Fintype.card Q) where
  complete := h.complete
  strongRobustSound x := by
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (h.strongSound x) (Nat.cast_nonneg _)).trans
      (T.one_sub_acceptProb_div_card_le_expectedLocalDist x)

theorem IsStrongRobustLTC.toIsRobustLTC [Fintype Q] {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : δ ≤ 1)
    (h : IsStrongRobustLTC T C ρ) : IsRobustLTC T C δ (ρ * δ) where
  complete := h.complete
  robustSound x hfar :=
    (mul_le_mul_of_nonneg_left (le_relDistToSet_of_isFar hfar hδ) hρ).trans
      (h.strongRobustSound x)

/-- Soundness amplification for an LTC by `k`-fold independent repetition. -/
theorem IsLTC.repeatAll {δ s : ℝ} (h : IsLTC T C δ s) (k : ℕ) :
    IsLTC (T.repeatAll k) C δ (1 - (1 - s) ^ k) where
  complete x hx r i := h.complete x hx (r i)
  sound x hfar := by
    rw [LocalTest.acceptProb_repeatAll]
    have hacc : T.acceptProb x ≤ 1 - s := by linarith [h.sound x hfar]
    have hpow : T.acceptProb x ^ k ≤ (1 - s) ^ k :=
      pow_le_pow_left₀ (T.acceptProb_nonneg x) hacc k
    linarith

/-- **Zero-proof PCPP equivalence (standard)**: `T` is a `(δ, s)`-LTC iff `T.toPCPPVerifier` is a
`(δ, s)`-PCPP with empty auxiliary proof. -/
theorem isPCPP_toPCPPVerifier_iff {δ s : ℝ} :
    IsPCPP T.toPCPPVerifier C δ s ↔ IsLTC T C δ s := by
  refine ⟨fun h => ⟨fun x hx r => ?_, fun x hfar => ?_⟩,
    fun h => ⟨fun x hx => ⟨Empty.elim, fun r => h.complete x hx r⟩,
      fun x hfar π => by simpa [LocalTest.toPCPPVerifier] using h.sound x hfar⟩⟩
  · obtain ⟨π, hπ⟩ := h.complete x hx
    simpa [LocalTest.toPCPPVerifier] using hπ r
  · simpa [LocalTest.toPCPPVerifier] using h.sound x hfar Empty.elim

/-- **Zero-proof PCPP equivalence (robust)**: `T` is a `(δ, ρ)`-robust LTC iff `T.toPCPPVerifier`
is a `(δ, ρ)`-robust PCPP with empty auxiliary proof. -/
theorem isRobustPCPP_toPCPPVerifier_iff [Fintype Q] {δ ρ : ℝ} :
    IsRobustPCPP T.toPCPPVerifier C δ ρ ↔ IsRobustLTC T C δ ρ := by
  refine ⟨fun h => ⟨fun x hx r => ?_, fun x hfar => ?_⟩,
    fun h => ⟨fun x hx => ⟨Empty.elim, fun r => h.complete x hx r⟩,
      fun x hfar π => by simpa [LocalTest.toPCPPVerifier] using h.robustSound x hfar⟩⟩
  · obtain ⟨π, hπ⟩ := h.complete x hx
    simpa [LocalTest.toPCPPVerifier] using hπ r
  · simpa [LocalTest.toPCPPVerifier] using h.robustSound x hfar Empty.elim

/-- **Zero-proof PCPP equivalence (linear)**: `T` is a `ρ`-strong LTC iff `T.toPCPPVerifier` is a
`ρ`-linear PCPP with empty auxiliary proof. -/
theorem isLinearPCPP_toPCPPVerifier_iff {ρ : ℝ} :
    IsLinearPCPP T.toPCPPVerifier C ρ ↔ IsStrongLTC T C ρ := by
  refine ⟨fun h => ⟨fun x hx r => ?_, fun x => ?_⟩,
    fun h => ⟨fun x hx => ⟨Empty.elim, fun r => h.complete x hx r⟩,
      fun x π => by simpa [LocalTest.toPCPPVerifier] using h.strongSound x⟩⟩
  · obtain ⟨π, hπ⟩ := h.complete x hx
    simpa [LocalTest.toPCPPVerifier] using hπ r
  · simpa [LocalTest.toPCPPVerifier] using h.linearSound x Empty.elim

/-- **Zero-proof PCPP equivalence (strong robust)**: `T` is a `ρ`-strong robust LTC iff
`T.toPCPPVerifier` is a `ρ`-linearly robust PCPP with empty auxiliary proof. -/
theorem isLinearRobustPCPP_toPCPPVerifier_iff [Fintype Q] {ρ : ℝ} :
    IsLinearRobustPCPP T.toPCPPVerifier C ρ ↔ IsStrongRobustLTC T C ρ := by
  refine ⟨fun h => ⟨fun x hx r => ?_, fun x => ?_⟩,
    fun h => ⟨fun x hx => ⟨Empty.elim, fun r => h.complete x hx r⟩,
      fun x π => by simpa [LocalTest.toPCPPVerifier] using h.strongRobustSound x⟩⟩
  · obtain ⟨π, hπ⟩ := h.complete x hx
    simpa [LocalTest.toPCPPVerifier] using hπ r
  · simpa [LocalTest.toPCPPVerifier] using h.linearRobustSound x Empty.elim

/-- **Unique decoding from strong local testability and minimum distance**: if `C` has relative
minimum distance `Δ` and `T` is a `ρ`-strong LTC (`0 < ρ`), then any word rejected with probability
strictly less than `ρ * (Δ / 2)` has a unique codeword strictly within relative distance `Δ / 2`.
-/
theorem IsStrongLTC.existsUnique_relHammingDist_lt {ρ Δ : ℝ} (hρ : 0 < ρ)
    (hdist : IsRelMinDist C Δ) (hT : IsStrongLTC T C ρ) {x : I → Γ}
    (hC : C.Nonempty) (hrej : 1 - T.acceptProb x < ρ * (Δ / 2)) :
    ∃! c, c ∈ C ∧ relHammingDist x c < Δ / 2 := by
  have hd : relDistToSet C x < Δ / 2 := by
    have hle := hT.strongSound x
    nlinarith
  obtain ⟨c, hc, hxc⟩ := exists_relDistToSet_eq hC x
  rw [hxc] at hd
  exact ⟨c, ⟨hc, hd⟩, fun c' ⟨hc', hxc'⟩ => hdist.unique_decode hc' hc hxc' hd⟩

/-- **Combining an LTC and a promise PCPP (conjunction)**: if `L ⊆ C`, `T` is a `(δ_C, s₁)`-LTC
for `C`, and `V` is a promise PCPP for `L` on inputs strictly within `δ_C` of `C`, then their
conjunction is a full `(δ, min s₁ s₂)`-PCPP for `L`. -/
theorem IsLTC.and_promisePCPP {P R' Q' : Type*} [Fintype R'] [Nonempty R] [Nonempty R']
    {L : Set (I → Γ)} {V : PCPPVerifier I P R' Q' Γ} {δ_C δ s₁ s₂ : ℝ}
    (hsub : L ⊆ C) (hT : IsLTC T C δ_C s₁) (hV : IsPromisePCPP V C L δ_C δ s₂) :
    IsPCPP ((T.map Sum.inl).and V) L δ (min s₁ s₂) where
  complete x hx := by
    obtain ⟨π, hπ⟩ := hV.complete x hx
    exact ⟨π, fun r => ⟨hT.complete x (hsub hx) r.1, hπ r.2⟩⟩
  sound x hfar π := by
    by_cases hclose : relDistToSet C x < δ_C
    · have hle : ((T.map Sum.inl).and V).acceptProb (Sum.elim x π) ≤
          V.acceptProb (Sum.elim x π) := LocalTest.acceptProb_and_le_right V _
      have hs := hV.sound x hclose hfar π
      linarith [min_le_right s₁ s₂]
    · have hfarC : IsFar C δ_C x := isFar_of_le_relDistToSet (le_of_not_gt hclose)
      have hle : ((T.map Sum.inl).and V).acceptProb (Sum.elim x π) ≤ T.acceptProb x := by
        simpa [LocalTest.acceptProb_map] using
          LocalTest.acceptProb_and_le_left (T := T.map Sum.inl) V (Sum.elim x π)
      have hs := hT.sound x hfarC
      linarith [min_le_left s₁ s₂]

/-- **Combining a robust LTC and a robust promise PCPP (conjunction)**: yields a full robust PCPP
whose expected robustness is weighted by the query counts of the two components. -/
theorem IsRobustLTC.and_promiseRobustPCPP {P R' Q' : Type*} [Fintype R'] [Fintype Q] [Fintype Q']
    [Nonempty R] [Nonempty R']
    {L : Set (I → Γ)} {V : PCPPVerifier I P R' Q' Γ} {δ_C δ ρ₁ ρ₂ : ℝ}
    (hsub : L ⊆ C) (hT : IsRobustLTC T C δ_C ρ₁) (hV : IsPromiseRobustPCPP V C L δ_C δ ρ₂) :
    IsRobustPCPP ((T.map Sum.inl).and V) L δ
      (min (((Fintype.card Q : ℝ) / Fintype.card (Q ⊕ Q')) * ρ₁)
           (((Fintype.card Q' : ℝ) / Fintype.card (Q ⊕ Q')) * ρ₂)) where
  complete x hx := by
    obtain ⟨π, hπ⟩ := hV.complete x hx
    exact ⟨π, fun r => ⟨hT.complete x (hsub hx) r.1, hπ r.2⟩⟩
  robustSound x hfar π := by
    have hand := (T.map Sum.inl).le_expectedLocalDist_and V (Sum.elim x π)
    have hTnn : 0 ≤ (T.map Sum.inl).expectedLocalDist (Sum.elim x π) :=
      (T.map Sum.inl).expectedLocalDist_nonneg _
    have hVnn : 0 ≤ V.expectedLocalDist (Sum.elim x π) := V.expectedLocalDist_nonneg _
    have hw₁ : 0 ≤ (Fintype.card Q : ℝ) / Fintype.card (Q ⊕ Q') := by positivity
    have hw₂ : 0 ≤ (Fintype.card Q' : ℝ) / Fintype.card (Q ⊕ Q') := by positivity
    by_cases hclose : relDistToSet C x < δ_C
    · have h2 : ((Fintype.card Q' : ℝ) / Fintype.card (Q ⊕ Q')) * ρ₂ ≤
          ((Fintype.card Q' : ℝ) / Fintype.card (Q ⊕ Q')) * V.expectedLocalDist (Sum.elim x π) :=
        mul_le_mul_of_nonneg_left (hV.robustSound x hclose hfar π) hw₂
      exact (min_le_right _ _).trans (h2.trans (by nlinarith))
    · have hfarC : IsFar C δ_C x := isFar_of_le_relDistToSet (le_of_not_gt hclose)
      have h1 : ((Fintype.card Q : ℝ) / Fintype.card (Q ⊕ Q')) * ρ₁ ≤
          ((Fintype.card Q : ℝ) / Fintype.card (Q ⊕ Q')) *
            (T.map Sum.inl).expectedLocalDist (Sum.elim x π) := by
        simpa [LocalTest.expectedLocalDist_map] using
          mul_le_mul_of_nonneg_left (hT.robustSound x hfarC) hw₁
      exact (min_le_left _ _).trans (h1.trans (by nlinarith))

/-- **Combining a robust LTC and a robust promise PCPP (uniform mix)**: selecting uniformly at
random between two verifiers sharing the same coin and query layout preserves query complexity and
gives robust soundness `(min ρ₁ ρ₂) / 2`. -/
theorem IsRobustLTC.mix_promiseRobustPCPP {P : Type*} [Fintype Q]
    {L : Set (I → Γ)} {V : PCPPVerifier I P R Q Γ} {δ_C δ ρ₁ ρ₂ : ℝ}
    (hsub : L ⊆ C) (hT : IsRobustLTC T C δ_C ρ₁) (hV : IsPromiseRobustPCPP V C L δ_C δ ρ₂) :
    IsRobustPCPP (LocalTest.mix (fun b : Bool => if b then T.map Sum.inl else V))
      L δ (min ρ₁ ρ₂ / 2) where
  complete x hx := by
    obtain ⟨π, hπ⟩ := hV.complete x hx
    refine ⟨π, fun r => ?_⟩
    cases hb : r.1
    · simpa [LocalTest.passes_mix, hb] using hπ r.2
    · simpa [LocalTest.passes_mix, hb] using hT.complete x (hsub hx) r.2
  robustSound x hfar π := by
    rw [LocalTest.expectedLocalDist_mix, Fintype.expect_bool]
    simp only [Bool.false_eq_true, ite_false, ite_true, LocalTest.expectedLocalDist_map,
      Sum.elim_comp_inl]
    have hVnn : 0 ≤ V.expectedLocalDist (Sum.elim x π) := V.expectedLocalDist_nonneg _
    have hTnn : 0 ≤ T.expectedLocalDist x := T.expectedLocalDist_nonneg _
    by_cases hclose : relDistToSet C x < δ_C
    · have h2 := hV.robustSound x hclose hfar π
      linarith [min_le_right ρ₁ ρ₂]
    · have h1 := hT.robustSound x (isFar_of_le_relDistToSet (le_of_not_gt hclose))
      linarith [min_le_left ρ₁ ρ₂]

end LTCHierarchy

end LTC

/-! ### Robust Outer–Inner PCPP Composition -/

section Composition

variable {I P_out P_in R_out R_in Q_out Q_in Γ : Type*}

/-- Position map embedding the `r_out`-th inner PCPP oracle `Q_out ⊕ P_in` into the composed oracle
`I ⊕ (P_out ⊕ (R_out × P_in))`: inner input queries `.inl q` are redirected through `V_out.query`
to either the original input `I` or the outer proof `P_out`, while inner proof queries `.inr p_in`
read the `r_out`-th inner proof block. -/
def composePos (V_out : PCPPVerifier I P_out R_out Q_out Γ) (r_out : R_out) :
    Q_out ⊕ P_in → I ⊕ (P_out ⊕ (R_out × P_in)) :=
  Sum.elim
    (fun q => match V_out.query r_out q with
      | .inl i => .inl i
      | .inr p_out => .inr (.inl p_out))
    (fun p_in => .inr (.inr (r_out, p_in)))

/-- **Outer–inner PCPP composition**: sample an outer coin `r_out : R_out` and run the inner PCPP
`V_in r_out` on the outer verifier's local view together with the `r_out`-th inner proof block. The
query complexity drops from `|Q_out|` to `|Q_in|`. -/
def composePCPP (V_out : PCPPVerifier I P_out R_out Q_out Γ)
    (V_in : R_out → PCPPVerifier Q_out P_in R_in Q_in Γ) :
    PCPPVerifier I (P_out ⊕ (R_out × P_in)) (R_out × R_in) Q_in Γ :=
  LocalTest.mix fun r_out => (V_in r_out).map (composePos V_out r_out)

/-- Assemble an outer proof `π_out` and a family of inner proofs `π_in` into a single composed
proof. -/
def composeProof (π_out : P_out → Γ) (π_in : R_out → P_in → Γ) :
    P_out ⊕ (R_out × P_in) → Γ :=
  Sum.elim π_out fun p => π_in p.1 p.2

/-- Pulling a composed oracle back along `composePos V_out r_out` yields the outer local view paired
with the `r_out`-th inner proof block. -/
theorem elim_comp_composePos (V_out : PCPPVerifier I P_out R_out Q_out Γ) (r_out : R_out)
    (x : I → Γ) (π : P_out ⊕ (R_out × P_in) → Γ) :
    Sum.elim x π ∘ composePos V_out r_out =
      Sum.elim (V_out.view (Sum.elim x (π ∘ Sum.inl)) r_out)
        (fun p_in => π (.inr (r_out, p_in))) := by
  funext pos
  cases pos with
  | inl q =>
    simp only [Function.comp_apply, composePos, Sum.elim_inl, LocalTest.view]
    cases hq : V_out.query r_out q <;> simp
  | inr p_in =>
    rfl

theorem passes_composePCPP_iff (V_out : PCPPVerifier I P_out R_out Q_out Γ)
    (V_in : R_out → PCPPVerifier Q_out P_in R_in Q_in Γ)
    (x : I → Γ) (π : P_out ⊕ (R_out × P_in) → Γ) (r : R_out × R_in) :
    (composePCPP V_out V_in).Passes (Sum.elim x π) r ↔
      (V_in r.1).Passes
        (Sum.elim (V_out.view (Sum.elim x (π ∘ Sum.inl)) r.1)
          (fun p_in => π (.inr (r.1, p_in)))) r.2 := by
  rw [composePCPP, LocalTest.passes_mix, LocalTest.passes_map, elim_comp_composePos]

theorem acceptProb_composePCPP [Fintype R_out] [Fintype R_in]
    (V_out : PCPPVerifier I P_out R_out Q_out Γ)
    (V_in : R_out → PCPPVerifier Q_out P_in R_in Q_in Γ)
    (x : I → Γ) (π : P_out ⊕ (R_out × P_in) → Γ) :
    (composePCPP V_out V_in).acceptProb (Sum.elim x π) =
      𝔼 r_out : R_out, (V_in r_out).acceptProb
        (Sum.elim (V_out.view (Sum.elim x (π ∘ Sum.inl)) r_out)
          (fun p_in => π (.inr (r_out, p_in)))) := by
  rw [composePCPP, LocalTest.acceptProb_mix]
  exact expect_congr rfl fun r_out _ => by
    rw [LocalTest.acceptProb_map, elim_comp_composePos]

theorem localDist_composePCPP [Fintype Q_in] [DecidableEq Γ]
    (V_out : PCPPVerifier I P_out R_out Q_out Γ)
    (V_in : R_out → PCPPVerifier Q_out P_in R_in Q_in Γ)
    (x : I → Γ) (π : P_out ⊕ (R_out × P_in) → Γ) (r : R_out × R_in) :
    (composePCPP V_out V_in).localDist (Sum.elim x π) r =
      (V_in r.1).localDist
        (Sum.elim (V_out.view (Sum.elim x (π ∘ Sum.inl)) r.1)
          (fun p_in => π (.inr (r.1, p_in)))) r.2 := by
  rw [composePCPP, LocalTest.localDist_mix, LocalTest.localDist_map, elim_comp_composePos]

theorem expectedLocalDist_composePCPP [Fintype R_out] [Fintype R_in] [Fintype Q_in] [DecidableEq Γ]
    (V_out : PCPPVerifier I P_out R_out Q_out Γ)
    (V_in : R_out → PCPPVerifier Q_out P_in R_in Q_in Γ)
    (x : I → Γ) (π : P_out ⊕ (R_out × P_in) → Γ) :
    (composePCPP V_out V_in).expectedLocalDist (Sum.elim x π) =
      𝔼 r_out : R_out, (V_in r_out).expectedLocalDist
        (Sum.elim (V_out.view (Sum.elim x (π ∘ Sum.inl)) r_out)
          (fun p_in => π (.inr (r_out, p_in)))) := by
  rw [composePCPP, LocalTest.expectedLocalDist_mix]
  exact expect_congr rfl fun r_out _ => by
    rw [LocalTest.expectedLocalDist_map, elim_comp_composePos]

/-- Randomness cardinality of outer–inner PCPP composition: random bits add. -/
theorem card_rand_composePCPP [Fintype R_out] [Fintype R_in] :
    Fintype.card (R_out × R_in) = Fintype.card R_out * Fintype.card R_in :=
  Fintype.card_prod R_out R_in

/-- Auxiliary proof size of outer–inner PCPP composition. -/
theorem card_proof_composePCPP [Fintype P_out] [Fintype R_out] [Fintype P_in] :
    Fintype.card (P_out ⊕ (R_out × P_in)) =
      Fintype.card P_out + Fintype.card R_out * Fintype.card P_in := by
  rw [Fintype.card_sum, Fintype.card_prod]

/-- Completeness of outer–inner PCPP composition: if `V_out` has perfect completeness for `L` and
each `V_in r_out` has perfect completeness for `V_out.acceptSet r_out`, then `composePCPP` has
perfect completeness for `L`. -/
private theorem composePCPP_complete
    {V_out : PCPPVerifier I P_out R_out Q_out Γ}
    {V_in : R_out → PCPPVerifier Q_out P_in R_in Q_in Γ}
    {L : Set (I → Γ)}
    (hout : ∀ x ∈ L, ∃ π_out : P_out → Γ, ∀ r_out, V_out.Passes (Sum.elim x π_out) r_out)
    (hin : ∀ r_out a, V_out.Accepts r_out a →
      ∃ π_in : P_in → Γ, ∀ r_in, (V_in r_out).Passes (Sum.elim a π_in) r_in) :
    ∀ x ∈ L, ∃ π : P_out ⊕ (R_out × P_in) → Γ,
      ∀ r : R_out × R_in, (composePCPP V_out V_in).Passes (Sum.elim x π) r := by
  intro x hx
  obtain ⟨π_out, hπ_out⟩ := hout x hx
  choose π_in hπ_in using fun r_out =>
    hin r_out (V_out.view (Sum.elim x π_out) r_out) (hπ_out r_out)
  refine ⟨composeProof π_out π_in, fun r => ?_⟩
  rw [passes_composePCPP_iff]
  exact hπ_in r.1 r.2

section CompositionTheorems

variable [Fintype I] [Fintype R_out] [Fintype R_in] [Fintype Q_out] [DecidableEq Γ]
variable {V_out : PCPPVerifier I P_out R_out Q_out Γ}
variable {V_in : R_out → PCPPVerifier Q_out P_in R_in Q_in Γ}
variable {L : Set (I → Γ)}

/-- **Robust-to-standard PCPP composition (threshold form)**: composing a `(δ, δ_in, s_out)`
threshold-robust outer PCPP with `(δ_in, s_in)` inner PCPPs for the outer local acceptance sets
yields a `(δ, s_out * s_in)`-PCPP with query type `Q_in`. -/
theorem composePCPP_isPCPP_of_thresholdRobust [Nonempty R_out]
    {δ δ_in s_out s_in : ℝ} (hs_in : 0 ≤ s_in)
    (hout : IsThresholdRobustPCPP V_out L δ δ_in s_out)
    (hin : ∀ r_out, IsPCPP (V_in r_out) (V_out.acceptSet r_out) δ_in s_in) :
    IsPCPP (composePCPP V_out V_in) L δ (s_out * s_in) where
  complete := composePCPP_complete hout.complete fun r_out a ha => (hin r_out).complete a ha
  sound x hfar π := by
    classical
    let π_out : P_out → Γ := π ∘ Sum.inl
    let π_in : R_out → P_in → Γ := fun r_out p_in => π (.inr (r_out, p_in))
    rw [acceptProb_composePCPP]
    conv_rhs => rw [← Fintype.expect_const (ι := R_out) (1 : ℝ), ← expect_sub_distrib]
    have hdens := hout.thresholdSound x hfar π_out
    calc s_out * s_in
        ≤ (dens {r_out : R_out | δ_in ≤ V_out.localDist (Sum.elim x π_out) r_out} : ℝ) * s_in :=
          mul_le_mul_of_nonneg_right hdens hs_in
      _ = 𝔼 r_out : R_out,
            (if δ_in ≤ V_out.localDist (Sum.elim x π_out) r_out then (1 : ℝ) else 0) * s_in := by
          rw [← Fintype.expect_boole, expect_mul]
      _ ≤ 𝔼 r_out : R_out,
            (1 - (V_in r_out).acceptProb
              (Sum.elim (V_out.view (Sum.elim x π_out) r_out) (π_in r_out))) := by
          refine expect_le_expect fun r_out _ => ?_
          split_ifs with hr
          · rw [one_mul]
            exact (hin r_out).sound _ (isFar_of_le_relDistToSet hr) (π_in r_out)
          · rw [zero_mul]
            exact sub_nonneg.mpr ((V_in r_out).acceptProb_le_one _)

/-- **Robust-to-robust PCPP composition (threshold form)**: composing a `(δ, δ_in, s_out)`
threshold-robust outer PCPP with `(δ_in, ρ_in)`-robust inner PCPPs yields a `(δ, s_out * ρ_in)`
robust PCPP with query type `Q_in`. -/
theorem composePCPP_isRobustPCPP_of_thresholdRobust [Fintype Q_in]
    {δ δ_in s_out ρ_in : ℝ} (hρ_in : 0 ≤ ρ_in)
    (hout : IsThresholdRobustPCPP V_out L δ δ_in s_out)
    (hin : ∀ r_out, IsRobustPCPP (V_in r_out) (V_out.acceptSet r_out) δ_in ρ_in) :
    IsRobustPCPP (composePCPP V_out V_in) L δ (s_out * ρ_in) where
  complete := composePCPP_complete hout.complete fun r_out a ha => (hin r_out).complete a ha
  robustSound x hfar π := by
    classical
    let π_out : P_out → Γ := π ∘ Sum.inl
    let π_in : R_out → P_in → Γ := fun r_out p_in => π (.inr (r_out, p_in))
    rw [expectedLocalDist_composePCPP]
    have hdens := hout.thresholdSound x hfar π_out
    calc s_out * ρ_in
        ≤ (dens {r_out : R_out | δ_in ≤ V_out.localDist (Sum.elim x π_out) r_out} : ℝ) * ρ_in :=
          mul_le_mul_of_nonneg_right hdens hρ_in
      _ = 𝔼 r_out : R_out,
            (if δ_in ≤ V_out.localDist (Sum.elim x π_out) r_out then (1 : ℝ) else 0) * ρ_in := by
          rw [← Fintype.expect_boole, expect_mul]
      _ ≤ 𝔼 r_out : R_out,
            (V_in r_out).expectedLocalDist
              (Sum.elim (V_out.view (Sum.elim x π_out) r_out) (π_in r_out)) := by
          refine expect_le_expect fun r_out _ => ?_
          split_ifs with hr
          · rw [one_mul]
            exact (hin r_out).robustSound _ (isFar_of_le_relDistToSet hr) (π_in r_out)
          · rw [zero_mul]
            exact (V_in r_out).expectedLocalDist_nonneg _

/-- **Expected-robust-to-standard PCPP composition**: composing a `(δ, ρ_out)`-robust outer PCPP
with `(δ_in, s_in)` inner PCPPs (for any `δ_in < 1`) yields a
`(δ, ((ρ_out - δ_in) / (1 - δ_in)) * s_in)`-PCPP. -/
theorem composePCPP_isPCPP [Nonempty R_out]
    {δ ρ_out δ_in s_in : ℝ} (hδ_in : δ_in < 1) (hs_in : 0 ≤ s_in)
    (hout : IsRobustPCPP V_out L δ ρ_out)
    (hin : ∀ r_out, IsPCPP (V_in r_out) (V_out.acceptSet r_out) δ_in s_in) :
    IsPCPP (composePCPP V_out V_in) L δ (((ρ_out - δ_in) / (1 - δ_in)) * s_in) :=
  composePCPP_isPCPP_of_thresholdRobust hs_in (hout.toIsThresholdRobustPCPP hδ_in) hin

/-- Half-threshold specialization of `composePCPP_isPCPP`: choosing `δ_in = ρ_out / 2` gives
composed soundness `(ρ_out / 2) * s_in`. -/
theorem composePCPP_isPCPP_half [Nonempty R_out]
    {δ ρ_out s_in : ℝ} (hρ0 : 0 ≤ ρ_out) (hρ1 : ρ_out ≤ 1) (hs_in : 0 ≤ s_in)
    (hout : IsRobustPCPP V_out L δ ρ_out)
    (hin : ∀ r_out, IsPCPP (V_in r_out) (V_out.acceptSet r_out) (ρ_out / 2) s_in) :
    IsPCPP (composePCPP V_out V_in) L δ ((ρ_out / 2) * s_in) := by
  have hcomp := composePCPP_isPCPP (δ_in := ρ_out / 2) (by linarith) hs_in hout hin
  refine hcomp.mono le_rfl ?_
  have hden : 0 < 1 - ρ_out / 2 := by linarith
  have hfrac : ρ_out / 2 ≤ (ρ_out - ρ_out / 2) / (1 - ρ_out / 2) := by
    rw [le_div_iff₀ hden]
    nlinarith
  exact mul_le_mul_of_nonneg_right hfrac hs_in

/-- **Expected-robust-to-robust PCPP composition**: composing a `(δ, ρ_out)`-robust outer PCPP with
`(δ_in, ρ_in)`-robust inner PCPPs (for any `δ_in < 1`) yields a
`(δ, ((ρ_out - δ_in) / (1 - δ_in)) * ρ_in)`-robust PCPP. -/
theorem composePCPP_isRobustPCPP [Fintype Q_in] [Nonempty R_out]
    {δ ρ_out δ_in ρ_in : ℝ} (hδ_in : δ_in < 1) (hρ_in : 0 ≤ ρ_in)
    (hout : IsRobustPCPP V_out L δ ρ_out)
    (hin : ∀ r_out, IsRobustPCPP (V_in r_out) (V_out.acceptSet r_out) δ_in ρ_in) :
    IsRobustPCPP (composePCPP V_out V_in) L δ (((ρ_out - δ_in) / (1 - δ_in)) * ρ_in) :=
  composePCPP_isRobustPCPP_of_thresholdRobust hρ_in (hout.toIsThresholdRobustPCPP hδ_in) hin

/-- Half-threshold specialization of `composePCPP_isRobustPCPP`: choosing `δ_in = ρ_out / 2` gives
composed robust soundness `(ρ_out / 2) * ρ_in`. -/
theorem composePCPP_isRobustPCPP_half [Fintype Q_in] [Nonempty R_out]
    {δ ρ_out ρ_in : ℝ} (hρ0 : 0 ≤ ρ_out) (hρ1 : ρ_out ≤ 1) (hρ_in : 0 ≤ ρ_in)
    (hout : IsRobustPCPP V_out L δ ρ_out)
    (hin : ∀ r_out, IsRobustPCPP (V_in r_out) (V_out.acceptSet r_out) (ρ_out / 2) ρ_in) :
    IsRobustPCPP (composePCPP V_out V_in) L δ ((ρ_out / 2) * ρ_in) := by
  have hcomp := composePCPP_isRobustPCPP (δ_in := ρ_out / 2) (by linarith) hρ_in hout hin
  refine hcomp.mono le_rfl ?_
  have hden : 0 < 1 - ρ_out / 2 := by linarith
  have hfrac : ρ_out / 2 ≤ (ρ_out - ρ_out / 2) / (1 - ρ_out / 2) := by
    rw [le_div_iff₀ hden]
    nlinarith
  exact mul_le_mul_of_nonneg_right hfrac hρ_in

/-- **Linear-robust outer + linear inner PCPP composition**: composing an `α_out`-linearly robust
outer PCPP with `α_in`-linearly sound inner PCPPs yields an `(α_out * α_in)`-linearly sound PCPP
without any Markov threshold loss. -/
theorem composePCPP_isLinearPCPP_of_linearRobust_linear [Nonempty R_out]
    {α_out α_in : ℝ} (hα_in : 0 ≤ α_in)
    (hout : IsLinearRobustPCPP V_out L α_out)
    (hin : ∀ r_out, IsLinearPCPP (V_in r_out) (V_out.acceptSet r_out) α_in) :
    IsLinearPCPP (composePCPP V_out V_in) L (α_out * α_in) where
  complete := composePCPP_complete hout.complete fun r_out a ha => (hin r_out).complete a ha
  linearSound x π := by
    let π_out : P_out → Γ := π ∘ Sum.inl
    let π_in : R_out → P_in → Γ := fun r_out p_in => π (.inr (r_out, p_in))
    rw [acceptProb_composePCPP]
    conv_rhs => rw [← Fintype.expect_const (ι := R_out) (1 : ℝ), ← expect_sub_distrib]
    calc α_out * α_in * relDistToSet L x
        = α_in * (α_out * relDistToSet L x) := by ring
      _ ≤ α_in * V_out.expectedLocalDist (Sum.elim x π_out) :=
          mul_le_mul_of_nonneg_left (hout.linearRobustSound x π_out) hα_in
      _ = 𝔼 r_out : R_out, α_in * V_out.localDist (Sum.elim x π_out) r_out := by
          rw [LocalTest.expectedLocalDist, mul_expect]
      _ ≤ 𝔼 r_out : R_out,
            (1 - (V_in r_out).acceptProb
              (Sum.elim (V_out.view (Sum.elim x π_out) r_out) (π_in r_out))) :=
          expect_le_expect fun r_out _ => (hin r_out).linearSound _ (π_in r_out)

/-- **Linear-robust outer + linear-robust inner PCPP composition**: composing an `α_out`-linearly
robust outer PCPP with `α_in`-linearly robust inner PCPPs yields an `(α_out * α_in)`-linearly
robust PCPP, enabling iterated composition without threshold loss. -/
theorem composePCPP_isLinearRobustPCPP [Fintype Q_in]
    {α_out α_in : ℝ} (hα_in : 0 ≤ α_in)
    (hout : IsLinearRobustPCPP V_out L α_out)
    (hin : ∀ r_out, IsLinearRobustPCPP (V_in r_out) (V_out.acceptSet r_out) α_in) :
    IsLinearRobustPCPP (composePCPP V_out V_in) L (α_out * α_in) where
  complete := composePCPP_complete hout.complete fun r_out a ha => (hin r_out).complete a ha
  linearRobustSound x π := by
    let π_out : P_out → Γ := π ∘ Sum.inl
    let π_in : R_out → P_in → Γ := fun r_out p_in => π (.inr (r_out, p_in))
    rw [expectedLocalDist_composePCPP]
    calc α_out * α_in * relDistToSet L x
        = α_in * (α_out * relDistToSet L x) := by ring
      _ ≤ α_in * V_out.expectedLocalDist (Sum.elim x π_out) :=
          mul_le_mul_of_nonneg_left (hout.linearRobustSound x π_out) hα_in
      _ = 𝔼 r_out : R_out, α_in * V_out.localDist (Sum.elim x π_out) r_out := by
          rw [LocalTest.expectedLocalDist, mul_expect]
      _ ≤ 𝔼 r_out : R_out,
            (V_in r_out).expectedLocalDist
              (Sum.elim (V_out.view (Sum.elim x π_out) r_out) (π_in r_out)) :=
          expect_le_expect fun r_out _ => (hin r_out).linearRobustSound _ (π_in r_out)

end CompositionTheorems

end Composition

/-! ### Code-encoded robustification of local tests and constraint graphs -/

section CodeRobustification

variable {P R Q Γ M β V E α : Type*}

open Classical in
/-- Nearest-codeword decoder for an encoding `E : Γ → M → β`: returns a symbol `γ : Γ` minimizing
`hammingDist w (E γ)`. -/
noncomputable def nearestDecode [Fintype M] [DecidableEq β] [Nonempty Γ]
    (E : Γ → M → β) (w : M → β) : Γ :=
  (Nat.sInf_mem (s := {d : ℕ | ∃ γ : Γ, hammingDist w (E γ) = d})
    ⟨hammingDist w (E (Classical.arbitrary Γ)), Classical.arbitrary Γ, rfl⟩).choose

theorem relHammingDist_nearestDecode_le [Fintype M] [DecidableEq β] [Nonempty Γ]
    (E : Γ → M → β) (w : M → β) (γ : Γ) :
    relHammingDist w (E (nearestDecode E w)) ≤ relHammingDist w (E γ) := by
  classical
  have hspec := (Nat.sInf_mem (s := {d : ℕ | ∃ γ : Γ, hammingDist w (E γ) = d})
    ⟨hammingDist w (E (Classical.arbitrary Γ)), Classical.arbitrary Γ, rfl⟩).choose_spec
  unfold relHammingDist
  gcongr
  rw [show hammingDist w (E (nearestDecode E w)) =
      sInf {d : ℕ | ∃ γ : Γ, hammingDist w (E γ) = d} from hspec]
  exact Nat.sInf_le (s := {d : ℕ | ∃ γ : Γ, hammingDist w (E γ) = d}) ⟨γ, rfl⟩

/-- Any codeword distinct from `nearestDecode E w` lies at relative Hamming distance at least
`Δ / 2` from `w`, where `Δ` is a lower bound on the relative minimum distance of `E`. -/
theorem half_mul_le_relHammingDist_of_ne_nearestDecode [Fintype M] [DecidableEq β] [Nonempty Γ]
    {E : Γ → M → β} {Δ : ℝ} (hΔ : ∀ a b, a ≠ b → Δ ≤ relHammingDist (E a) (E b))
    {w : M → β} {γ : Γ} (hγ : γ ≠ nearestDecode E w) :
    Δ / 2 ≤ relHammingDist w (E γ) := by
  have hdist := hΔ (nearestDecode E w) γ hγ.symm
  have htri := relHammingDist_triangle (E (nearestDecode E w)) w (E γ)
  rw [relHammingDist_comm (E (nearestDecode E w)) w] at htri
  have hmin := relHammingDist_nearestDecode_le E w γ
  linarith

/-- Encode every symbol of a `LocalTest P R Q Γ` using an encoding `E : Γ → M → β`: on random
string `r`, the encoded test reads all `Q × M` positions of the queried blocks and accepts when the
blocks are codewords of an accepting `Q`-tuple. -/
def encodeLocalTest (T : LocalTest P R Q Γ) (E : Γ → M → β) :
    LocalTest (P × M) R (Q × M) β where
  query r qm := (T.query r qm.1, qm.2)
  Accepts r a := ∃ u : Q → Γ, T.Accepts r u ∧ a = fun qm => E (u qm.1) qm.2

/-- Completeness of `encodeLocalTest`: encoding a passing proof yields a passing encoded proof. -/
theorem passes_encodeLocalTest (T : LocalTest P R Q Γ) (E : Γ → M → β)
    {π : P → Γ} {r : R} (h : T.Passes π r) :
    (encodeLocalTest T E).Passes (fun pm => E (π pm.1) pm.2) r :=
  ⟨T.view π r, h, rfl⟩

/-- Pointwise robust soundness of `encodeLocalTest`: whenever the nearest-codeword decoding `π*`
fails `T` on random string `r`, the local view distance of `π` on `r` is at least `Δ / (2 |Q|)`.
-/
theorem div_two_mul_card_le_localDist_encodeLocalTest [Fintype Q] [Fintype M] [DecidableEq β]
    [Nonempty Γ] [Nonempty Q]
    (T : LocalTest P R Q Γ) {E : Γ → M → β} {Δ : ℝ} (hΔ1 : Δ ≤ 1)
    (hΔ : ∀ a b, a ≠ b → Δ ≤ relHammingDist (E a) (E b))
    (π : P × M → β) {r : R}
    (hfail : ¬ T.Passes (fun p => nearestDecode E fun m => π (p, m)) r) :
    Δ / (2 * Fintype.card Q) ≤ (encodeLocalTest T E).localDist π r := by
  set πstar : P → Γ := fun p => nearestDecode E fun m => π (p, m)
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hQ1 : (1 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
  rcases ((encodeLocalTest T E).acceptSet r).eq_empty_or_nonempty with hemp | hne
  · rw [LocalTest.localDist, hemp, relDistToSet_empty]
    rw [div_le_one (by positivity)]
    linarith
  · obtain ⟨a, ⟨u, hu, rfl⟩, hdist⟩ := exists_relDistToSet_eq hne ((encodeLocalTest T E).view π r)
    rw [LocalTest.localDist, hdist, relHammingDist_prod]
    have hne_u : ∃ q₀ : Q, u q₀ ≠ πstar (T.query r q₀) := by
      by_contra! hall
      exact hfail (by
        have heq : (fun q => πstar (T.query r q)) = u := funext fun q => (hall q).symm
        simpa [LocalTest.Passes, heq] using hu)
    obtain ⟨q₀, hq₀⟩ := hne_u
    have hq₀_dist : Δ / 2 ≤ relHammingDist (fun m => π (T.query r q₀, m)) (E (u q₀)) :=
      half_mul_le_relHammingDist_of_ne_nearestDecode hΔ hq₀
    rw [Fintype.expect_eq_sum_div_card]
    have hsum : Δ / 2 ≤ ∑ q : Q, relHammingDist (fun m => π (T.query r q, m)) (E (u q)) :=
      hq₀_dist.trans (single_le_sum (f := fun q =>
        relHammingDist (fun m => π (T.query r q, m)) (E (u q)))
        (fun q _ => relHammingDist_nonneg _ _) (mem_univ q₀))
    calc Δ / (2 * Fintype.card Q) = (Δ / 2) / Fintype.card Q := by ring
      _ ≤ (∑ q : Q, relHammingDist (fun m => π (T.query r q, m)) (E (u q))) / Fintype.card Q :=
          div_le_div_of_nonneg_right hsum hQ.le

/-- **Expected robust soundness of `encodeLocalTest`**: encoding symbols of a `|Q|`-query local
test with a code of relative distance `Δ ∈ [0, 1]` yields expected local view distance at least
`Δ / (2 |Q|)` times the rejection probability of the nearest-codeword decoding. -/
theorem mul_one_sub_acceptProb_le_expectedLocalDist_encodeLocalTest
    [Fintype R] [Fintype Q] [Fintype M] [DecidableEq β] [Nonempty Γ] [Nonempty R] [Nonempty Q]
    (T : LocalTest P R Q Γ) {E : Γ → M → β} {Δ : ℝ} (hΔ1 : Δ ≤ 1)
    (hΔ : ∀ a b, a ≠ b → Δ ≤ relHammingDist (E a) (E b)) (π : P × M → β) :
    (Δ / (2 * Fintype.card Q)) * (1 - T.acceptProb (fun p => nearestDecode E fun m => π (p, m))) ≤
      (encodeLocalTest T E).expectedLocalDist π := by
  classical
  set πstar : P → Γ := fun p => nearestDecode E fun m => π (p, m)
  rw [LocalTest.expectedLocalDist, LocalTest.acceptProb]
  conv_lhs => arg 2; arg 1; rw [← Fintype.expect_const (ι := R) (1 : ℝ)]
  rw [← expect_sub_distrib, mul_expect]
  refine expect_le_expect fun r _ => ?_
  by_cases hr : T.Passes πstar r
  · simp only [hr, ite_true, sub_self, mul_zero]
    exact (encodeLocalTest T E).localDist_nonneg π r
  · simp only [hr, ite_false, sub_zero, mul_one]
    exact div_two_mul_card_le_localDist_encodeLocalTest T hΔ1 hΔ π hr

namespace ConstraintGraph

/-- View a constraint graph `G` as a 2-query local test on labellings `V → α`. -/
def toLocalTest (G : ConstraintGraph V E α) : LocalTest V E (Fin 2) α where
  query e b := G.ends e b
  Accepts e σ := G.rel e (σ 0) (σ 1)

theorem passes_toLocalTest_iff (G : ConstraintGraph V E α) (σ : V → α) (e : E) :
    G.toLocalTest.Passes σ e ↔ G.Satisfies σ e :=
  Iff.rfl

theorem one_sub_acceptProb_toLocalTest [Fintype E] [Nonempty E]
    (G : ConstraintGraph V E α) (σ : V → α) :
    1 - G.toLocalTest.acceptProb σ = G.unsatFrac σ := by
  classical
  rw [← G.expect_mem_unsatEdges, LocalTest.acceptProb]
  conv_lhs => arg 1; rw [← Fintype.expect_const (ι := E) (1 : ℝ)]
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun e _ => ?_
  simp only [ConstraintGraph.mem_unsatEdges, passes_toLocalTest_iff]
  split_ifs <;> norm_num

/-- **Code-encoded local test of a constraint graph**: encode every vertex label in `α` by
`E_code : α → M → β`; on a random edge `e`, read both endpoint blocks (`Fin 2 × M` queries) and
accept when they are codewords of labels satisfying `G.rel e`. -/
def encodedTest (G : ConstraintGraph V E α) (E_code : α → M → β) :
    LocalTest (V × M) E (Fin 2 × M) β :=
  encodeLocalTest G.toLocalTest E_code

/-- Completeness of `ConstraintGraph.encodedTest`: encoding a satisfying labelling passes on every
edge. -/
theorem passes_encodedTest (G : ConstraintGraph V E α) (E_code : α → M → β)
    {σ : V → α} {e : E} (he : G.Satisfies σ e) :
    (G.encodedTest E_code).Passes (fun vm => E_code (σ vm.1) vm.2) e :=
  passes_encodeLocalTest G.toLocalTest E_code he

/-- Every edge violated by the nearest-codeword decoding has local view distance at least `Δ / 4`.
-/
theorem div_four_le_localDist_encodedTest [Fintype M] [DecidableEq β] [Nonempty α]
    (G : ConstraintGraph V E α) {E_code : α → M → β} {Δ : ℝ} (hΔ1 : Δ ≤ 1)
    (hΔ : ∀ a b, a ≠ b → Δ ≤ relHammingDist (E_code a) (E_code b))
    (π : V × M → β) {e : E}
    (he : ¬ G.Satisfies (fun v => nearestDecode E_code fun m => π (v, m)) e) :
    Δ / 4 ≤ (G.encodedTest E_code).localDist π e := by
  have h := div_two_mul_card_le_localDist_encodeLocalTest G.toLocalTest hΔ1 hΔ π he
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at h
  exact h

/-- **Expected robust soundness of `ConstraintGraph.encodedTest`**: independent of the alphabet
size `|α|`, the expected local view distance is at least `(Δ / 4) * G.unsatVal`. -/
theorem mul_unsatVal_le_expectedLocalDist_encodedTest [Fintype E] [Fintype M] [DecidableEq β]
    [Nonempty α] (G : ConstraintGraph V E α) {E_code : α → M → β} {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hΔ : ∀ a b, a ≠ b → Δ ≤ relHammingDist (E_code a) (E_code b)) (π : V × M → β) :
    (Δ / 4) * G.unsatVal ≤ (G.encodedTest E_code).expectedLocalDist π := by
  rcases isEmpty_or_nonempty E with hE | hNE
  · simp [ConstraintGraph.unsatVal, ConstraintGraph.unsatFrac, LocalTest.expectedLocalDist]
  have h := mul_one_sub_acceptProb_le_expectedLocalDist_encodeLocalTest G.toLocalTest hΔ1 hΔ π
  rw [one_sub_acceptProb_toLocalTest] at h
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at h
  exact (mul_le_mul_of_nonneg_left (G.unsatVal_le _) (by positivity)).trans h

open Classical in
/-- **Threshold robust soundness of `ConstraintGraph.encodedTest`**: at least a `G.unsatVal`
fraction of edges have local view distance at least `Δ / 4`. -/
theorem unsatVal_le_dens_localDist_encodedTest [Fintype E] [Fintype M] [DecidableEq β]
    [Nonempty α] (G : ConstraintGraph V E α) {E_code : α → M → β} {Δ : ℝ} (hΔ1 : Δ ≤ 1)
    (hΔ : ∀ a b, a ≠ b → Δ ≤ relHammingDist (E_code a) (E_code b)) (π : V × M → β) :
    G.unsatVal ≤ (dens {e : E | Δ / 4 ≤ (G.encodedTest E_code).localDist π e} : ℝ) := by
  rcases isEmpty_or_nonempty E with hE | hNE
  · simp [ConstraintGraph.unsatVal, ConstraintGraph.unsatFrac, Finset.dens]
  set σ : V → α := fun v => nearestDecode E_code fun m => π (v, m)
  refine (G.unsatVal_le σ).trans ?_
  rw [← G.expect_mem_unsatEdges, ← Fintype.expect_boole]
  refine expect_le_expect fun e _ => ?_
  by_cases he : e ∈ G.unsatEdges σ
  · have hdist : Δ / 4 ≤ (G.encodedTest E_code).localDist π e :=
      G.div_four_le_localDist_encodedTest hΔ1 hΔ π (ConstraintGraph.mem_unsatEdges.mp he)
    simp [he, hdist]
  · simp only [he, ite_false]
    split_ifs <;> norm_num

/-- The zero-input satisfiability language of a constraint graph `G` over alphabet `β`: nonempty
(containing the unique empty word) iff `G.Satisfiable`. -/
abbrev satLang (G : ConstraintGraph V E α) (β : Type*) : Set (Empty → β) :=
  { _x | G.Satisfiable }

/-- Lifting `G.encodedTest E_code` to a zero-input `PCPPVerifier` gives a linearly robust PCPP for
`G.satLang β` with slope `(Δ / 4) * G.unsatVal`. -/
theorem isLinearRobustPCPP_encodedTest [Fintype E] [Fintype M] [DecidableEq β] [Nonempty α]
    (G : ConstraintGraph V E α) {E_code : α → M → β} {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hΔ : ∀ a b, a ≠ b → Δ ≤ relHammingDist (E_code a) (E_code b)) :
    IsLinearRobustPCPP ((G.encodedTest E_code).map (Sum.inr : V × M → Empty ⊕ V × M))
      (G.satLang β) ((Δ / 4) * G.unsatVal) where
  complete _ hsat := by
    obtain ⟨σ, hσ⟩ := hsat
    exact ⟨fun vm => E_code (σ vm.1) vm.2, fun e => G.passes_encodedTest E_code (hσ e)⟩
  linearRobustSound x π := by
    rw [LocalTest.expectedLocalDist_map]
    by_cases hsat : G.Satisfiable
    · have hmem : x ∈ G.satLang β := hsat
      rw [relDistToSet_eq_zero_of_mem hmem, mul_zero]
      exact (G.encodedTest E_code).expectedLocalDist_nonneg _
    · have hemp : G.satLang β = ∅ := Set.eq_empty_of_forall_notMem fun _ h => hsat h
      rw [hemp, relDistToSet_empty, mul_one]
      exact G.mul_unsatVal_le_expectedLocalDist_encodedTest hΔ0 hΔ1 hΔ π

/-- Lifting `G.encodedTest E_code` to a zero-input `PCPPVerifier` gives a threshold-robust PCPP
for `G.satLang β` with local threshold `Δ / 4` and probability `G.unsatVal`. -/
theorem isThresholdRobustPCPP_encodedTest [Fintype E] [Fintype M] [DecidableEq β] [Nonempty α]
    (G : ConstraintGraph V E α) {E_code : α → M → β} {Δ : ℝ} (hΔ1 : Δ ≤ 1)
    (hΔ : ∀ a b, a ≠ b → Δ ≤ relHammingDist (E_code a) (E_code b)) :
    IsThresholdRobustPCPP ((G.encodedTest E_code).map (Sum.inr : V × M → Empty ⊕ V × M))
      (G.satLang β) 1 (Δ / 4) G.unsatVal where
  complete _ hsat := by
    obtain ⟨σ, hσ⟩ := hsat
    exact ⟨fun vm => E_code (σ vm.1) vm.2, fun e => G.passes_encodedTest E_code (hσ e)⟩
  thresholdSound _ _ π := by
    convert G.unsatVal_le_dens_localDist_encodedTest hΔ1 hΔ π
    rfl

end ConstraintGraph

end CodeRobustification

/-! ### Concrete instantiations: Hadamard LTC, 17-query Hadamard PCPP, and composed PCPPs -/

section ConcreteInstantiations

open BitString HadamardTester

section HadamardLTC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hadamard code has relative minimum distance `1 / 2`. -/
theorem isRelMinDist_range_hadamardCode :
    IsRelMinDist (Set.range (hadamardCode (ι := ι))) (1 / 2) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  have hne : x ≠ y := fun h => hxy (congrArg hadamardCode h)
  have htwo := two_mul_hammingDist_hadamardCode hne
  have hpos : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  rw [relHammingDist, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    div_le_div_iff₀ (by norm_num) hpos]
  have htwoR : (2 : ℝ) * hammingDist (hadamardCode x) (hadamardCode y) = 2 ^ Fintype.card ι := by
    exact_mod_cast htwo
  linarith

/-- **The Hadamard code with the 3-query BLR linearity test is a `1`-strong LTC.** -/
theorem isStrongLTC_blrTest :
    IsStrongLTC (blrTest ι) (Set.range (hadamardCode (ι := ι))) 1 where
  complete := by
    rintro _ ⟨x, rfl⟩ ω
    exact ((blrTest ι).acceptProb_eq_one_iff).mp
      (by rw [acceptProb_blrTest, blrAcceptance_hadamardCode]) ω
  strongSound f := by
    rw [one_mul, acceptProb_blrTest]
    obtain ⟨x, hx⟩ := exists_hammingDist_hadamardCode_le_of_le_blrAcceptance
      (f := f) (ε := 1 - blrAcceptance f) (by linarith)
    have hcard : (Fintype.card (ι → Bool) : ℝ) = 2 ^ Fintype.card ι := by
      simp
    have hle : relDistToSet (Set.range (hadamardCode (ι := ι))) f ≤
        relHammingDist f (hadamardCode x) := relDistToSet_le_relHammingDist ⟨x, rfl⟩
    rw [relHammingDist, hcard] at hle
    exact hle.trans hx

/-- **The Hadamard code with the 3-query BLR test is a `(1 / 3)`-strong robust LTC.** -/
theorem isStrongRobustLTC_blrTest :
    IsStrongRobustLTC (blrTest ι) (Set.range (hadamardCode (ι := ι))) (1 / 3) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    (isStrongLTC_blrTest (ι := ι)).toIsStrongRobustLTC

/-- The Hadamard code with the BLR test is a `(δ, δ)`-LTC for every `0 ≤ δ ≤ 1`. -/
theorem isLTC_blrTest {δ : ℝ} (hδ : δ ≤ 1) :
    IsLTC (blrTest ι) (Set.range (hadamardCode (ι := ι))) δ δ := by
  simpa only [one_mul] using (isStrongLTC_blrTest (ι := ι)).toIsLTC zero_le_one hδ

end HadamardLTC

section HadamardPCPP

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The **long-code encoded binary constraint language** for a constraint `C : α → α → Prop`:
pairs of long-code tables encoding labels `(σ 0, σ 1)` satisfying `C`. -/
def encodedConstraintLang (C : α → α → Prop) : Set (Fin 2 × (α → Bool) → Bool) :=
  {x | ∃ σ : Fin 2 → α, C (σ 0) (σ 1) ∧ x = fun p => longCode (σ p.1) p.2}

/-- The Hadamard assignment tester's `inputDist` equals the relative Hamming distance on the
input positions `Fin 2 × (α → Bool)`. -/
theorem inputDist_eq_relHammingDist (x : Fin 2 × (α → Bool) → Bool)
    (π : LinPos α ⊕ QuadPos α → Bool) (σ : Fin 2 → α) :
    inputDist (Sum.elim x π) σ = relHammingDist x (fun p => longCode (σ p.1) p.2) := by
  rw [relHammingDist_prod, inputDist]
  refine expect_congr rfl fun b _ => ?_
  rw [relHammingDist, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rfl

/-- **Concrete 17-query linearly sound PCPP**: the Hadamard assignment tester `hadamardTester C`
is a `(1 / 28)`-linear PCPP for `encodedConstraintLang C`, unconditionally on `C` (whether
satisfiable or unsatisfiable). -/
theorem isLinearPCPP_hadamardTester (C : α → α → Prop) :
    IsLinearPCPP (hadamardTester C) (encodedConstraintLang C) (1 / 28) where
  complete x hx := by
    obtain ⟨σ, hσ, rfl⟩ := hx
    refine ⟨Sum.elim (hadamardCode (oneHot σ)) (hadamardCode (tensor (oneHot σ) (oneHot σ))),
      fun ω => ?_⟩
    exact passes_honestProof hσ ω
  linearSound x π := by
    by_cases hC : ∃ a b, C a b
    · obtain ⟨σ, hσ, hle⟩ := exists_inputDist_div_le_one_sub_acceptProb hC (Sum.elim x π)
      have hdist : relDistToSet (encodedConstraintLang C) x ≤ inputDist (Sum.elim x π) σ := by
        rw [inputDist_eq_relHammingDist]
        exact relDistToSet_le_relHammingDist ⟨σ, hσ, rfl⟩
      linarith
    · push Not at hC
      have hemp : encodedConstraintLang C = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨σ, hσ, _⟩ =>
        hC (σ 0) (σ 1) hσ
      rw [hemp, relDistToSet_empty, mul_one]
      exact one_div_le_one_sub_acceptProb_of_forall_not hC (Sum.elim x π)

/-- **Concrete 17-query linearly robust PCPP**: `hadamardTester C` is a `(1 / 476)`-linearly robust
PCPP for `encodedConstraintLang C`. -/
theorem isLinearRobustPCPP_hadamardTester (C : α → α → Prop) :
    IsLinearRobustPCPP (hadamardTester C) (encodedConstraintLang C) (1 / 476) := by
  have h := (isLinearPCPP_hadamardTester C).toIsLinearRobustPCPP
  norm_num only [card_query, Nat.cast_ofNat] at h
  exact h

/-- `hadamardTester C` is a `(δ, δ / 28)`-PCPP for `encodedConstraintLang C` for every `δ ≤ 1`. -/
theorem isPCPP_hadamardTester (C : α → α → Prop) {δ : ℝ} (hδ : δ ≤ 1) :
    IsPCPP (hadamardTester C) (encodedConstraintLang C) δ (δ / 28) := by
  simpa only [one_div_mul_eq_div] using
    (isLinearPCPP_hadamardTester C).toIsPCPP (by norm_num) hδ

/-- `hadamardTester C` is a `(δ, δ / 476)`-robust PCPP for `encodedConstraintLang C` for every
`δ ≤ 1`. -/
theorem isRobustPCPP_hadamardTester (C : α → α → Prop) {δ : ℝ} (hδ : δ ≤ 1) :
    IsRobustPCPP (hadamardTester C) (encodedConstraintLang C) δ (δ / 476) := by
  simpa only [one_div_mul_eq_div] using
    (isLinearRobustPCPP_hadamardTester C).toIsRobustPCPP (by norm_num) hδ

/-- Distinct long-code codewords have relative Hamming distance `1 / 2`. -/
theorem half_le_relHammingDist_longCode {a b : α} (hab : a ≠ b) :
    (1 / 2 : ℝ) ≤ relHammingDist (longCode a) (longCode b) := by
  rw [longCode_eq_hadamardCode, longCode_eq_hadamardCode]
  exact isRelMinDist_range_hadamardCode _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ fun heq => by
    have h1 := congrFun (hadamardCode_injective heq) a
    simp [hab, Bool.zero_eq_false] at h1

end HadamardPCPP

section EndToEndComposition

variable {V E α : Type*} [Fintype α] [DecidableEq α]

namespace ConstraintGraph

/-- **End-to-end composed 17-query robust PCPP for any constraint graph `G`**: composes the
long-code encoded robust outer verifier `(G.encodedTest longCode).map Sum.inr` with the 17-query
Hadamard inner PCPP `hadamardTester (G.rel e)` on every edge `e`. -/
noncomputable def composedHadamardPCPP (G : ConstraintGraph V E α) :
    PCPPVerifier Empty
      ((V × (α → Bool)) ⊕ (E × (LinPos α ⊕ QuadPos α))) (E × Rand α) Query Bool :=
  composePCPP ((G.encodedTest longCode).map (Sum.inr : V × (α → Bool) → Empty ⊕ V × (α → Bool)))
    (fun e => hadamardTester (G.rel e))

/-- The composed verifier makes `17` queries, independently of `V`, `E`, and `α`. -/
theorem card_query_composedHadamardPCPP : Fintype.card Query = 17 :=
  card_query

/-- **Standard soundness of end-to-end composed PCPP**: obtained directly from
`composePCPP_isLinearPCPP_of_linearRobust_linear`, giving soundness `(1 / 224) * G.unsatVal`. -/
theorem isLinearPCPP_composedHadamardPCPP [Fintype E] [Nonempty E] [Nonempty α]
    (G : ConstraintGraph V E α) :
    IsLinearPCPP G.composedHadamardPCPP (G.satLang Bool)
      ((1 / 224) * G.unsatVal) := by
  have hout := G.isLinearRobustPCPP_encodedTest (E_code := longCode) (Δ := 1 / 2)
    (by norm_num) (by norm_num) (fun _ _ h => half_le_relHammingDist_longCode h)
  have hcomp := composePCPP_isLinearPCPP_of_linearRobust_linear (by norm_num) hout
    (fun e => isLinearPCPP_hadamardTester (G.rel e))
  have hcoef : ((1 / 2 : ℝ) / 4) * G.unsatVal * (1 / 28) = (1 / 224) * G.unsatVal := by ring
  rw [hcoef] at hcomp
  exact hcomp

/-- **Robust soundness of end-to-end composed PCPP**: obtained directly from
`composePCPP_isLinearRobustPCPP`, giving expected robust soundness `(1 / 3808) * G.unsatVal`. -/
theorem isLinearRobustPCPP_composedHadamardPCPP [Fintype E] [Nonempty α]
    (G : ConstraintGraph V E α) :
    IsLinearRobustPCPP G.composedHadamardPCPP (G.satLang Bool)
      ((1 / 3808) * G.unsatVal) := by
  have hout := G.isLinearRobustPCPP_encodedTest (E_code := longCode) (Δ := 1 / 2)
    (by norm_num) (by norm_num) (fun _ _ h => half_le_relHammingDist_longCode h)
  have hcomp := composePCPP_isLinearRobustPCPP (by norm_num) hout
    (fun e => isLinearRobustPCPP_hadamardTester (G.rel e))
  have hcoef : ((1 / 2 : ℝ) / 4) * G.unsatVal * (1 / 476) = (1 / 3808) * G.unsatVal := by ring
  rw [hcoef] at hcomp
  exact hcomp

/-- Standard `(1, (1 / 224) * G.unsatVal)`-PCPP guarantee for `G.composedHadamardPCPP`. -/
theorem isPCPP_composedHadamardPCPP [Fintype E] [Nonempty E] [Nonempty α]
    (G : ConstraintGraph V E α) :
    IsPCPP G.composedHadamardPCPP (G.satLang Bool) 1
      ((1 / 224) * G.unsatVal) := by
  have h := (G.isLinearPCPP_composedHadamardPCPP).toIsPCPP
    (mul_nonneg (by norm_num) G.unsatVal_nonneg) le_rfl
  simpa only [mul_one] using h

/-- Robust `(1, (1 / 3808) * G.unsatVal)`-PCPP guarantee for `G.composedHadamardPCPP`. -/
theorem isRobustPCPP_composedHadamardPCPP [Fintype E] [Nonempty α]
    (G : ConstraintGraph V E α) :
    IsRobustPCPP G.composedHadamardPCPP (G.satLang Bool) 1
      ((1 / 3808) * G.unsatVal) := by
  have h := (G.isLinearRobustPCPP_composedHadamardPCPP).toIsRobustPCPP
    (mul_nonneg (by norm_num) G.unsatVal_nonneg) le_rfl
  simpa only [mul_one] using h

/-- Zero-loss constraint-graph soundness corollary for `G.composedHadamardPCPP`: when `G` is
unsatisfiable, every labelling of the composed constraint graph violates at least a
`(1 / 3808) * G.unsatVal` fraction of edges. -/
theorem unsatVal_le_unsatFrac_composedHadamardPCPP [Fintype E] [Nonempty α]
    (G : ConstraintGraph V E α) (hunsat : ¬ G.Satisfiable)
    (A : (Empty ⊕ (V × (α → Bool)) ⊕ (E × (LinPos α ⊕ QuadPos α))) ⊕ (E × Rand α) →
      Bool × (Query → Bool)) :
    (1 / 3808) * G.unsatVal ≤ G.composedHadamardPCPP.toConstraintGraph.unsatFrac A := by
  have hfar : IsFar (G.satLang Bool) 1 (fun i => LocalTest.proofOf A (.inl i)) :=
    fun _ hy => absurd hy hunsat
  have hrob := (G.isRobustPCPP_composedHadamardPCPP).robustSound _ hfar
    (fun p => LocalTest.proofOf A (.inr p))
  have heq : Sum.elim (fun i => LocalTest.proofOf A (.inl i))
      (fun p => LocalTest.proofOf A (.inr p)) = LocalTest.proofOf A := by
    funext s
    cases s <;> rfl
  rw [heq] at hrob
  exact hrob.trans (G.composedHadamardPCPP.expectedLocalDist_le_unsatFrac A)

end ConstraintGraph

end EndToEndComposition

/-! ### Non-vacuity witnesses: concrete satisfiable and unsatisfiable constraint graphs -/

section ConcreteWitnesses

/-- A concrete satisfiable 2-coloring constraint graph: one inequality edge between two vertices.
-/
def exampleSatGraph : ConstraintGraph (Fin 2) Unit Bool where
  src _ := 0
  dst _ := 1
  rel _ a b := a ≠ b

theorem satisfiable_exampleSatGraph : exampleSatGraph.Satisfiable :=
  ⟨fun i => decide (i = 0), fun () => by simp [ConstraintGraph.Satisfies, exampleSatGraph]⟩

/-- Positive non-vacuity witness: `exampleSatGraph.composedHadamardPCPP` admits a composed proof
accepted on every random string. -/
theorem exists_passes_composedHadamardPCPP_exampleSatGraph :
    ∃ π, ∀ r, exampleSatGraph.composedHadamardPCPP.Passes (Sum.elim Empty.elim π) r :=
  (exampleSatGraph.isRobustPCPP_composedHadamardPCPP).complete Empty.elim
    satisfiable_exampleSatGraph

/-- A concrete unsatisfiable 2-coloring constraint graph: a triangle on `Fin 3` with inequality
constraints on all three edges. -/
def exampleTriangleGraph : ConstraintGraph (Fin 3) (Fin 3) Bool where
  src e := e
  dst e := ⟨(e.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  rel _ a b := a ≠ b

theorem one_div_three_le_unsatFrac_exampleTriangleGraph (σ : Fin 3 → Bool) :
    (1 / 3 : ℝ) ≤ exampleTriangleGraph.unsatFrac σ := by
  have hex : ∃ e : Fin 3, ¬ exampleTriangleGraph.Satisfies σ e := by
    by_contra! h
    have h0 : σ 0 ≠ σ 1 := h 0
    have h1 : σ 1 ≠ σ 2 := h 1
    have h2 : σ 2 ≠ σ 0 := h 2
    cases ha : σ 0 <;> cases hb : σ 1 <;> cases hc : σ 2 <;> simp_all
  obtain ⟨e, he⟩ := hex
  have hmem : e ∈ exampleTriangleGraph.unsatEdges σ := ConstraintGraph.mem_unsatEdges.mpr he
  have hcard : 1 ≤ #(exampleTriangleGraph.unsatEdges σ) := Finset.one_le_card.mpr ⟨e, hmem⟩
  rw [ConstraintGraph.unsatFrac, Fintype.card_fin]
  have hcardR : (1 : ℝ) ≤ #(exampleTriangleGraph.unsatEdges σ) := by exact_mod_cast hcard
  linarith

theorem one_div_three_le_unsatVal_exampleTriangleGraph :
    (1 / 3 : ℝ) ≤ exampleTriangleGraph.unsatVal := by
  obtain ⟨σ, hσ⟩ := exampleTriangleGraph.exists_unsatFrac_eq_unsatVal
  rw [← hσ]
  exact one_div_three_le_unsatFrac_exampleTriangleGraph σ

theorem not_satisfiable_exampleTriangleGraph : ¬ exampleTriangleGraph.Satisfiable := by
  intro hsat
  have h0 : exampleTriangleGraph.unsatVal = 0 :=
    exampleTriangleGraph.unsatVal_eq_zero_iff.mpr hsat
  linarith [one_div_three_le_unsatVal_exampleTriangleGraph]

/-- Negative non-vacuity witness (standard soundness): every composed proof for
`exampleTriangleGraph` is rejected with probability at least `1 / 672`. -/
theorem soundness_composedHadamardPCPP_exampleTriangleGraph
    (π : (Fin 3 × (Bool → Bool)) ⊕ (Fin 3 × (LinPos Bool ⊕ QuadPos Bool)) → Bool) :
    (1 / 672 : ℝ) ≤ 1 - exampleTriangleGraph.composedHadamardPCPP.acceptProb
      (Sum.elim Empty.elim π) := by
  have hfar : IsFar (exampleTriangleGraph.satLang Bool) 1 Empty.elim :=
    fun _ hy => absurd hy not_satisfiable_exampleTriangleGraph
  have hs := (exampleTriangleGraph.isPCPP_composedHadamardPCPP).sound Empty.elim hfar π
  linarith [one_div_three_le_unsatVal_exampleTriangleGraph]

/-- Negative non-vacuity witness (robust soundness): every composed proof for
`exampleTriangleGraph` has expected local view distance at least `1 / 11424`. -/
theorem robustSoundness_composedHadamardPCPP_exampleTriangleGraph
    (π : (Fin 3 × (Bool → Bool)) ⊕ (Fin 3 × (LinPos Bool ⊕ QuadPos Bool)) → Bool) :
    (1 / 11424 : ℝ) ≤ exampleTriangleGraph.composedHadamardPCPP.expectedLocalDist
      (Sum.elim Empty.elim π) := by
  have hfar : IsFar (exampleTriangleGraph.satLang Bool) 1 Empty.elim :=
    fun _ hy => absurd hy not_satisfiable_exampleTriangleGraph
  have hr := (exampleTriangleGraph.isRobustPCPP_composedHadamardPCPP).robustSound Empty.elim hfar π
  linarith [one_div_three_le_unsatVal_exampleTriangleGraph]

end ConcreteWitnesses

end ConcreteInstantiations

end Cslib.PCP
