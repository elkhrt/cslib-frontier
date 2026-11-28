/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.LocalTest
public import CslibFrontier.Computability.PCP.TwoProverGame
public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decodable PCPs and Low-Error Two-Query PCP Composition

This module develops the mathematical theory of **decodable probabilistically checkable proofs**
(`dPCP`s), **robust PCPs**, **two-query projection games**, and **modular outer-inner composition**
achieving sub-constant soundness error without hitting the `1 / 2` barrier of naive consistency
checking.

## Overview

1. **Relative Agreement and List-Agreement Bounds**: For words on any finite coordinate type `ι`,
   `relAgr` measures coordinatewise relative agreement (complementary to relative Hamming distance),
   `setAgr` measures maximum agreement with a finite set of words, and `coordConsistentProb`
   measures the probability that a coordinate agrees with some member of a finite list `S`.
   `coordConsistentProb_le_card_mul_setAgr` establishes `Pr_j[s_j ∈ S_j] ≤ |S| · agr(s, S)`
   without division by zero, paired with a sharp diagonal family `diagList` achieving exact
   equality for every list size `L ≥ 1`.
2. **Robust PCP Verifiers on `Cslib.PCP.LocalTest`**: Extends `Cslib.PCP.LocalTest` with robust
   local agreement (`LocalTest.robustAgr`, `LocalTest.maxRobustAgr`) and proof-regularity
   (`LocalTest.IsProofRegular`, `LocalTest.IsValidIncidence`). Standard acceptance probability is
   dominated by robust agreement (`LocalTest.acceptProb_le_robustAgr`), while `nonConstantFourTest`
   witnesses the strict gap (`acceptProb = 0`, `robustAgr = 3 / 4`).
3. **Two-Query Projection Games and Exact Equivalence**: Defines pure-data bipartite projection
   games `ProjectionGame` with left/right regularity, the trivial right-degree lower bound
   `1 / D ≤ val`, an exact value isomorphism with `Cslib.PCP.TwoProverGame` on simple bipartite
   graphs, and exact syntactic equivalences in both directions between left-regular projection
   games and robust `LocalTest` verifiers (along with the empty-accepting-views separation witness
   `alwaysRejectTest`).
4. **Decodable PCPs, Functional `dPCP`s, and `1 / 2` Barriers**: Defines pure-data `PCPDecoder`
   with standard and robust list-decoding soundness (`PCPDecoder.HasStandardSoundness`,
   `PCPDecoder.HasRobustSoundness`), unsatisfiable empty-list collapse, functional `dPCP`
   soundness via witness-evaluation maps and the concatenated witness-relation reduction, and two
   explicit `≥ 1 / 2` barriers explaining why naive outer-query and two-view consistency
   compositions cannot achieve low error.
5. **Modular Composition (`composeLocalTest`) and Non-Vacuity Witnesses**: Composes a proof-regular
   outer `LocalTest` with a robust `PCPDecoder` by running the inner decoder across all incident
   outer probes sharing inner randomness and checking agreement on a single decoded symbol. Proves
   exact proof-degree preservation (independent of outer degree), completeness preservation
   (`acceptProb = 1` and `robustAgr = 1`), and the additive-multiplicative robust soundness bound
   `robustAgr ≤ δ + L · Δ` uniformly for all `L : ℕ`. Includes concrete non-vacuity witnesses built
   from `Cslib.BitString.hadamardCode` (`L = 1`, soundness `≤ 1 / 2`) and a multi-witness `L = 2`
   list-decoding composition (`Δ = 1 / 3`, composed soundness `≤ 2 / 3 < 1`).
6. **Projection-Game Reductions and Iterated Amplification Schedule**: Formalizes expander degree
   reduction using `Cslib.RotationMap` (`val ≤ I.val + λ`), Johnson list-decoding and block-code
   alphabet reduction (`val ≤ I.val + 3 η`, instantiated on `Cslib.BitString.hadamardCode`),
   combined reduction (`val ≤ I.val + 3 η + λ`), side-flip (`val ≤ I.val`), four-step
   biregularization (`(d² k, d)`-biregular with `val ≤ I.val + 2 λ + 3 η`), and the cube-root
   iterated error schedule `ε₀ ^ (3⁻¹ ^ i)` with `< (3 / 2) L₀` geometric randomness overhead.

## Main definitions

* `Cslib.PCP.relAgr`, `Cslib.PCP.setAgr`, `Cslib.PCP.coordConsistentProb`: coordinatewise
  relative agreement, set agreement, and list-consistency probability.
* `Cslib.PCP.LocalTest.robustAgr`, `Cslib.PCP.LocalTest.maxRobustAgr`,
  `Cslib.PCP.LocalTest.IsProofRegular`, `Cslib.PCP.LocalTest.IsValidIncidence`: robust soundness
  and proof-regularity for `Cslib.PCP.LocalTest`.
* `Cslib.PCP.ProjectionGame`, `Cslib.PCP.LeftRegProjectionGame`: two-query projection games and
  their left-regular presentation.
* `Cslib.PCP.PCPDecoder`: local PCP decoder supporting both coordinate and functional list
  decoding.
* `Cslib.PCP.composeLocalTest`: modular outer-inner composition of a proof-regular `LocalTest` with
  a `PCPDecoder`.
* `Cslib.PCP.ProjectionGame.degreeReduce`, `Cslib.PCP.ProjectionGame.alphabetReduce`,
  `Cslib.PCP.ProjectionGame.reduced`, `Cslib.PCP.ProjectionGame.flipRightRegular`: projection-game
  transformations for degree reduction, alphabet reduction, and biregularization.
* `Cslib.PCP.iterError`: cube-root iterated soundness error schedule.

## Main results

* `Cslib.PCP.coordConsistentProb_le_card_mul_setAgr`, `Cslib.PCP.diagList_list_agreement_sharp`:
  list-agreement bound and exact diagonal sharpness.
* `Cslib.PCP.LocalTest.acceptProb_le_robustAgr`, `Cslib.PCP.nonConstantFourTest_soundness_gap`:
  standard-versus-robust soundness hierarchy and separation.
* `Cslib.PCP.ProjectionGame.one_div_le_val_of_rightDeg_le`,
  `Cslib.PCP.ProjectionGame.value_toTwoProverGame`: right-degree value lower bound and exact
  equivalence with `Cslib.PCP.TwoProverGame`.
* `Cslib.PCP.LocalTest.val_toProjectionGame`,
  `Cslib.PCP.LeftRegProjectionGame.maxRobustAgr_toLocalTest`: exact equivalence between robust
  `LocalTest` verifiers and left-regular projection games.
* `Cslib.PCP.naiveConsistencyCompose_half_barrier`, `Cslib.PCP.twoViewConsistency_half_barrier`:
  `1 / 2` soundness barriers for naive consistency compositions.
* `Cslib.PCP.isProofRegular_composeLocalTest`, `Cslib.PCP.composeLocalTest_complete`,
  `Cslib.PCP.robustAgr_composeLocalTest_le`: proof-degree preservation, completeness preservation,
  and `δ + L · Δ` robust soundness of modular `dPCP` composition.
* `Cslib.PCP.hadamard2Bit_composition_witness`, `Cslib.PCP.multiWitness_L2_composition_witness`:
  concrete non-vacuity witnesses for `L = 1` (Hadamard code) and `L = 2` list-decoding composition.
* `Cslib.PCP.PCPDecoder.functional_of_concatWitnessRel`: reduction of functional `dPCP`s to
  coordinate `dPCP`s on the concatenated witness relation.
* `Cslib.PCP.ProjectionGame.degreeReduce_spec`, `Cslib.PCP.ProjectionGame.alphabetReduce_spec`,
  `Cslib.PCP.ProjectionGame.biregularize_spec`: completeness, regularity, and soundness bounds for
  projection-game transformations.
* `Cslib.PCP.iterError_delta_balance`, `Cslib.PCP.geometric_randomness_overhead`: soundness
  balancing and geometric randomness bound for iterated low-error composition.
-/

@[expose] public section

namespace Cslib.PCP

open Finset
open scoped BigOperators

/-! ## 1. Relative String Agreement, Set Agreement, and List-Agreement Bound -/

/-- Relative coordinatewise agreement `Pr_{j : ι}[x j = y j]` between two words over `α`,
defined to be `0` when `ι` is empty. -/
noncomputable def relAgr {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) : ℝ :=
  if Fintype.card ι = 0 then 0
  else (#(univ.filter fun j : ι => x j = y j) : ℝ) / Fintype.card ι

/-- Relative agreement vanishes on an empty index type. -/
theorem relAgr_of_isEmpty {ι α : Type*} [Fintype ι] [IsEmpty ι] [DecidableEq α]
    (x y : ι → α) : relAgr x y = 0 := by
  simp [relAgr, Fintype.card_eq_zero]

/-- Relative agreement is nonnegative. -/
theorem relAgr_nonneg {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    0 ≤ relAgr x y := by
  unfold relAgr
  split_ifs
  · norm_num
  · positivity

/-- Relative agreement is at most `1`. -/
theorem relAgr_le_one {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    relAgr x y ≤ 1 := by
  unfold relAgr
  split_ifs with h0
  · norm_num
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast (card_filter_le (univ : Finset ι) _).trans_eq card_univ

/-- Every word on a nonempty index type agrees with itself with probability `1`. -/
theorem relAgr_self {ι α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq α] (x : ι → α) :
    relAgr x x = 1 := by
  have hne : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  unfold relAgr
  rw [ite_eq_right hne]
  simp [ne_of_gt hpos]

/-- Relative agreement is symmetric. -/
theorem relAgr_comm {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    relAgr x y = relAgr y x := by
  unfold relAgr
  split_ifs
  · rfl
  · refine congrArg (fun s : Finset ι => (s.card : ℝ) / Fintype.card ι) ?_
    ext j
    simp [eq_comm]

/-- Relative agreement and relative Hamming distance sum to `1` on a nonempty index type. -/
theorem relAgr_add_hammingDist_div {ι α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq α]
    (x y : ι → α) : relAgr x y + (hammingDist x y : ℝ) / Fintype.card ι = 1 := by
  have hne : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  unfold relAgr
  rw [ite_eq_right hne, ← add_div, div_eq_one_iff_eq (ne_of_gt hpos)]
  exact_mod_cast card_filter_eq_add_hammingDist x y

/-- Relative agreement on a product index type `ι₁ × ι₂` equals the uniform average over `ι₁` of
the block relative agreements on `ι₂`. -/
theorem relAgr_prod {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    [DecidableEq α] (x y : ι₁ × ι₂ → α) :
    relAgr x y =
      (∑ k : ι₁, relAgr (fun t : ι₂ => x (k, t)) (fun t : ι₂ => y (k, t))) /
        Fintype.card ι₁ := by
  have h1 : Fintype.card ι₁ ≠ 0 := Fintype.card_ne_zero
  have h2 : Fintype.card ι₂ ≠ 0 := Fintype.card_ne_zero
  have h12 : Fintype.card (ι₁ × ι₂) ≠ 0 := Fintype.card_ne_zero
  unfold relAgr
  rw [ite_eq_right h12]
  simp only [ite_eq_right h2]
  have hcard :
      #(univ.filter fun p : ι₁ × ι₂ => x p = y p) =
        ∑ k : ι₁, #(univ.filter fun t : ι₂ => x (k, t) = y (k, t)) := by
    simp only [card_filter, Fintype.sum_prod_type]
  have hreal :
      (#(univ.filter fun p : ι₁ × ι₂ => x p = y p) : ℝ) =
        ∑ k : ι₁, (#(univ.filter fun t : ι₂ => x (k, t) = y (k, t)) : ℝ) := by
    exact_mod_cast hcard
  have hmul : (Fintype.card (ι₁ × ι₂) : ℝ) = (Fintype.card ι₂ : ℝ) * Fintype.card ι₁ := by
    rw [Fintype.card_prod, Nat.cast_mul, mul_comm]
  rw [hreal, hmul, ← div_div, sum_div]

/-- Maximum relative agreement `max_{y ∈ S} relAgr x y` between a word `x` and a finite set of
words `S`, defined to be `0` when `S = ∅`. -/
noncomputable def setAgr {ι α : Type*} [Fintype ι] [DecidableEq α]
    (x : ι → α) (S : Finset (ι → α)) : ℝ :=
  if h : S.Nonempty then S.sup' h (fun y => relAgr x y) else 0

/-- Agreement with the empty set is `0`. -/
@[simp]
theorem setAgr_empty {ι α : Type*} [Fintype ι] [DecidableEq α] (x : ι → α) :
    setAgr x (∅ : Finset (ι → α)) = 0 := by
  simp [setAgr]

/-- Set agreement is nonnegative. -/
theorem setAgr_nonneg {ι α : Type*} [Fintype ι] [DecidableEq α]
    (x : ι → α) (S : Finset (ι → α)) : 0 ≤ setAgr x S := by
  unfold setAgr
  split_ifs with h
  · obtain ⟨y, hy⟩ := h
    exact (relAgr_nonneg x y).trans (le_sup' (fun z => relAgr x z) hy)
  · norm_num

/-- Set agreement is at most `1`. -/
theorem setAgr_le_one {ι α : Type*} [Fintype ι] [DecidableEq α]
    (x : ι → α) (S : Finset (ι → α)) : setAgr x S ≤ 1 := by
  unfold setAgr
  split_ifs with h
  · rw [sup'_le_iff]
    intro y _
    exact relAgr_le_one x y
  · norm_num

/-- Agreement with any member of `S` is at most the set agreement with `S`. -/
theorem relAgr_le_setAgr {ι α : Type*} [Fintype ι] [DecidableEq α]
    (x : ι → α) {S : Finset (ι → α)} {y : ι → α} (hy : y ∈ S) :
    relAgr x y ≤ setAgr x S := by
  have hne : S.Nonempty := ⟨y, hy⟩
  unfold setAgr
  rw [dite_eq_left hne]
  exact le_sup' (fun z => relAgr x z) hy

/-- Upper-bound characterization of `setAgr` against a nonnegative threshold. -/
theorem setAgr_le_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    (x : ι → α) (S : Finset (ι → α)) {c : ℝ} (hc : 0 ≤ c) :
    setAgr x S ≤ c ↔ ∀ y ∈ S, relAgr x y ≤ c := by
  unfold setAgr
  split_ifs with h
  · exact sup'_le_iff h (fun y => relAgr x y)
  · rw [not_nonempty_iff_eq_empty] at h
    subst h
    simp [hc]

/-- On a nonempty finite set `S`, set agreement is attained by some member of `S`. -/
theorem exists_mem_eq_setAgr {ι α : Type*} [Fintype ι] [DecidableEq α]
    (x : ι → α) {S : Finset (ι → α)} (hS : S.Nonempty) :
    ∃ y ∈ S, setAgr x S = relAgr x y := by
  unfold setAgr
  rw [dite_eq_left hS]
  exact exists_mem_eq_sup' hS (fun z => relAgr x z)

/-- Set agreement is monotone in the target set. -/
theorem setAgr_mono {ι α : Type*} [Fintype ι] [DecidableEq α]
    (x : ι → α) {S₁ S₂ : Finset (ι → α)} (hsub : S₁ ⊆ S₂) :
    setAgr x S₁ ≤ setAgr x S₂ :=
  (setAgr_le_iff x S₁ (setAgr_nonneg x S₂)).2 fun _ hy => relAgr_le_setAgr x (hsub hy)

/-- Coordinate projection `{w j | w ∈ S}` of a finite set of words onto coordinate `j`. -/
def coordProjSet {ι α : Type*} [DecidableEq α] (S : Finset (ι → α)) (j : ι) : Finset α :=
  S.image (fun w => w j)

/-- Membership in `coordProjSet S j`. -/
@[simp]
theorem mem_coordProjSet_iff {ι α : Type*} [DecidableEq α]
    (S : Finset (ι → α)) (j : ι) (a : α) :
    a ∈ coordProjSet S j ↔ ∃ w ∈ S, w j = a :=
  mem_image

/-- Coordinatewise list-consistency probability `Pr_{j : ι}[s j ∈ coordProjSet S j]`. -/
noncomputable def coordConsistentProb {ι α : Type*} [Fintype ι] [DecidableEq α]
    (s : ι → α) (S : Finset (ι → α)) : ℝ :=
  if Fintype.card ι = 0 then 0
  else (#(univ.filter fun j : ι => s j ∈ coordProjSet S j) : ℝ) / Fintype.card ι

/-- Coordinatewise list-consistency probability is nonnegative. -/
theorem coordConsistentProb_nonneg {ι α : Type*} [Fintype ι] [DecidableEq α]
    (s : ι → α) (S : Finset (ι → α)) : 0 ≤ coordConsistentProb s S := by
  unfold coordConsistentProb
  split_ifs
  · norm_num
  · positivity

/-- **List-agreement bound** (division-free form): for every word `s` and finite list `S`
(including `S = ∅` and empty `ι`), `Pr_j[s_j ∈ S_j] ≤ |S| · agr(s, S)`. -/
theorem coordConsistentProb_le_card_mul_setAgr {ι α : Type*} [Fintype ι] [DecidableEq α]
    (s : ι → α) (S : Finset (ι → α)) :
    coordConsistentProb s S ≤ (S.card : ℝ) * setAgr s S := by
  classical
  unfold coordConsistentProb
  split_ifs with h0
  · exact mul_nonneg (Nat.cast_nonneg _) (setAgr_nonneg s S)
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hsub :
        (univ.filter fun j : ι => s j ∈ coordProjSet S j) ⊆
          S.biUnion fun w => univ.filter fun j : ι => s j = w j := by
      intro j hj
      rw [mem_filter] at hj
      obtain ⟨w, hw, hwj⟩ := (mem_coordProjSet_iff S j (s j)).1 hj.2
      exact mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨mem_univ j, hwj.symm⟩⟩
    have hcard :
        (#(univ.filter fun j : ι => s j ∈ coordProjSet S j) : ℝ) ≤
          ∑ w ∈ S, (#(univ.filter fun j : ι => s j = w j) : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    calc
      (#(univ.filter fun j : ι => s j ∈ coordProjSet S j) : ℝ) / Fintype.card ι
        ≤ (∑ w ∈ S, (#(univ.filter fun j : ι => s j = w j) : ℝ)) / Fintype.card ι :=
          div_le_div_of_nonneg_right hcard hpos.le
      _ = ∑ w ∈ S, relAgr s w := by
          rw [sum_div]
          exact sum_congr rfl fun w _ => by simp [relAgr, h0]
      _ ≤ ∑ _w ∈ S, setAgr s S := sum_le_sum fun w hw => relAgr_le_setAgr s hw
      _ = (S.card : ℝ) * setAgr s S := by simp

/-- List-agreement bound with an explicit upper bound `|S| ≤ L`. -/
theorem coordConsistentProb_le_mul_setAgr {ι α : Type*} [Fintype ι] [DecidableEq α]
    (s : ι → α) (S : Finset (ι → α)) {L : ℕ} (hCard : S.card ≤ L) :
    coordConsistentProb s S ≤ (L : ℝ) * setAgr s S :=
  (coordConsistentProb_le_card_mul_setAgr s S).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (setAgr_nonneg s S))

/-- List-agreement bound in division form for nonempty lists:
`|S|⁻¹ · Pr_j[s_j ∈ S_j] ≤ agr(s, S)`. -/
theorem inv_card_mul_coordConsistentProb_le_setAgr {ι α : Type*} [Fintype ι] [DecidableEq α]
    (s : ι → α) {S : Finset (ι → α)} (hne : S.Nonempty) :
    (S.card : ℝ)⁻¹ * coordConsistentProb s S ≤ setAgr s S := by
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hne.card_pos
  calc
    (S.card : ℝ)⁻¹ * coordConsistentProb s S
      ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ) * setAgr s S) :=
        mul_le_mul_of_nonneg_left (coordConsistentProb_le_card_mul_setAgr s S)
          (inv_nonneg.mpr hpos.le)
    _ = setAgr s S := inv_mul_cancel_left₀ (ne_of_gt hpos) _

/-- Diagonal witness word over `Fin (L + 1)` agreeing with the all-zero word solely at `m`. -/
def diagWord (L : ℕ) (m j : Fin L) : Fin (L + 1) :=
  if j = m then 0 else Fin.last L

/-- Diagonal list `{diagWord L m | m : Fin L}` of cardinality `L`. -/
def diagList (L : ℕ) : Finset (Fin L → Fin (L + 1)) :=
  univ.image (diagWord L)

/-- **Sharpness of the list-agreement bound**: for every `L ≥ 1`, `diagList L` has cardinality `L`,
coordinate consistency `1`, and set agreement `1 / L` with the all-zero word, achieving equality
in `coordConsistentProb_le_card_mul_setAgr`. -/
theorem diagList_list_agreement_sharp {L : ℕ} (hL : 1 ≤ L) :
    let zeroWord : Fin L → Fin (L + 1) := fun _ => 0
    (diagList L).card = L ∧
      coordConsistentProb zeroWord (diagList L) = 1 ∧
      setAgr zeroWord (diagList L) = 1 / (L : ℝ) ∧
      coordConsistentProb zeroWord (diagList L) =
        ((diagList L).card : ℝ) * setAgr zeroWord (diagList L) := by
  intro zeroWord
  have hneL : L ≠ 0 := by omega
  have hposL : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hinj : Function.Injective (diagWord L) := by
    intro m₁ m₂ heq
    have hm := congrFun heq m₁
    unfold diagWord at hm
    simp only [↓reduceIte] at hm
    by_contra hne
    rw [ite_eq_right hne] at hm
    have hv := congrArg Fin.val hm
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  have hcard : (diagList L).card = L := by
    rw [diagList, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hprob : coordConsistentProb zeroWord (diagList L) = 1 := by
    unfold coordConsistentProb
    rw [Fintype.card_fin, ite_eq_right hneL]
    have hall : (univ.filter fun j : Fin L => zeroWord j ∈ coordProjSet (diagList L) j) = univ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, iff_true, mem_coordProjSet_iff]
      exact ⟨diagWord L j, mem_image.2 ⟨j, mem_univ j, rfl⟩, by simp [diagWord, zeroWord]⟩
    rw [hall, card_univ, Fintype.card_fin, div_self (ne_of_gt hposL)]
  have hper : ∀ m : Fin L, relAgr zeroWord (diagWord L m) = 1 / (L : ℝ) := by
    intro m
    unfold relAgr
    rw [Fintype.card_fin, ite_eq_right hneL]
    have hfilt : (univ.filter fun j : Fin L => zeroWord j = diagWord L m j) = {m} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      unfold diagWord
      constructor
      · intro h
        by_contra hjm
        rw [ite_eq_right hjm] at h
        have hv := congrArg Fin.val h
        simp only [zeroWord, Fin.val_zero, Fin.val_last] at hv
        omega
      · rintro rfl
        simp [zeroWord]
    rw [hfilt, card_singleton, Nat.cast_one]
  have hset : setAgr zeroWord (diagList L) = 1 / (L : ℝ) := by
    let m0 : Fin L := ⟨0, hL⟩
    have hm0 : diagWord L m0 ∈ diagList L := mem_image.2 ⟨m0, mem_univ m0, rfl⟩
    apply le_antisymm
    · rw [setAgr_le_iff _ _ (by positivity)]
      intro w hw
      obtain ⟨m, _, rfl⟩ := mem_image.1 hw
      exact le_of_eq (hper m)
    · rw [← hper m0]
      exact relAgr_le_setAgr zeroWord hm0
  refine ⟨hcard, hprob, hset, ?_⟩
  rw [hprob, hcard, hset, mul_one_div_cancel (ne_of_gt hposL)]

/-! ## 2. Robust PCP Verifiers and Proof-Regularity on `Cslib.PCP.LocalTest` -/

namespace LocalTest

variable {P R Q Γ : Type*} (T : LocalTest P R Q Γ)

/-- Local proof view `j ↦ π (T.query r j)` read by `T` on random coins `r`. -/
def localView (π : P → Γ) (r : R) : Q → Γ :=
  fun j => π (T.query r j)

open Classical in
/-- Finite set of accepting local views `{w : Q → Γ | T.Accepts r w}` on coins `r`. -/
noncomputable def acceptingViews [Fintype Q] [Fintype Γ] [DecidableEq Γ] (r : R) :
    Finset (Q → Γ) :=
  univ.filter fun w : Q → Γ => T.Accepts r w

/-- A local view lies in `T.acceptingViews r` iff `T.Accepts r w`. -/
@[simp]
theorem mem_acceptingViews [Fintype Q] [Fintype Γ] [DecidableEq Γ] (r : R) (w : Q → Γ) :
    w ∈ T.acceptingViews r ↔ T.Accepts r w := by
  classical
  simp [acceptingViews]

/-- Robust agreement `E_r[agr(T.localView π r, T.acceptingViews r)]` of `T` on proof `π`. -/
noncomputable def robustAgr [Fintype R] [Fintype Q] [Fintype Γ] [DecidableEq Γ]
    (π : P → Γ) : ℝ :=
  if Fintype.card R = 0 then 0
  else (∑ r : R, setAgr (T.localView π r) (T.acceptingViews r)) / Fintype.card R

/-- Robust agreement is nonnegative. -/
theorem robustAgr_nonneg [Fintype R] [Fintype Q] [Fintype Γ] [DecidableEq Γ]
    (π : P → Γ) : 0 ≤ T.robustAgr π := by
  unfold robustAgr
  split_ifs
  · norm_num
  · exact div_nonneg (sum_nonneg fun _ _ => setAgr_nonneg _ _) (Nat.cast_nonneg _)

/-- Robust agreement is at most `1`. -/
theorem robustAgr_le_one [Fintype R] [Fintype Q] [Fintype Γ] [DecidableEq Γ]
    (π : P → Γ) : T.robustAgr π ≤ 1 := by
  unfold robustAgr
  split_ifs with h0
  · norm_num
  · have hpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    calc
      ∑ r : R, setAgr (T.localView π r) (T.acceptingViews r)
        ≤ ∑ _r : R, (1 : ℝ) := sum_le_sum fun r _ => setAgr_le_one _ _
      _ = Fintype.card R := by simp

/-- Maximum robust agreement `max_{π : P → Γ} T.robustAgr π` over all proofs. -/
noncomputable def maxRobustAgr [Fintype P] [DecidableEq P] [Fintype R] [Fintype Q]
    [Fintype Γ] [Nonempty Γ] [DecidableEq Γ] : ℝ :=
  univ.sup' univ_nonempty fun π : P → Γ => T.robustAgr π

/-- Every proof's robust agreement is bounded by `maxRobustAgr`. -/
theorem robustAgr_le_maxRobustAgr [Fintype P] [DecidableEq P] [Fintype R] [Fintype Q]
    [Fintype Γ] [Nonempty Γ] [DecidableEq Γ] (π : P → Γ) :
    T.robustAgr π ≤ T.maxRobustAgr :=
  le_sup' (fun π' : P → Γ => T.robustAgr π') (mem_univ π)

/-- Upper-bound characterization of `maxRobustAgr`. -/
theorem maxRobustAgr_le_iff [Fintype P] [DecidableEq P] [Fintype R] [Fintype Q]
    [Fintype Γ] [Nonempty Γ] [DecidableEq Γ] (c : ℝ) :
    T.maxRobustAgr ≤ c ↔ ∀ π : P → Γ, T.robustAgr π ≤ c := by
  unfold maxRobustAgr
  rw [sup'_le_iff]
  exact ⟨fun h π => h π (mem_univ _), fun h π _ => h π⟩

/-- **Standard-versus-robust hierarchy**: whenever the query index type is nonempty, standard
acceptance probability is at most robust agreement. -/
theorem acceptProb_le_robustAgr [Fintype R] [Fintype Q] [Nonempty Q]
    [Fintype Γ] [DecidableEq Γ] (π : P → Γ) :
    T.acceptProb π ≤ T.robustAgr π := by
  classical
  rw [acceptProb_eq_card_div]
  unfold robustAgr
  split_ifs with h0
  · simp [h0]
  · have hpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    refine div_le_div_of_nonneg_right ?_ hpos.le
    rw [card_filter, Nat.cast_sum]
    refine sum_le_sum fun r _ => ?_
    split_ifs with hpass
    · have hmem : T.localView π r ∈ T.acceptingViews r :=
        (T.mem_acceptingViews r _).2 hpass
      simpa only [Nat.cast_one, relAgr_self] using relAgr_le_setAgr (T.localView π r) hmem
    · simpa only [Nat.cast_zero] using setAgr_nonneg (T.localView π r) (T.acceptingViews r)

/-- Perfect standard acceptance implies perfect robust agreement. -/
theorem robustAgr_eq_one_of_acceptProb_eq_one [Fintype R] [Fintype Q] [Nonempty Q]
    [Fintype Γ] [DecidableEq Γ] {π : P → Γ} (hAcc : T.acceptProb π = 1) :
    T.robustAgr π = 1 :=
  le_antisymm (T.robustAgr_le_one π) (hAcc ▸ T.acceptProb_le_robustAgr π)

/-- Probe incidence set `{(r, j) | T.query r j = p}` of proof position `p`. -/
def probeIncidence [Fintype R] [Fintype Q] [DecidableEq P] (p : P) : Finset (R × Q) :=
  univ.filter fun rj : R × Q => T.query rj.1 rj.2 = p

/-- Membership in `probeIncidence`. -/
@[simp]
theorem mem_probeIncidence [Fintype R] [Fintype Q] [DecidableEq P] (p : P) (rj : R × Q) :
    rj ∈ T.probeIncidence p ↔ T.query rj.1 rj.2 = p := by
  simp [probeIncidence]

/-- Coins whose query window touches proof position `p`. -/
def windowCoins [Fintype R] [Fintype Q] [DecidableEq P] (p : P) : Finset R :=
  univ.filter fun r : R => ∃ j : Q, T.query r j = p

/-- Proof-regularity predicate: every proof position has exact probe incidence degree `D`. -/
def IsProofRegular [Fintype R] [Fintype Q] [DecidableEq P] (D : ℕ) : Prop :=
  ∀ p : P, (T.probeIncidence p).card = D

/-- Handshaking identity summing probe incidences over all proof positions. -/
theorem sum_card_probeIncidence [Fintype P] [DecidableEq P] [Fintype R] [Fintype Q] :
    (∑ p : P, (T.probeIncidence p).card) = Fintype.card R * Fintype.card Q := by
  unfold probeIncidence
  have h := card_eq_sum_card_fiberwise
    (f := fun rj : R × Q => T.query rj.1 rj.2)
    (s := (univ : Finset (R × Q))) (t := (univ : Finset P)) (fun _ _ => mem_univ _)
  simpa [Fintype.card_prod] using h.symm

/-- For a `D`-proof-regular test, `|P| · D = |R| · |Q|`. -/
theorem card_pos_mul_eq_of_isProofRegular [Fintype P] [DecidableEq P] [Fintype R] [Fintype Q]
    {D : ℕ} (hReg : T.IsProofRegular D) :
    Fintype.card P * D = Fintype.card R * Fintype.card Q := by
  rw [← T.sum_card_probeIncidence, sum_congr rfl fun p _ => hReg p, sum_const, card_univ,
    smul_eq_mul]

/-- When every coin's query map is injective (no repeated queries within a window), `windowCoins`
and `probeIncidence` have the same cardinality at every proof position. -/
theorem card_windowCoins_eq_card_probeIncidence_of_injective
    [Fintype R] [Fintype Q] [DecidableEq P]
    (hInj : ∀ r : R, Function.Injective (T.query r)) (p : P) :
    (T.windowCoins p).card = (T.probeIncidence p).card := by
  symm
  refine card_bij (fun rj _ => rj.1) ?_ ?_ ?_
  · intro rj hrj
    rw [mem_probeIncidence] at hrj
    exact mem_filter.2 ⟨mem_univ _, rj.2, hrj⟩
  · intro rj₁ hrj₁ rj₂ hrj₂ heq
    rw [mem_probeIncidence] at hrj₁ hrj₂
    refine Prod.ext heq (hInj rj₁.1 ?_)
    rw [hrj₁, ← hrj₂, heq]
  · intro r hr
    obtain ⟨j, hj⟩ := (mem_filter.1 hr).2
    exact ⟨(r, j), (T.mem_probeIncidence p _).2 hj, rfl⟩

/-- Certificate that `inc : P → DIdx → R × Q` enumerates the incident `(r, j)` probes of every
proof position `p` bijectively. -/
def IsValidIncidence {DIdx : Type*} (inc : P → DIdx → R × Q) : Prop :=
  (∀ (p : P) (k : DIdx), T.query (inc p k).1 (inc p k).2 = p) ∧
    Function.Bijective (fun pk : P × DIdx => inc pk.1 pk.2)

/-- Every `D`-proof-regular `LocalTest` admits a valid incidence bijection
`inc : P → Fin D → R × Q`. -/
theorem exists_validIncidence_of_isProofRegular [DecidableEq P]
    [Fintype R] [Fintype Q] {D : ℕ} (hReg : T.IsProofRegular D) :
    ∃ inc : P → Fin D → R × Q, T.IsValidIncidence inc := by
  have heqv : ∀ p : P, Nonempty (Fin D ≃ { rj : R × Q // rj ∈ T.probeIncidence p }) := by
    intro p
    have hcard : Fintype.card { rj : R × Q // rj ∈ T.probeIncidence p } = Fintype.card (Fin D) := by
      rw [Fintype.card_coe, Fintype.card_fin, hReg p]
    exact ⟨(Fintype.equivOfCardEq hcard).symm⟩
  let e : ∀ p : P, Fin D ≃ { rj : R × Q // rj ∈ T.probeIncidence p } :=
    fun p => Classical.choice (heqv p)
  let inc : P → Fin D → R × Q := fun p k => (e p k).1
  refine ⟨inc, fun p k => (T.mem_probeIncidence p _).1 (e p k).2, ?_, ?_⟩
  · rintro ⟨p₁, k₁⟩ ⟨p₂, k₂⟩ heq
    dsimp only at heq
    have hp₁ : T.query (inc p₁ k₁).1 (inc p₁ k₁).2 = p₁ := (T.mem_probeIncidence p₁ _).1 (e p₁ k₁).2
    have hp₂ : T.query (inc p₂ k₂).1 (inc p₂ k₂).2 = p₂ := (T.mem_probeIncidence p₂ _).1 (e p₂ k₂).2
    have hp : p₁ = p₂ := by rw [← hp₁, ← hp₂, heq]
    subst hp
    exact Prod.ext rfl ((e p₁).injective (Subtype.ext heq))
  · intro rj
    let p := T.query rj.1 rj.2
    have hm : rj ∈ T.probeIncidence p := (T.mem_probeIncidence p rj).2 rfl
    refine ⟨(p, (e p).symm ⟨rj, hm⟩), ?_⟩
    change (e p ((e p).symm ⟨rj, hm⟩)).1 = rj
    simp

end LocalTest

/-- A 4-query test on a 1-bit proof accepting iff its four repeated reads are not all equal. -/
def nonConstantFourTest : LocalTest (Fin 1) Unit (Fin 4) Bool where
  query := fun _ _ => 0
  Accepts := fun _ w => ¬(w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3)

/-- **Strict gap between standard and robust soundness**: `nonConstantFourTest` has standard
acceptance probability `0` on every proof, yet robust agreement `3 / 4` on every proof. -/
theorem nonConstantFourTest_soundness_gap :
    (∀ π : Fin 1 → Bool, nonConstantFourTest.acceptProb π = 0) ∧
      (∀ π : Fin 1 → Bool, nonConstantFourTest.robustAgr π = 3 / 4) ∧
      nonConstantFourTest.maxRobustAgr = 3 / 4 := by
  have hAcc : ∀ π : Fin 1 → Bool, nonConstantFourTest.acceptProb π = 0 := by
    intro π
    rw [LocalTest.acceptProb_eq_card_div]
    simp [LocalTest.Passes, nonConstantFourTest]
  have hRob : ∀ π : Fin 1 → Bool, nonConstantFourTest.robustAgr π = 3 / 4 := by
    intro π
    unfold LocalTest.robustAgr
    simp only [Fintype.card_unit, Nat.one_ne_zero, ↓reduceIte, univ_unique,
      PUnit.default_eq_unit, sum_singleton, Nat.cast_one, div_one]
    let wFlip : Fin 4 → Bool := fun j => if j = 3 then !(π 0) else π 0
    have hwMem : wFlip ∈ nonConstantFourTest.acceptingViews () := by
      rw [LocalTest.mem_acceptingViews]
      dsimp [nonConstantFourTest, wFlip]
      cases π 0 <;> decide
    have hwAgr : relAgr (nonConstantFourTest.localView π ()) wFlip = 3 / 4 := by
      unfold relAgr nonConstantFourTest LocalTest.localView
      simp only [Fintype.card_fin, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
      have hfilt :
          (univ.filter fun j : Fin 4 => π 0 = wFlip j) = ({0, 1, 2} : Finset (Fin 4)) := by
        ext j
        rw [mem_filter]
        dsimp [wFlip]
        cases π 0 <;> fin_cases j <;> decide
      have hc : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
      rw [hfilt, hc]
      norm_num
    apply le_antisymm
    · rw [setAgr_le_iff _ _ (by norm_num)]
      intro w hw
      rw [LocalTest.mem_acceptingViews] at hw
      unfold relAgr nonConstantFourTest LocalTest.localView
      simp only [Fintype.card_fin, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
      have hcard_le : (univ.filter fun j : Fin 4 => π 0 = w j).card ≤ 3 := by
        by_contra hgt
        have h4 : (univ.filter fun j : Fin 4 => π 0 = w j).card = 4 := by
          have hle4 : (univ.filter fun j : Fin 4 => π 0 = w j).card ≤ 4 :=
            (card_filter_le _ _).trans_eq (by simp)
          omega
        have hall4 : (univ.filter fun j : Fin 4 => π 0 = w j) = univ :=
          eq_of_subset_of_card_le (subset_univ _) (by simp [h4])
        have hj : ∀ j : Fin 4, π 0 = w j := fun j => by
          have hm : j ∈ univ.filter (fun j : Fin 4 => π 0 = w j) := by rw [hall4]; exact mem_univ j
          exact (mem_filter.1 hm).2
        exact hw ⟨(hj 0).symm.trans (hj 1), (hj 1).symm.trans (hj 2), (hj 2).symm.trans (hj 3)⟩
      have hreal : ((univ.filter fun j : Fin 4 => π 0 = w j).card : ℝ) ≤ 3 := by
        exact_mod_cast hcard_le
      linarith
    · rw [← hwAgr]
      exact relAgr_le_setAgr _ hwMem
  refine ⟨hAcc, hRob, le_antisymm ?_ ?_⟩
  · rw [nonConstantFourTest.maxRobustAgr_le_iff]
    intro π
    exact le_of_eq (hRob π)
  · rw [← hRob (fun _ => false)]
    exact nonConstantFourTest.robustAgr_le_maxRobustAgr (fun _ => false)

/-! ## 3. Two-Query Projection Games and Exact Equivalence with Robust PCPs -/

/-- A bipartite **two-query projection game** (Label Cover instance): each edge `e : E` joins a
left vertex `leftVert e : U` to a right vertex `rightVert e : V` and carries a projection
`proj e : A → B`. -/
structure ProjectionGame (E U V A B : Type*) where
  /-- Left endpoint of an edge. -/
  leftVert : E → U
  /-- Right endpoint of an edge. -/
  rightVert : E → V
  /-- Projection constraint from the left alphabet to the right alphabet. -/
  proj : E → A → B

namespace ProjectionGame

variable {E U V A B : Type*} (I : ProjectionGame E U V A B)

/-- An edge `e` is satisfied by `(L₁, L₂)` when `proj e (L₁ (leftVert e)) = L₂ (rightVert e)`. -/
def Satisfies (L₁ : U → A) (L₂ : V → B) (e : E) : Prop :=
  I.proj e (L₁ (I.leftVert e)) = L₂ (I.rightVert e)

/-- Number of edges satisfied by `(L₁, L₂)`. -/
def satCount [Fintype E] [DecidableEq B] (L₁ : U → A) (L₂ : V → B) : ℕ :=
  (univ.filter fun e : E => I.proj e (L₁ (I.leftVert e)) = L₂ (I.rightVert e)).card

/-- Fraction of edges satisfied by `(L₁, L₂)` (`1` when there are no edges). -/
noncomputable def satFrac [Fintype E] [DecidableEq B] (L₁ : U → A) (L₂ : V → B) : ℝ :=
  if Fintype.card E = 0 then 1
  else (I.satCount L₁ L₂ : ℝ) / Fintype.card E

/-- Satisfied fraction is nonnegative. -/
theorem satFrac_nonneg [Fintype E] [DecidableEq B] (L₁ : U → A) (L₂ : V → B) :
    0 ≤ I.satFrac L₁ L₂ := by
  unfold satFrac
  split_ifs
  · norm_num
  · positivity

/-- Satisfied fraction is at most `1`. -/
theorem satFrac_le_one [Fintype E] [DecidableEq B] (L₁ : U → A) (L₂ : V → B) :
    I.satFrac L₁ L₂ ≤ 1 := by
  unfold satFrac
  split_ifs with h0
  · norm_num
  · have hpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast (card_filter_le (univ : Finset E) _).trans_eq card_univ

/-- Optimal value `max_{(L₁, L₂)} satFrac L₁ L₂` of a finite projection game. -/
noncomputable def val [Fintype E] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [DecidableEq B] : ℝ :=
  univ.sup' univ_nonempty fun p : (U → A) × (V → B) => I.satFrac p.1 p.2

/-- Every labelling satisfies at most the value of the game. -/
theorem satFrac_le_val [Fintype E] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [DecidableEq B]
    (L₁ : U → A) (L₂ : V → B) : I.satFrac L₁ L₂ ≤ I.val :=
  le_sup' (fun p : (U → A) × (V → B) => I.satFrac p.1 p.2) (mem_univ (L₁, L₂))

/-- Upper-bound characterization of the projection-game value. -/
theorem val_le_iff [Fintype E] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [DecidableEq B] (c : ℝ) :
    I.val ≤ c ↔ ∀ (L₁ : U → A) (L₂ : V → B), I.satFrac L₁ L₂ ≤ c := by
  unfold val
  rw [sup'_le_iff]
  exact ⟨fun h L₁ L₂ => h (L₁, L₂) (mem_univ _), fun h p _ => h p.1 p.2⟩

/-- The optimal value is attained by some labelling pair. -/
theorem exists_optimal_labeling [Fintype E] [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [DecidableEq B] :
    ∃ (L₁ : U → A) (L₂ : V → B), I.satFrac L₁ L₂ = I.val := by
  obtain ⟨p, _, hp⟩ := exists_mem_eq_sup' univ_nonempty
    (fun p : (U → A) × (V → B) => I.satFrac p.1 p.2)
  exact ⟨p.1, p.2, hp.symm⟩

/-- Game value is nonnegative. -/
theorem val_nonneg [Fintype E] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [DecidableEq B] :
    0 ≤ I.val :=
  (I.satFrac_nonneg (fun _ => Classical.arbitrary A) (fun _ => Classical.arbitrary B)).trans
    (I.satFrac_le_val _ _)

/-- Game value is at most `1`. -/
theorem val_le_one [Fintype E] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [DecidableEq B] :
    I.val ≤ 1 :=
  (I.val_le_iff 1).2 fun L₁ L₂ => I.satFrac_le_one L₁ L₂

/-- On a nonempty edge set, value `1` characterizes satisfiability of all edges. -/
theorem val_eq_one_iff [Fintype E] [Nonempty E] [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [DecidableEq B] :
    I.val = 1 ↔ ∃ (L₁ : U → A) (L₂ : V → B), ∀ e : E, I.Satisfies L₁ L₂ e := by
  have hne : Fintype.card E ≠ 0 := Fintype.card_ne_zero
  have hpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro hval
    obtain ⟨L₁, L₂, hopt⟩ := I.exists_optimal_labeling
    rw [hval] at hopt
    unfold satFrac at hopt
    rw [ite_eq_right hne, div_eq_one_iff_eq (ne_of_gt hpos)] at hopt
    have hcard : I.satCount L₁ L₂ = Fintype.card E := by exact_mod_cast hopt
    have hall : (univ.filter fun e : E => I.proj e (L₁ (I.leftVert e)) = L₂ (I.rightVert e)) =
        univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; exact hcard.ge)
    refine ⟨L₁, L₂, fun e => ?_⟩
    have hm : e ∈ univ.filter (fun e : E => I.proj e (L₁ (I.leftVert e)) = L₂ (I.rightVert e)) := by
      rw [hall]; exact mem_univ e
    exact (mem_filter.1 hm).2
  · rintro ⟨L₁, L₂, hall⟩
    apply le_antisymm I.val_le_one
    have h1 : I.satFrac L₁ L₂ = 1 := by
      unfold satFrac satCount
      rw [ite_eq_right hne]
      have hfilt : (univ.filter fun e : E => I.proj e (L₁ (I.leftVert e)) = L₂ (I.rightVert e)) =
          univ := by
        ext e
        have he : I.proj e (L₁ (I.leftVert e)) = L₂ (I.rightVert e) := hall e
        simpa only [mem_filter, mem_univ, true_and, iff_true] using he
      rw [hfilt, card_univ, div_self (ne_of_gt hpos)]
    exact h1 ▸ I.satFrac_le_val L₁ L₂

/-- Edges incident to a left vertex `u`. -/
def leftIncEdges [Fintype E] [DecidableEq U] (u : U) : Finset E :=
  univ.filter fun e : E => I.leftVert e = u

/-- Edges incident to a right vertex `v`. -/
def rightIncEdges [Fintype E] [DecidableEq V] (v : V) : Finset E :=
  univ.filter fun e : E => I.rightVert e = v

/-- Membership in `leftIncEdges`. -/
@[simp]
theorem mem_leftIncEdges [Fintype E] [DecidableEq U] (u : U) (e : E) :
    e ∈ I.leftIncEdges u ↔ I.leftVert e = u := by
  simp [leftIncEdges]

/-- Membership in `rightIncEdges`. -/
@[simp]
theorem mem_rightIncEdges [Fintype E] [DecidableEq V] (v : V) (e : E) :
    e ∈ I.rightIncEdges v ↔ I.rightVert e = v := by
  simp [rightIncEdges]

/-- Degree of a left vertex `u`. -/
def leftDeg [Fintype E] [DecidableEq U] (u : U) : ℕ :=
  (I.leftIncEdges u).card

/-- Degree of a right vertex `v`. -/
def rightDeg [Fintype E] [DecidableEq V] (v : V) : ℕ :=
  (I.rightIncEdges v).card

/-- Sum of left degrees equals the total number of edges. -/
theorem sum_leftDeg [Fintype E] [Fintype U] [DecidableEq U] :
    (∑ u : U, I.leftDeg u) = Fintype.card E := by
  unfold leftDeg leftIncEdges
  have h := card_eq_sum_card_fiberwise (f := I.leftVert)
    (s := (univ : Finset E)) (t := (univ : Finset U)) (fun _ _ => mem_univ _)
  simpa using h.symm

/-- Sum of right degrees equals the total number of edges. -/
theorem sum_rightDeg [Fintype E] [Fintype V] [DecidableEq V] :
    (∑ v : V, I.rightDeg v) = Fintype.card E := by
  unfold rightDeg rightIncEdges
  have h := card_eq_sum_card_fiberwise (f := I.rightVert)
    (s := (univ : Finset E)) (t := (univ : Finset V)) (fun _ _ => mem_univ _)
  simpa using h.symm

/-- Left-regularity predicate. -/
def IsLeftRegular [Fintype E] [DecidableEq U] (dL : ℕ) : Prop :=
  ∀ u : U, I.leftDeg u = dL

/-- Right-regularity predicate. -/
def IsRightRegular [Fintype E] [DecidableEq V] (dR : ℕ) : Prop :=
  ∀ v : V, I.rightDeg v = dR

/-- Biregularity predicate. -/
def IsBiregular [Fintype E] [DecidableEq U] [DecidableEq V] (dL dR : ℕ) : Prop :=
  I.IsLeftRegular dL ∧ I.IsRightRegular dR

/-- **Right-degree lower bound on projection-game value**: in any nonempty projection game of
maximum right degree at most `D ≥ 1`, satisfying one incident edge per active right vertex yields
`1 / D ≤ I.val`, so `I.val ≤ δ` (with `0 < δ`) forces `1 / δ ≤ D`. -/
theorem one_div_le_val_of_rightDeg_le [Fintype E] [Nonempty E]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [DecidableEq B]
    {D : ℕ} (hD : 1 ≤ D) (hMaxDeg : ∀ v : V, I.rightDeg v ≤ D) :
    (1 : ℝ) / D ≤ I.val ∧ (∀ δ : ℝ, 0 < δ → I.val ≤ δ → (1 : ℝ) / δ ≤ D) := by
  classical
  have hBase : (1 : ℝ) / D ≤ I.val := by
    let a₀ : A := Classical.arbitrary A
    let b₀ : B := Classical.arbitrary B
    let L₁ : U → A := fun _ => a₀
    let L₂ : V → B := fun v =>
      if hv : (I.rightIncEdges v).Nonempty then I.proj (Classical.choose hv) a₀ else b₀
    let Vpos : Finset V := univ.filter fun v : V => (I.rightIncEdges v).Nonempty
    have hSumE : Fintype.card E ≤ Vpos.card * D := by
      rw [← I.sum_rightDeg]
      have hsplit : (∑ v : V, I.rightDeg v) = ∑ v ∈ Vpos, I.rightDeg v := by
        symm
        refine sum_subset (subset_univ _) fun v _ hvnot => ?_
        simp only [Vpos, mem_filter, mem_univ, true_and, not_nonempty_iff_eq_empty] at hvnot
        rw [rightDeg, hvnot, card_empty]
      rw [hsplit]
      exact (sum_le_sum fun v _ => hMaxDeg v).trans_eq (by simp)
    have hSatGe : Vpos.card ≤ I.satCount L₁ L₂ := by
      let pickEdge : V → E := fun v =>
        if hv : (I.rightIncEdges v).Nonempty then Classical.choose hv else Classical.arbitrary E
      have hinj : Set.InjOn pickEdge Vpos := by
        intro v₁ hv₁ v₂ hv₂ heq
        have hne₁ : (I.rightIncEdges v₁).Nonempty := (mem_filter.1 hv₁).2
        have hne₂ : (I.rightIncEdges v₂).Nonempty := (mem_filter.1 hv₂).2
        have hr₁ : I.rightVert (pickEdge v₁) = v₁ := by
          dsimp [pickEdge]; rw [dite_eq_left hne₁]
          exact (I.mem_rightIncEdges v₁ _).1 (Classical.choose_spec hne₁)
        have hr₂ : I.rightVert (pickEdge v₂) = v₂ := by
          dsimp [pickEdge]; rw [dite_eq_left hne₂]
          exact (I.mem_rightIncEdges v₂ _).1 (Classical.choose_spec hne₂)
        rw [← hr₁, ← hr₂, heq]
      have hsub :
          Vpos.image pickEdge ⊆
            univ.filter fun e : E => I.proj e (L₁ (I.leftVert e)) = L₂ (I.rightVert e) := by
        intro e he
        obtain ⟨v, hv, rfl⟩ := mem_image.1 he
        have hnev : (I.rightIncEdges v).Nonempty := (mem_filter.1 hv).2
        have hrv : I.rightVert (Classical.choose hnev) = v :=
          (I.mem_rightIncEdges v _).1 (Classical.choose_spec hnev)
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        dsimp [pickEdge, L₁, L₂]
        rw [dite_eq_left hnev, hrv, dite_eq_left hnev]
      calc
        Vpos.card = (Vpos.image pickEdge).card := (card_image_of_injOn hinj).symm
        _ ≤ I.satCount L₁ L₂ := card_le_card hsub
    have hEpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
    have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    have hIne : (Fintype.card E : ℝ) ≤ (I.satCount L₁ L₂ : ℝ) * D := by
      exact_mod_cast hSumE.trans (Nat.mul_le_mul_right D hSatGe)
    have hFrac : (1 : ℝ) / D ≤ I.satFrac L₁ L₂ := by
      unfold satFrac
      rw [ite_eq_right Fintype.card_ne_zero, div_le_div_iff₀ hDpos hEpos]
      linarith
    exact hFrac.trans (I.satFrac_le_val L₁ L₂)
  refine ⟨hBase, fun δ hδ hVal => ?_⟩
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have h1 : (1 : ℝ) / D ≤ δ := hBase.trans hVal
  rw [div_le_iff₀ hDpos] at h1
  rw [div_le_iff₀ hδ]
  linarith

/-- A projection game is simple when no two distinct edges share both endpoints. -/
def IsSimple : Prop :=
  Function.Injective fun e : E => (I.leftVert e, I.rightVert e)

open Classical in
/-- Convert a nonempty projection game into a `Cslib.PCP.TwoProverGame` by sampling a uniformly
random edge and sending its endpoints to the two provers. -/
noncomputable def toTwoProverGame [Fintype E] [Nonempty E] : TwoProverGame U V A B where
  questions := (Probability.PMF.uniformOfFintype E).map fun e => (I.leftVert e, I.rightVert e)
  accepts u v a b := ∃ e : E, I.leftVert e = u ∧ I.rightVert e = v ∧ I.proj e a = b

/-- On a simple bipartite projection game, `toTwoProverGame` preserves every strategy's winning
probability exactly. -/
theorem winProb_toTwoProverGame [Fintype E] [Nonempty E] [DecidableEq B]
    (hSimple : I.IsSimple) (L₁ : U → A) (L₂ : V → B) :
    I.toTwoProverGame.winProb L₁ L₂ = I.satFrac L₁ L₂ := by
  classical
  unfold TwoProverGame.winProb toTwoProverGame
  dsimp only
  rw [PMF.toOuterMeasure_map_apply]
  have hpre :
      ((fun e : E => (I.leftVert e, I.rightVert e)) ⁻¹'
        {q : U × V | ∃ e : E, I.leftVert e = q.1 ∧ I.rightVert e = q.2 ∧
          I.proj e (L₁ q.1) = L₂ q.2}) =
      {e : E | I.proj e (L₁ (I.leftVert e)) = L₂ (I.rightVert e)} := by
    ext e
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e', h1, h2, hproj⟩
      have he : e' = e := hSimple (Prod.ext h1 h2)
      rw [he] at hproj
      exact hproj
    · intro h
      exact ⟨e, rfl, rfl, h⟩
  rw [hpre, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  unfold satFrac satCount
  rw [ite_eq_right Fintype.card_ne_zero]
  rfl

/-- **Exact value equivalence with `Cslib.PCP.TwoProverGame`**: on a simple bipartite projection
game, `I.toTwoProverGame.value = I.val`. -/
theorem value_toTwoProverGame [Fintype E] [Nonempty E] [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [DecidableEq B] (hSimple : I.IsSimple) :
    I.toTwoProverGame.value = I.val := by
  apply le_antisymm
  · obtain ⟨L₁, L₂, hopt⟩ := I.toTwoProverGame.exists_winProb_eq_value
    rw [← hopt, I.winProb_toTwoProverGame hSimple L₁ L₂]
    exact I.satFrac_le_val L₁ L₂
  · rw [I.val_le_iff]
    intro L₁ L₂
    rw [← I.winProb_toTwoProverGame hSimple L₁ L₂]
    exact I.toTwoProverGame.winProb_le_value L₁ L₂

end ProjectionGame

/-! ### Exact Syntactic Equivalence between Robust `LocalTest`s and Left-Regular Projection Games -/

open Classical in
/-- Convert a `LocalTest P R Q Γ` into a `|Q|`-left-regular projection game on `(R, P)` with left
alphabet `Q → Γ` (coerced into `T.acceptingViews r` when nonempty) and right alphabet `Γ`. -/
noncomputable def LocalTest.toProjectionGame {P R Q Γ : Type*} [Fintype Q] [Fintype Γ]
    [DecidableEq Γ] (T : LocalTest P R Q Γ) :
    ProjectionGame (R × Q) R P (Q → Γ) Γ where
  leftVert := Prod.fst
  rightVert := fun rj => T.query rj.1 rj.2
  proj := fun rj w =>
    if h : (T.acceptingViews rj.1).Nonempty then
      (if T.Accepts rj.1 w then w else Classical.choose h) rj.2
    else w rj.2

/-- **Robust `LocalTest` to `ProjectionGame` exact equivalence**: when `Q` is nonempty and every
coin admits at least one accepting local view, `T.toProjectionGame` is `|Q|`-left-regular,
preserves right/proof degrees at every position, and has exact value `T.maxRobustAgr`. -/
theorem LocalTest.val_toProjectionGame {P R Q Γ : Type*}
    [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    (T : LocalTest P R Q Γ) (hAcc : ∀ r : R, (T.acceptingViews r).Nonempty) :
    T.toProjectionGame.IsLeftRegular (Fintype.card Q) ∧
      (∀ p : P, T.toProjectionGame.rightDeg p = (T.probeIncidence p).card) ∧
      T.toProjectionGame.val = T.maxRobustAgr := by
  classical
  have hLReg : T.toProjectionGame.IsLeftRegular (Fintype.card Q) := by
    intro r
    unfold ProjectionGame.leftDeg ProjectionGame.leftIncEdges LocalTest.toProjectionGame
    dsimp only
    have hbij : (univ.filter fun rj : R × Q => rj.1 = r) =
        (univ : Finset Q).image (fun j => (r, j)) := by
      ext ⟨r', j⟩
      simp [eq_comm]
    rw [hbij, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_univ]
  have hRDeg : ∀ p : P, T.toProjectionGame.rightDeg p = (T.probeIncidence p).card := fun _ => rfl
  have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  have hValidMem : ∀ (r : R) (w : Q → Γ),
      (if T.Accepts r w then w else Classical.choose (hAcc r)) ∈ T.acceptingViews r := by
    intro r w
    split_ifs with hp
    · exact (T.mem_acceptingViews r w).2 hp
    · exact Classical.choose_spec (hAcc r)
  have hSatExpand : ∀ (L₁ : R → Q → Γ) (L₂ : P → Γ),
      T.toProjectionGame.satFrac L₁ L₂ =
        (∑ r : R, relAgr (T.localView L₂ r)
          (if T.Accepts r (L₁ r) then L₁ r else Classical.choose (hAcc r))) /
          Fintype.card R := by
    intro L₁ L₂
    unfold ProjectionGame.satFrac ProjectionGame.satCount
    rw [ite_eq_right Fintype.card_ne_zero]
    have hcard_prod : (Fintype.card (R × Q) : ℝ) = (Fintype.card Q : ℝ) * Fintype.card R := by
      rw [Fintype.card_prod, Nat.cast_mul, mul_comm]
    have hcnt_nat :
        (univ.filter fun rj : R × Q =>
          T.toProjectionGame.proj rj (L₁ (T.toProjectionGame.leftVert rj)) =
            L₂ (T.toProjectionGame.rightVert rj)).card =
        ∑ r : R, (univ.filter fun j : Q =>
          T.localView L₂ r j =
            (if T.Accepts r (L₁ r) then L₁ r else Classical.choose (hAcc r)) j).card := by
      simp only [card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
      have hp : T.toProjectionGame.proj (r, j) (L₁ r) =
          (if T.Accepts r (L₁ r) then L₁ r else Classical.choose (hAcc r)) j := by
        unfold LocalTest.toProjectionGame
        dsimp only
        rw [dite_eq_left (hAcc r)]
      change (if T.toProjectionGame.proj (r, j) (L₁ r) = L₂ (T.query r j) then 1 else 0) = _
      rw [hp]
      simp only [LocalTest.localView, eq_comm]
      split_ifs <;> rfl
    have hcnt :
        ((univ.filter fun rj : R × Q =>
          T.toProjectionGame.proj rj (L₁ (T.toProjectionGame.leftVert rj)) =
            L₂ (T.toProjectionGame.rightVert rj)).card : ℝ) =
        ∑ r : R, ((univ.filter fun j : Q =>
          T.localView L₂ r j =
            (if T.Accepts r (L₁ r) then L₁ r else Classical.choose (hAcc r)) j).card : ℝ) := by
      exact_mod_cast hcnt_nat
    rw [hcnt, hcard_prod, ← div_div, sum_div]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    unfold relAgr
    rw [ite_eq_right Fintype.card_ne_zero]
  refine ⟨hLReg, hRDeg, le_antisymm ?_ ?_⟩
  · rw [T.toProjectionGame.val_le_iff]
    intro L₁ L₂
    rw [hSatExpand L₁ L₂]
    have hle :
        (∑ r : R, relAgr (T.localView L₂ r)
          (if T.Accepts r (L₁ r) then L₁ r else Classical.choose (hAcc r))) /
          Fintype.card R ≤ T.robustAgr L₂ := by
      unfold LocalTest.robustAgr
      rw [ite_eq_right Fintype.card_ne_zero]
      exact div_le_div_of_nonneg_right
        (sum_le_sum fun r _ => relAgr_le_setAgr _ (hValidMem r (L₁ r))) hRpos.le
    exact hle.trans (T.robustAgr_le_maxRobustAgr L₂)
  · rw [T.maxRobustAgr_le_iff]
    intro L₂
    have hex : ∀ r : R, ∃ w ∈ T.acceptingViews r,
        setAgr (T.localView L₂ r) (T.acceptingViews r) = relAgr (T.localView L₂ r) w :=
      fun r => exists_mem_eq_setAgr (T.localView L₂ r) (hAcc r)
    let L₁ : R → Q → Γ := fun r => Classical.choose (hex r)
    have hL₁_eq : T.robustAgr L₂ = T.toProjectionGame.satFrac L₁ L₂ := by
      rw [hSatExpand L₁ L₂]
      unfold LocalTest.robustAgr
      rw [ite_eq_right Fintype.card_ne_zero]
      congr 1
      refine sum_congr rfl fun r _ => ?_
      have hspec := Classical.choose_spec (hex r)
      have hpred : T.Accepts r (L₁ r) := (T.mem_acceptingViews r _).1 hspec.1
      rw [ite_eq_left hpred]
      exact hspec.2
    rw [hL₁_eq]
    exact T.toProjectionGame.satFrac_le_val L₁ L₂

/-- Always-rejecting 1-query test witnessing why nonemptiness of `acceptingViews` is strictly
necessary for the robust-PCP to projection-game value identity. -/
def alwaysRejectTest : LocalTest Unit Unit (Fin 1) Bool where
  query := fun _ _ => ()
  Accepts := fun _ _ => False

/-- **Empty accepting-views separation**: `alwaysRejectTest` has `maxRobustAgr = 0`, whereas every
nonempty binary-right-alphabet `ProjectionGame` satisfies `1 / 2 ≤ I.val`. -/
theorem alwaysRejectTest_vs_binary_projectionGame :
    alwaysRejectTest.acceptingViews () = ∅ ∧
      alwaysRejectTest.maxRobustAgr = 0 ∧
      ∀ {E U V A : Type*} [Fintype E] [Nonempty E]
        [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
        [Fintype A] [Nonempty A]
        (I : ProjectionGame E U V A Bool), (1 : ℝ) / 2 ≤ I.val := by
  have hemp : alwaysRejectTest.acceptingViews () = ∅ := by
    ext w
    simp [alwaysRejectTest]
  have hmax0 : alwaysRejectTest.maxRobustAgr = 0 := by
    apply le_antisymm
    · rw [alwaysRejectTest.maxRobustAgr_le_iff]
      intro π
      unfold LocalTest.robustAgr
      simp [hemp]
    · have h0 : alwaysRejectTest.robustAgr (fun _ => false) = 0 := by
        unfold LocalTest.robustAgr
        simp [hemp]
      exact h0 ▸ alwaysRejectTest.robustAgr_le_maxRobustAgr (fun _ => false)
  refine ⟨hemp, hmax0, ?_⟩
  intro E U V A _ _ _ _ _ _ _ _ I
  let L₁ : U → A := fun _ => Classical.arbitrary A
  have hpart : I.satCount L₁ (fun _ => true) + I.satCount L₁ (fun _ => false) = Fintype.card E := by
    classical
    unfold ProjectionGame.satCount
    have hdisj : Disjoint
        (univ.filter fun e : E => I.proj e (L₁ (I.leftVert e)) = true)
        (univ.filter fun e : E => I.proj e (L₁ (I.leftVert e)) = false) := by
      rw [disjoint_filter]
      intro e _ ht hf
      rw [ht] at hf
      cases hf
    rw [← card_union_of_disjoint hdisj]
    have hunion :
        (univ.filter fun e : E => I.proj e (L₁ (I.leftVert e)) = true) ∪
          (univ.filter fun e : E => I.proj e (L₁ (I.leftVert e)) = false) = univ := by
      ext e
      cases I.proj e (L₁ (I.leftVert e)) <;> simp
    rw [hunion, card_univ]
  have hEpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hsumFrac : I.satFrac L₁ (fun _ => true) + I.satFrac L₁ (fun _ => false) = 1 := by
    unfold ProjectionGame.satFrac
    rw [ite_eq_right Fintype.card_ne_zero, ite_eq_right Fintype.card_ne_zero, ← add_div,
      div_eq_one_iff_eq (ne_of_gt hEpos)]
    exact_mod_cast hpart
  linarith [I.satFrac_le_val L₁ (fun _ => true), I.satFrac_le_val L₁ (fun _ => false)]

/-- Explicit left-regular presentation of a two-query projection game, indexing the neighbors of
each left vertex `u : U` by `Q`. -/
structure LeftRegProjectionGame (U V A B Q : Type*) where
  /-- Neighbor map `u ↦ j ↦ nbr u j`. -/
  nbr : U → Q → V
  /-- Projection attached to the `j`-th edge out of `u`. -/
  proj : U → Q → A → B

namespace LeftRegProjectionGame

variable {U V A B Q : Type*} (I : LeftRegProjectionGame U V A B Q)

/-- Underlying `ProjectionGame` on edge set `U × Q`. -/
def toProjectionGame : ProjectionGame (U × Q) U V A B where
  leftVert := Prod.fst
  rightVert := fun uj => I.nbr uj.1 uj.2
  proj := fun uj => I.proj uj.1 uj.2

/-- Associated `LocalTest` querying all neighbors `I.nbr u j` of a random left vertex `u` and
accepting when some left label `a : A` simultaneously matches all incident projections. -/
def toLocalTest : LocalTest V U Q B where
  query := I.nbr
  Accepts u w := ∃ a : A, ∀ j : Q, I.proj u j a = w j

/-- **Left-regular `ProjectionGame` to robust `LocalTest` exact equivalence**: `I.toLocalTest`
has nonempty accepting views on every coin, preserves proof/right degrees at every vertex, and
satisfies `I.toLocalTest.maxRobustAgr = I.toProjectionGame.val`. -/
theorem maxRobustAgr_toLocalTest
    [Fintype U] [DecidableEq U] [Nonempty U]
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype Q] [Nonempty Q] :
    (∀ u : U, (I.toLocalTest.acceptingViews u).Nonempty) ∧
      (∀ v : V, (I.toLocalTest.probeIncidence v).card = I.toProjectionGame.rightDeg v) ∧
      I.toLocalTest.maxRobustAgr = I.toProjectionGame.val := by
  have hAcc : ∀ u : U, (I.toLocalTest.acceptingViews u).Nonempty := by
    intro u
    let a₀ : A := Classical.arbitrary A
    exact ⟨fun j => I.proj u j a₀, (I.toLocalTest.mem_acceptingViews u _).2 ⟨a₀, fun _ => rfl⟩⟩
  have hDeg : ∀ v : V, (I.toLocalTest.probeIncidence v).card = I.toProjectionGame.rightDeg v :=
    fun _ => rfl
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hSatExpand : ∀ (L₁ : U → A) (L₂ : V → B),
      I.toProjectionGame.satFrac L₁ L₂ =
        (∑ u : U, relAgr (I.toLocalTest.localView L₂ u) (fun j => I.proj u j (L₁ u))) /
          Fintype.card U := by
    intro L₁ L₂
    unfold ProjectionGame.satFrac ProjectionGame.satCount
    rw [ite_eq_right Fintype.card_ne_zero]
    have hcard_prod : (Fintype.card (U × Q) : ℝ) = (Fintype.card Q : ℝ) * Fintype.card U := by
      rw [Fintype.card_prod, Nat.cast_mul, mul_comm]
    have hcnt_nat :
        (univ.filter fun uj : U × Q =>
          I.toProjectionGame.proj uj (L₁ (I.toProjectionGame.leftVert uj)) =
            L₂ (I.toProjectionGame.rightVert uj)).card =
        ∑ u : U, (univ.filter fun j : Q =>
          I.toLocalTest.localView L₂ u j = I.proj u j (L₁ u)).card := by
      simp only [card_filter, Fintype.sum_prod_type, toProjectionGame, toLocalTest,
        LocalTest.localView, eq_comm]
    have hcnt :
        ((univ.filter fun uj : U × Q =>
          I.toProjectionGame.proj uj (L₁ (I.toProjectionGame.leftVert uj)) =
            L₂ (I.toProjectionGame.rightVert uj)).card : ℝ) =
        ∑ u : U, ((univ.filter fun j : Q =>
          I.toLocalTest.localView L₂ u j = I.proj u j (L₁ u)).card : ℝ) := by
      exact_mod_cast hcnt_nat
    rw [hcnt, hcard_prod, ← div_div, sum_div]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    unfold relAgr
    rw [ite_eq_right Fintype.card_ne_zero]
  refine ⟨hAcc, hDeg, le_antisymm ?_ ?_⟩
  · rw [I.toLocalTest.maxRobustAgr_le_iff]
    intro L₂
    have hex : ∀ u : U, ∃ a : A,
        setAgr (I.toLocalTest.localView L₂ u) (I.toLocalTest.acceptingViews u) =
          relAgr (I.toLocalTest.localView L₂ u) (fun j => I.proj u j a) := by
      intro u
      obtain ⟨w, hwMem, hwEq⟩ := exists_mem_eq_setAgr (I.toLocalTest.localView L₂ u) (hAcc u)
      obtain ⟨a, ha⟩ := (I.toLocalTest.mem_acceptingViews u w).1 hwMem
      refine ⟨a, ?_⟩
      rw [hwEq]
      congr 1
      funext j
      exact (ha j).symm
    let L₁ : U → A := fun u => Classical.choose (hex u)
    have heq : I.toLocalTest.robustAgr L₂ = I.toProjectionGame.satFrac L₁ L₂ := by
      rw [hSatExpand L₁ L₂]
      unfold LocalTest.robustAgr
      rw [ite_eq_right Fintype.card_ne_zero]
      congr 1
      exact sum_congr rfl fun u _ => Classical.choose_spec (hex u)
    rw [heq]
    exact I.toProjectionGame.satFrac_le_val L₁ L₂
  · rw [I.toProjectionGame.val_le_iff]
    intro L₁ L₂
    rw [hSatExpand L₁ L₂]
    have hle :
        (∑ u : U, relAgr (I.toLocalTest.localView L₂ u) (fun j => I.proj u j (L₁ u))) /
          Fintype.card U ≤ I.toLocalTest.robustAgr L₂ := by
      unfold LocalTest.robustAgr
      rw [ite_eq_right Fintype.card_ne_zero]
      refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) hUpos.le
      have hmem : (fun j => I.proj u j (L₁ u)) ∈ I.toLocalTest.acceptingViews u :=
        (I.toLocalTest.mem_acceptingViews u _).2 ⟨L₁ u, fun _ => rfl⟩
      exact relAgr_le_setAgr _ hmem
    exact hle.trans (I.toLocalTest.robustAgr_le_maxRobustAgr L₂)

end LeftRegProjectionGame

/-! ## 4. Decodable PCPs (`PCPDecoder`), Functional `dPCP`s, and `1 / 2` Barriers -/

/-- A **PCP decoder** over predicate/circuit index `C`, witness-coordinate index `W`, random
coins `R`, proof positions `P`, decoded output alphabet `A`, proof alphabet `Γ`, and query index
type `Q`. Output `Option A` models `A ∪ {⊥}` (`none` rejects, `some a` decodes symbol `a`). -/
structure PCPDecoder (C W R P A Γ Q : Type*) where
  /-- Proof position read by query `t : Q` on instance `c`, coordinate `j`, and coins `r`. -/
  query : C → W → R → Q → P
  /-- Local decoding function mapping the `Q`-tuple of proof symbols to `Option A`. -/
  decode : C → W → R → (Q → Γ) → Option A

namespace PCPDecoder

variable {C W R P A Γ Q : Type*} (D : PCPDecoder C W R P A Γ Q)

/-- Local proof view queried by `D` on `(c, j, r)`. -/
def localView (c : C) (j : W) (r : R) (π : P → Γ) : Q → Γ :=
  fun t => π (D.query c j r t)

open Classical in
/-- Functional bad-view set: local views decoding to some `some a` inconsistent with
`eval c y j` for every candidate witness `y ∈ candWit`. -/
noncomputable def funcBadViews {Wit : Type*} [Fintype Q] [Fintype Γ] [DecidableEq Γ]
    (eval : C → Wit → W → A) (c : C) (j : W) (r : R) (candWit : Finset Wit) :
    Finset (Q → Γ) :=
  univ.filter fun w : Q → Γ =>
    ∃ a : A, D.decode c j r w = some a ∧ ∀ y ∈ candWit, eval c y j ≠ a

/-- Membership characterization of `funcBadViews`. -/
@[simp]
theorem mem_funcBadViews_iff {Wit : Type*} [Fintype Q] [Fintype Γ] [DecidableEq Γ]
    (eval : C → Wit → W → A) (c : C) (j : W) (r : R) (candWit : Finset Wit) (w : Q → Γ) :
    w ∈ D.funcBadViews eval c j r candWit ↔
      ∃ a : A, D.decode c j r w = some a ∧ ∀ y ∈ candWit, eval c y j ≠ a := by
  classical
  simp [funcBadViews]

/-- Bad-view set for coordinate decoding (`eval c y j = y j`): local views decoding to some
`some a` inconsistent with every candidate assignment `y ∈ candList` at coordinate `j`. -/
noncomputable def badViews [Fintype Q] [Fintype Γ] [DecidableEq Γ]
    (c : C) (j : W) (r : R) (candList : Finset (W → A)) : Finset (Q → Γ) :=
  D.funcBadViews (fun _ y j => y j) c j r candList

/-- Membership characterization of `badViews`. -/
@[simp]
theorem mem_badViews_iff [Fintype Q] [Fintype Γ] [DecidableEq Γ]
    (c : C) (j : W) (r : R) (candList : Finset (W → A)) (w : Q → Γ) :
    w ∈ D.badViews c j r candList ↔
      ∃ a : A, D.decode c j r w = some a ∧ ∀ y ∈ candList, y j ≠ a :=
  D.mem_funcBadViews_iff (Wit := W → A) (fun _ y j => y j) c j r candList w

/-- Standard list-decoding error probability `Pr_{j, r}[localView ∈ badViews]`. -/
noncomputable def stdErrProb [Fintype W] [Fintype R] [Fintype Q] [Fintype Γ] [DecidableEq Γ]
    (c : C) (π : P → Γ) (candList : Finset (W → A)) : ℝ :=
  if Fintype.card (W × R) = 0 then 0
  else (#(univ.filter fun jr : W × R =>
    D.localView c jr.1 jr.2 π ∈ D.badViews c jr.1 jr.2 candList) : ℝ) / Fintype.card (W × R)

/-- Functional robust list-decoding error `E_{j, r}[agr(localView, funcBadViews)]`. -/
noncomputable def funcRobustErr {Wit : Type*} [Fintype W] [Fintype R] [Fintype Q]
    [Fintype Γ] [DecidableEq Γ] (eval : C → Wit → W → A)
    (c : C) (π : P → Γ) (candWit : Finset Wit) : ℝ :=
  if Fintype.card (W × R) = 0 then 0
  else (∑ jr : W × R,
    setAgr (D.localView c jr.1 jr.2 π) (D.funcBadViews eval c jr.1 jr.2 candWit)) /
    Fintype.card (W × R)

/-- Coordinate robust list-decoding error `E_{j, r}[agr(localView, badViews)]`. -/
noncomputable def robustErr [Fintype W] [Fintype R] [Fintype Q] [Fintype Γ] [DecidableEq Γ]
    (c : C) (π : P → Γ) (candList : Finset (W → A)) : ℝ :=
  D.funcRobustErr (fun _ y j => y j) c π candList

/-- Standard list-decoding error is bounded by robust list-decoding error when `Q` is nonempty. -/
theorem stdErrProb_le_robustErr [Fintype W] [Fintype R] [Fintype Q] [Nonempty Q]
    [Fintype Γ] [DecidableEq Γ] (c : C) (π : P → Γ) (candList : Finset (W → A)) :
    D.stdErrProb c π candList ≤ D.robustErr c π candList := by
  unfold stdErrProb robustErr funcRobustErr badViews
  split_ifs with h0
  · norm_num
  · have hpos : (0 : ℝ) < Fintype.card (W × R) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    refine div_le_div_of_nonneg_right ?_ hpos.le
    rw [card_filter, Nat.cast_sum]
    refine sum_le_sum fun jr _ => ?_
    split_ifs with hmem
    · simpa only [Nat.cast_one, relAgr_self] using
        relAgr_le_setAgr (D.localView c jr.1 jr.2 π) hmem
    · simpa only [Nat.cast_zero] using
        setAgr_nonneg (D.localView c jr.1 jr.2 π)
          (D.funcBadViews (fun _ y j => y j) c jr.1 jr.2 candList)

/-- Functional `dPCP` completeness for witness relation `witRel` and evaluation map `eval`. -/
def IsCompleteFor {Wit : Type*} (witRel : C → Wit → Prop) (eval : C → Wit → W → A) : Prop :=
  ∀ (c : C) (y : Wit), witRel c y →
    ∃ π : P → Γ, ∀ (j : W) (r : R), D.decode c j r (D.localView c j r π) = some (eval c y j)

/-- Coordinate `dPCP` completeness: every satisfying assignment `y` has a proof decoded to
`some (y j)` with probability `1` across all `(j, r)`. -/
def IsComplete (satPred : C → (W → A) → Prop) : Prop :=
  D.IsCompleteFor satPred (fun _ y j => y j)

/-- Standard list-decoding soundness for coordinate `dPCP`s. -/
def HasStandardSoundness [Fintype W] [Fintype R] [Fintype Q] [Fintype Γ] [DecidableEq Γ]
    (satPred : C → (W → A) → Prop) (L : ℕ) (δ : ℝ) : Prop :=
  ∀ (c : C) (π : P → Γ),
    ∃ candList : Finset (W → A),
      candList.card ≤ L ∧
      (∀ y ∈ candList, satPred c y) ∧
      D.stdErrProb c π candList ≤ δ

/-- Functional robust list-decoding soundness for `(witRel, eval)`. -/
def HasRobustSoundnessFor {Wit : Type*} [Fintype W] [Fintype R] [Fintype Q]
    [Fintype Γ] [DecidableEq Γ] (witRel : C → Wit → Prop) (eval : C → Wit → W → A)
    (L : ℕ) (δ : ℝ) : Prop :=
  ∀ (c : C) (π : P → Γ),
    ∃ candWit : Finset Wit,
      candWit.card ≤ L ∧
      (∀ y ∈ candWit, witRel c y) ∧
      D.funcRobustErr eval c π candWit ≤ δ

/-- Robust list-decoding soundness for coordinate `dPCP`s. -/
def HasRobustSoundness [Fintype W] [Fintype R] [Fintype Q] [Fintype Γ] [DecidableEq Γ]
    (satPred : C → (W → A) → Prop) (L : ℕ) (δ : ℝ) : Prop :=
  D.HasRobustSoundnessFor satPred (fun _ y j => y j) L δ

/-- Robust `dPCP` soundness implies standard `dPCP` soundness whenever `Q` is nonempty. -/
theorem hasStandardSoundness_of_hasRobustSoundness [Fintype W] [Fintype R] [Fintype Q]
    [Nonempty Q] [Fintype Γ] [DecidableEq Γ] {satPred : C → (W → A) → Prop} {L : ℕ} {δ : ℝ}
    (hRob : D.HasRobustSoundness satPred L δ) :
    D.HasStandardSoundness satPred L δ := by
  intro c π
  obtain ⟨candList, hCard, hValid, hErr⟩ := hRob c π
  exact ⟨candList, hCard, hValid, (D.stdErrProb_le_robustErr c π candList).trans hErr⟩

/-- On an unsatisfiable predicate `c`, any valid candidate list is empty, and `badViews` consists
of all non-rejecting (`isSome`) local views. -/
theorem candList_eq_empty_of_unsat [Fintype Q] [Fintype Γ] [DecidableEq Γ]
    {satPred : C → (W → A) → Prop} {c : C} (hUnsat : ∀ y : W → A, ¬satPred c y)
    {candList : Finset (W → A)} (hValid : ∀ y ∈ candList, satPred c y) (j : W) (r : R) :
    candList = ∅ ∧
      ∀ w : Q → Γ, w ∈ D.badViews c j r candList ↔ (D.decode c j r w).isSome = true := by
  have hemp : candList = ∅ := eq_empty_iff_forall_notMem.2 fun y hy => hUnsat y (hValid y hy)
  refine ⟨hemp, fun w => ?_⟩
  subst hemp
  rw [D.mem_badViews_iff]
  cases D.decode c j r w <;> simp

/-- Probe incidence of `D` at proof position `p` on instance `c`. -/
def probeIncidence [Fintype W] [Fintype R] [Fintype Q] [DecidableEq P] (c : C) (p : P) :
    Finset (W × R × Q) :=
  univ.filter fun jrt : W × R × Q => D.query c jrt.1 jrt.2.1 jrt.2.2 = p

/-- Membership in decoder `probeIncidence`. -/
@[simp]
theorem mem_probeIncidence [Fintype W] [Fintype R] [Fintype Q] [DecidableEq P]
    (c : C) (p : P) (jrt : W × R × Q) :
    jrt ∈ D.probeIncidence c p ↔ D.query c jrt.1 jrt.2.1 jrt.2.2 = p := by
  simp [probeIncidence]

/-- Decoder proof-regularity predicate: every proof position on every instance has exact probe
incidence degree `d`. -/
def IsProofRegular [Fintype W] [Fintype R] [Fintype Q] [DecidableEq P] (d : ℕ) : Prop :=
  ∀ (c : C) (p : P), (D.probeIncidence c p).card = d

/-- Concatenated witness relation `{(c, z) | ∃ y, witRel c y ∧ eval c y = z}` reducing
functional `dPCP`s to coordinate `dPCP`s. -/
def concatWitnessRel {Wit : Type*} (witRel : C → Wit → Prop) (eval : C → Wit → W → A) :
    C → (W → A) → Prop :=
  fun c z => ∃ y : Wit, witRel c y ∧ eval c y = z

/-- **Functional `dPCP` reduction**: any coordinate `dPCP` for `concatWitnessRel witRel eval` is
immediately a functional `dPCP` for `(witRel, eval)` with identical completeness, list size `L`,
and robust soundness error `δ`. -/
theorem functional_of_concatWitnessRel {Wit : Type*} [Fintype W] [Fintype R] [Fintype Q]
    [Fintype Γ] [DecidableEq Γ] {L : ℕ} {δ : ℝ}
    (witRel : C → Wit → Prop) (eval : C → Wit → W → A)
    (hComp : D.IsComplete (concatWitnessRel witRel eval))
    (hSound : D.HasRobustSoundness (concatWitnessRel witRel eval) L δ) :
    D.IsCompleteFor witRel eval ∧ D.HasRobustSoundnessFor witRel eval L δ := by
  classical
  refine ⟨fun c y hy => hComp c (eval c y) ⟨y, hy, rfl⟩, fun c π => ?_⟩
  obtain ⟨candZ, hCardZ, hValidZ, hErrZ⟩ := hSound c π
  let liftY : { z // z ∈ candZ } → Wit := fun z => Classical.choose (hValidZ z.1 z.2)
  let candWit : Finset Wit := candZ.attach.image liftY
  refine ⟨candWit, ?_, ?_, ?_⟩
  · exact (card_image_le.trans_eq card_attach).trans hCardZ
  · intro y hy
    obtain ⟨z, _, rfl⟩ := mem_image.1 hy
    exact (Classical.choose_spec (hValidZ z.1 z.2)).1
  · have hBadEq : ∀ (j : W) (r : R),
        D.funcBadViews eval c j r candWit = D.badViews c j r candZ := by
      intro j r
      ext w
      rw [D.mem_funcBadViews_iff, D.mem_badViews_iff]
      refine exists_congr fun a => and_congr_right fun _ => ⟨?_, ?_⟩
      · intro h z hz hza
        have hz_eq := (Classical.choose_spec (hValidZ z hz)).2
        exact h (liftY ⟨z, hz⟩) (mem_image.2 ⟨⟨z, hz⟩, mem_attach _ _, rfl⟩)
          (by rw [hz_eq]; exact hza)
      · intro h y hy hya
        obtain ⟨z, _, rfl⟩ := mem_image.1 hy
        have hz_eq := (Classical.choose_spec (hValidZ z.1 z.2)).2
        exact h z.1 z.2 (by rw [← hz_eq]; exact hya)
    have hErrEq : D.funcRobustErr eval c π candWit = D.robustErr c π candZ := by
      unfold robustErr funcRobustErr
      split_ifs
      · rfl
      · exact congrArg (· / (Fintype.card (W × R) : ℝ))
          (sum_congr rfl fun jr _ => by rw [hBadEq jr.1 jr.2]; rfl)
    rw [hErrEq]
    exact hErrZ

end PCPDecoder

/-! ### Why Naive Consistency Compositions Hit a `1 / 2` Barrier -/

/-- Naive extra-consistency-query composition: queries `1` outer proof position (`Sum.inl ()`)
alongside `|Q_in|` inner decoder positions (`Sum.inr t`), accepting when the inner decoder outputs
the outer symbol. -/
def naiveConsistencyCompose {P_out R_out Q_out P_in R_in Q_in Γ : Type*}
    (V : LocalTest P_out R_out Q_out Γ)
    (D_dec : PCPDecoder R_out Q_out R_in P_in Γ Γ Q_in) :
    LocalTest (P_out ⊕ (R_out × P_in)) (R_out × Q_out × R_in) (Unit ⊕ Q_in) Γ where
  query Rjr idx :=
    Sum.elim (fun _ => Sum.inl (V.query Rjr.1 Rjr.2.1))
      (fun t => Sum.inr (Rjr.1, D_dec.query Rjr.1 Rjr.2.1 Rjr.2.2 t)) idx
  Accepts Rjr w :=
    D_dec.decode Rjr.1 Rjr.2.1 Rjr.2.2 (fun t => w (Sum.inr t)) = some (w (Sum.inl ()))

/-- **`1 / 2` barrier for naive outer-inner consistency composition**:
1. Whenever each inner table decodes locally (`isSome`) on every `(R, j, r)`, modifying only the
   single outer coordinate yields an accepting view, forcing robust agreement at least
   `|Q_in| / (|Q_in| + 1) ≥ 1 / 2` regardless of global consistency.
2. Under any two-part weighting `w_out + w_in = 1` (`w_out, w_in ≥ 0`), keeping the heavier part
   still yields agreement `max w_out w_in ≥ 1 / 2`. -/
theorem naiveConsistencyCompose_half_barrier
    {P_out R_out Q_out P_in R_in Q_in Γ : Type*}
    [Fintype R_out] [Nonempty R_out] [Fintype Q_out] [Nonempty Q_out]
    [Fintype R_in] [Nonempty R_in] [Fintype Q_in] [Nonempty Q_in]
    [Fintype Γ] [DecidableEq Γ]
    (V : LocalTest P_out R_out Q_out Γ)
    (D_dec : PCPDecoder R_out Q_out R_in P_in Γ Γ Q_in)
    (P_out_proof : P_out → Γ) (π_in : R_out × P_in → Γ)
    (hDecodes : ∀ (R : R_out) (j : Q_out) (r : R_in),
      (D_dec.decode R j r (D_dec.localView R j r (fun p => π_in (R, p)))).isSome = true) :
    let π_comb : P_out ⊕ (R_out × P_in) → Γ := Sum.elim P_out_proof π_in
    let q : ℕ := Fintype.card Q_in
    (1 : ℝ) / 2 ≤ (q : ℝ) / (q + 1 : ℝ) ∧
      (q : ℝ) / (q + 1 : ℝ) ≤ (naiveConsistencyCompose V D_dec).robustAgr π_comb ∧
      (∀ w_out w_in : ℝ, 0 ≤ w_out → 0 ≤ w_in → w_out + w_in = 1 →
        (1 : ℝ) / 2 ≤ max w_out w_in) := by
  intro π_comb q
  have hq_pos : 1 ≤ q := Fintype.card_pos
  have hq_half : (1 : ℝ) / 2 ≤ (q : ℝ) / (q + 1 : ℝ) := by
    have hq_real : (1 : ℝ) ≤ q := by exact_mod_cast hq_pos
    have hden : (0 : ℝ) < q + 1 := by positivity
    rw [div_le_div_iff₀ (by norm_num) hden]
    linarith
  have hPerCoin : ∀ Rjr : R_out × Q_out × R_in,
      (q : ℝ) / (q + 1 : ℝ) ≤
        setAgr ((naiveConsistencyCompose V D_dec).localView π_comb Rjr)
          ((naiveConsistencyCompose V D_dec).acceptingViews Rjr) := by
    classical
    intro Rjr
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hDecodes Rjr.1 Rjr.2.1 Rjr.2.2)
    let wAcc : Unit ⊕ Q_in → Γ :=
      Sum.elim (fun _ => a) (fun t => π_in (Rjr.1, D_dec.query Rjr.1 Rjr.2.1 Rjr.2.2 t))
    have hwMem : wAcc ∈ (naiveConsistencyCompose V D_dec).acceptingViews Rjr := by
      rw [LocalTest.mem_acceptingViews]
      exact ha
    have hwAgr : (q : ℝ) / (q + 1 : ℝ) ≤
        relAgr ((naiveConsistencyCompose V D_dec).localView π_comb Rjr) wAcc := by
      unfold relAgr
      rw [ite_eq_right Fintype.card_ne_zero]
      have hcard_sum : (Fintype.card (Unit ⊕ Q_in) : ℝ) = q + 1 := by
        rw [Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one, add_comm]
      rw [hcard_sum]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      let inrSet : Finset (Unit ⊕ Q_in) := (univ : Finset Q_in).image Sum.inr
      have hsub : inrSet ⊆ univ.filter (fun idx : Unit ⊕ Q_in =>
          (naiveConsistencyCompose V D_dec).localView π_comb Rjr idx = wAcc idx) := by
        intro idx hidx
        obtain ⟨t, _, rfl⟩ := mem_image.1 hidx
        exact mem_filter.2 ⟨mem_univ _, rfl⟩
      have hcard_nat : q ≤ (univ.filter fun idx : Unit ⊕ Q_in =>
          (naiveConsistencyCompose V D_dec).localView π_comb Rjr idx = wAcc idx).card := by
        calc
          q = inrSet.card := by
            rw [card_image_of_injective _ Sum.inr_injective, card_univ]
          _ ≤ _ := card_le_card hsub
      exact_mod_cast hcard_nat
    exact hwAgr.trans (relAgr_le_setAgr _ hwMem)
  have hRob : (q : ℝ) / (q + 1 : ℝ) ≤ (naiveConsistencyCompose V D_dec).robustAgr π_comb := by
    unfold LocalTest.robustAgr
    have hCpos : (0 : ℝ) < Fintype.card (R_out × Q_out × R_in) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [ite_eq_right Fintype.card_ne_zero, le_div_iff₀ hCpos]
    calc
      (q : ℝ) / (q + 1 : ℝ) * Fintype.card (R_out × Q_out × R_in)
        = ∑ _Rjr : R_out × Q_out × R_in, (q : ℝ) / (q + 1 : ℝ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun Rjr _ => hPerCoin Rjr
  refine ⟨hq_half, hRob, fun w_out w_in _ _ hsum => ?_⟩
  by_cases hle : w_out ≤ w_in
  · rw [max_eq_right hle]; linarith
  · rw [max_eq_left (le_of_not_ge hle)]; linarith

/-- **`1 / 2` barrier for two-view consistency**: comparing only `2` inner views via
`g₁(w₁) = g₂(w₂) = some b` still incurs set agreement at least `1 / 2` whenever `g₁(w₁)` lies in
the image of `g₂`, showing that degree `D ≥ 3` is necessary for `< 1 / 2` robust soundness. -/
theorem twoViewConsistency_half_barrier {Q_in A Γ : Type*} [Fintype Q_in] [DecidableEq Q_in]
    [Nonempty Q_in] [DecidableEq A] [Fintype Γ] [DecidableEq Γ]
    (g₁ g₂ : (Q_in → Γ) → Option A)
    (W : Fin 2 × Q_in → Γ) {a : A}
    (hg₁ : g₁ (fun t => W (0, t)) = some a)
    {u₂ : Q_in → Γ} (hg₂ : g₂ u₂ = some a) :
    let accSet : Finset (Fin 2 × Q_in → Γ) :=
      univ.filter fun U =>
        decide (∃ b : A, g₁ (fun t => U (0, t)) = some b ∧ g₂ (fun t => U (1, t)) = some b) = true
    (1 : ℝ) / 2 ≤ setAgr W accSet := by
  intro accSet
  let U_acc : Fin 2 × Q_in → Γ := fun kt => if kt.1 = 0 then W (0, kt.2) else u₂ kt.2
  have hU0 : (fun t => U_acc (0, t)) = (fun t => W (0, t)) := by
    funext t
    simp [U_acc]
  have hU1 : (fun t => U_acc (1, t)) = u₂ := by
    funext t
    simp [U_acc]
  have hMem : U_acc ∈ accSet := by
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [hU0, hU1]
    exact decide_eq_true ⟨a, hg₁, hg₂⟩
  have hAgr : (1 : ℝ) / 2 ≤ relAgr W U_acc := by
    rw [relAgr_prod, Fintype.card_fin, Fin.sum_univ_two, hU0, hU1, relAgr_self]
    have h1 : 0 ≤ relAgr (fun t => W (1, t)) u₂ := relAgr_nonneg _ _
    norm_num at h1 ⊢
    linarith
  exact hAgr.trans (relAgr_le_setAgr W hMem)

/-! ## 5. Modular `dPCP` Composition (`composeLocalTest`) and Non-Vacuity Witnesses -/

/-- **Modular `dPCP` composition `V ⊛ D`**: given an outer `LocalTest` `V`, a regular probe
incidence map `inc : P_out → DIdx → R_out × Q_out`, and an inner `PCPDecoder` `D_dec`, the
composed `LocalTest`:
* draws coins `(i, r) : P_out × R_in`,
* reads the `DIdx × Q_in` proof positions queried by `D_dec` on all `|DIdx|` incident outer probes
  `inc i k` using shared inner coins `r`, and
* accepts iff all `|DIdx|` decoder invocations output the same non-rejecting symbol `some a`. -/
def composeLocalTest {P_out R_out Q_out P_in R_in Q_in DIdx A Γ : Type*}
    (_V : LocalTest P_out R_out Q_out A)
    (inc : P_out → DIdx → R_out × Q_out)
    (D_dec : PCPDecoder R_out Q_out R_in P_in A Γ Q_in) :
    LocalTest (R_out × P_in) (P_out × R_in) (DIdx × Q_in) Γ where
  query ir kt :=
    let Rj := inc ir.1 kt.1
    (Rj.1, D_dec.query Rj.1 Rj.2 ir.2 kt.2)
  Accepts ir W :=
    ∃ a : A, ∀ k : DIdx,
      let Rj := inc ir.1 k
      D_dec.decode Rj.1 Rj.2 ir.2 (fun t : Q_in => W (k, t)) = some a

/-- **Proof-degree preservation under composition**: if `inc` is a valid incidence bijection for `V`
and `D_dec` has proof degree `d`, then `composeLocalTest V inc D_dec` has exact proof degree `d`,
independent of the outer degree `|DIdx|`. -/
theorem isProofRegular_composeLocalTest
    {P_out R_out Q_out P_in R_in Q_in DIdx A Γ : Type*} {d : ℕ}
    [Fintype P_out] [DecidableEq R_out]
    [Fintype Q_out] [Fintype R_in] [Fintype Q_in]
    [Fintype DIdx] [DecidableEq P_in]
    (V : LocalTest P_out R_out Q_out A)
    {inc : P_out → DIdx → R_out × Q_out} (hInc : V.IsValidIncidence inc)
    {D_dec : PCPDecoder R_out Q_out R_in P_in A Γ Q_in}
    (hDecReg : D_dec.IsProofRegular d) :
    (composeLocalTest V inc D_dec).IsProofRegular d := by
  let eInc : P_out × DIdx ≃ R_out × Q_out := Equiv.ofBijective _ hInc.2
  intro Rp
  rw [← hDecReg Rp.1 Rp.2]
  refine card_bij (fun pr _ => ((inc pr.1.1 pr.2.1).2, pr.1.2, pr.2.2)) ?_ ?_ ?_
  · intro pr hpr
    rw [LocalTest.mem_probeIncidence] at hpr
    have h1 : (inc pr.1.1 pr.2.1).1 = Rp.1 := congrArg Prod.fst hpr
    have h2 : D_dec.query (inc pr.1.1 pr.2.1).1 (inc pr.1.1 pr.2.1).2 pr.1.2 pr.2.2 = Rp.2 :=
      congrArg Prod.snd hpr
    rw [h1] at h2
    exact (D_dec.mem_probeIncidence Rp.1 Rp.2 _).2 h2
  · intro pr₁ hpr₁ pr₂ hpr₂ heq
    rw [LocalTest.mem_probeIncidence] at hpr₁ hpr₂
    have hR₁ : (inc pr₁.1.1 pr₁.2.1).1 = Rp.1 := congrArg Prod.fst hpr₁
    have hR₂ : (inc pr₂.1.1 pr₂.2.1).1 = Rp.1 := congrArg Prod.fst hpr₂
    rcases Prod.mk.inj heq with ⟨hj, hrt⟩
    rcases Prod.mk.inj hrt with ⟨hr, ht⟩
    have hik : (pr₁.1.1, pr₁.2.1) = (pr₂.1.1, pr₂.2.1) :=
      eInc.injective (show eInc (pr₁.1.1, pr₁.2.1) = eInc (pr₂.1.1, pr₂.2.1) from
        Prod.ext (hR₁.trans hR₂.symm) hj)
    exact Prod.ext (Prod.ext (Prod.mk.inj hik).1 hr) (Prod.ext (Prod.mk.inj hik).2 ht)
  · intro jrt hjrt
    rw [PCPDecoder.mem_probeIncidence] at hjrt
    let ik := eInc.symm (Rp.1, jrt.1)
    have hik_eq : inc ik.1 ik.2 = (Rp.1, jrt.1) := eInc.apply_symm_apply (Rp.1, jrt.1)
    refine ⟨((ik.1, jrt.2.1), (ik.2, jrt.2.2)), ?_, ?_⟩
    · rw [LocalTest.mem_probeIncidence]
      change ((inc ik.1 ik.2).1,
        D_dec.query (inc ik.1 ik.2).1 (inc ik.1 ik.2).2 jrt.2.1 jrt.2.2) = Rp
      rw [hik_eq]
      exact Prod.ext rfl hjrt
    · dsimp only
      rw [hik_eq]

/-- **Completeness preservation under `dPCP` composition**: if `P_out_proof` passes `V` on every
outer coin and `D_dec` is complete for `V.Accepts`, then there exists a composed proof `π` passing
`composeLocalTest V inc D_dec` on every coin (`acceptProb = 1` and `robustAgr = 1`). -/
theorem composeLocalTest_complete
    {P_out R_out Q_out P_in R_in Q_in DIdx A Γ : Type*}
    [Fintype P_out] [Nonempty P_out] [Fintype R_in] [Nonempty R_in]
    [Fintype DIdx] [Nonempty DIdx] [Fintype Q_in] [Nonempty Q_in]
    [Fintype Γ] [DecidableEq Γ]
    (V : LocalTest P_out R_out Q_out A)
    {inc : P_out → DIdx → R_out × Q_out}
    (hIncWin : ∀ (p : P_out) (k : DIdx), V.query (inc p k).1 (inc p k).2 = p)
    {D_dec : PCPDecoder R_out Q_out R_in P_in A Γ Q_in}
    (hCompD : D_dec.IsComplete V.Accepts)
    {P_out_proof : P_out → A} (hAccP : ∀ R : R_out, V.Passes P_out_proof R) :
    ∃ π : R_out × P_in → Γ,
      (∀ ir : P_out × R_in, (composeLocalTest V inc D_dec).Passes π ir) ∧
      (composeLocalTest V inc D_dec).acceptProb π = 1 ∧
      (composeLocalTest V inc D_dec).robustAgr π = 1 := by
  have hexInner : ∀ R : R_out, ∃ π_R : P_in → Γ,
      ∀ (j : Q_out) (r : R_in),
        D_dec.decode R j r (D_dec.localView R j r π_R) = some (V.localView P_out_proof R j) :=
    fun R => hCompD R (V.localView P_out_proof R) (hAccP R)
  let π : R_out × P_in → Γ := fun Rp => Classical.choose (hexInner Rp.1) Rp.2
  have hall : ∀ ir : P_out × R_in, (composeLocalTest V inc D_dec).Passes π ir := by
    intro ir
    refine ⟨P_out_proof ir.1, fun k => ?_⟩
    have hspec := Classical.choose_spec (hexInner (inc ir.1 k).1) (inc ir.1 k).2 ir.2
    have hview :
        (fun t : Q_in => π ((composeLocalTest V inc D_dec).query ir (k, t))) =
          D_dec.localView (inc ir.1 k).1 (inc ir.1 k).2 ir.2
            (Classical.choose (hexInner (inc ir.1 k).1)) := rfl
    change D_dec.decode (inc ir.1 k).1 (inc ir.1 k).2 ir.2
      (fun t : Q_in => π ((composeLocalTest V inc D_dec).query ir (k, t))) = some (P_out_proof ir.1)
    rw [hview, hspec]
    unfold LocalTest.localView
    rw [hIncWin ir.1 k]
  have hAcc1 : (composeLocalTest V inc D_dec).acceptProb π = 1 :=
    (composeLocalTest V inc D_dec).acceptProb_eq_one_iff.2 hall
  exact ⟨π, hall, hAcc1, (composeLocalTest V inc D_dec).robustAgr_eq_one_of_acceptProb_eq_one hAcc1⟩

/-- **Main Composition Soundness Theorem (`robustAgr ≤ δ + L · Δ`)**:
Suppose `V` has a valid `|DIdx|`-regular incidence bijection `inc` and robust soundness error `Δ`,
and `D_dec` has robust list-decoding soundness `(L, δ)` for `V.Accepts`. Then every purported
composed proof `π` satisfies `(composeLocalTest V inc D_dec).robustAgr π ≤ δ + L · Δ`, uniformly
for all `L : ℕ` (including `L = 0` and empty local accepting sets). -/
theorem robustAgr_composeLocalTest_le
    {P_out R_out Q_out P_in R_in Q_in DIdx A Γ : Type*} {L : ℕ} {Δ δ : ℝ}
    [Fintype P_out] [Nonempty P_out]
    [Fintype R_out] [Nonempty R_out]
    [Fintype Q_out] [Nonempty Q_out]
    [Fintype R_in] [Nonempty R_in]
    [Fintype Q_in] [Nonempty Q_in]
    [Fintype DIdx] [Nonempty DIdx]
    [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype Γ] [DecidableEq Γ]
    (V : LocalTest P_out R_out Q_out A)
    {inc : P_out → DIdx → R_out × Q_out} (hInc : V.IsValidIncidence inc)
    (D_dec : PCPDecoder R_out Q_out R_in P_in A Γ Q_in)
    (hOuterSound : ∀ P_out_proof : P_out → A, V.robustAgr P_out_proof ≤ Δ)
    (hInnerSound : D_dec.HasRobustSoundness V.Accepts L δ)
    (π : R_out × P_in → Γ) :
    (composeLocalTest V inc D_dec).robustAgr π ≤ δ + (L : ℝ) * Δ := by
  let V' := composeLocalTest V inc D_dec
  let eInc : P_out × DIdx ≃ R_out × Q_out := Equiv.ofBijective _ hInc.2
  have hCardEq : (Fintype.card P_out : ℝ) * Fintype.card DIdx =
      (Fintype.card R_out : ℝ) * Fintype.card Q_out := by
    have hc := Fintype.card_congr eInc
    rw [Fintype.card_prod, Fintype.card_prod] at hc
    exact_mod_cast hc
  -- Step 1: Extract per-outer-coin candidate lists `candList R ⊆ V.acceptingViews R` of size `≤ L`.
  have hexList : ∀ R : R_out,
      ∃ cand : Finset (Q_out → A),
        cand.card ≤ L ∧
        (∀ y ∈ cand, V.Accepts R y) ∧
        D_dec.robustErr R (fun p => π (R, p)) cand ≤ δ :=
    fun R => hInnerSound R (fun p => π (R, p))
  let candList : R_out → Finset (Q_out → A) := fun R => Classical.choose (hexList R)
  have hCandCard : ∀ R : R_out, (candList R).card ≤ L :=
    fun R => (Classical.choose_spec (hexList R)).1
  have hCandSub : ∀ R : R_out, candList R ⊆ V.acceptingViews R := fun R y hy =>
    (V.mem_acceptingViews R y).2 ((Classical.choose_spec (hexList R)).2.1 y hy)
  have hCandErr : ∀ R : R_out, D_dec.robustErr R (fun p => π (R, p)) (candList R) ≤ δ :=
    fun R => (Classical.choose_spec (hexList R)).2.2
  -- Step 2: On each `(i, r)` with nonempty `V'.acceptingViews`, pick a closest accepting view
  -- and its common decoded outer symbol `alpha i r`.
  let fallbackA : A := Classical.arbitrary A
  have hexBest : ∀ ir : P_out × R_in, (V'.acceptingViews ir).Nonempty →
      ∃ (w : DIdx × Q_in → Γ) (a : A),
        setAgr (V'.localView π ir) (V'.acceptingViews ir) = relAgr (V'.localView π ir) w ∧
        ∀ k : DIdx,
          D_dec.decode (inc ir.1 k).1 (inc ir.1 k).2 ir.2 (fun t : Q_in => w (k, t)) = some a := by
    intro ir hne
    obtain ⟨w, hwMem, hwEq⟩ := exists_mem_eq_setAgr (V'.localView π ir) hne
    obtain ⟨a, ha⟩ := (V'.mem_acceptingViews ir w).1 hwMem
    exact ⟨w, a, hwEq, ha⟩
  let alpha : P_out → R_in → A := fun i r =>
    if hne : (V'.acceptingViews (i, r)).Nonempty
    then Classical.choose (Classical.choose_spec (hexBest (i, r) hne))
    else fallbackA
  let cInd : P_out → R_in → DIdx → ℝ := fun i r k =>
    if alpha i r ∈ coordProjSet (candList (inc i k).1) (inc i k).2 then 1 else 0
  let badAgr : R_out → Q_out → R_in → ℝ := fun R j r =>
    setAgr (D_dec.localView R j r (fun p => π (R, p))) (D_dec.badViews R j r (candList R))
  -- Step 3: Pointwise decomposition on every `(i, r)` via block-averaged relative agreement.
  have hPointwise : ∀ (i : P_out) (r : R_in),
      setAgr (V'.localView π (i, r)) (V'.acceptingViews (i, r)) * Fintype.card DIdx ≤
        ∑ k : DIdx, (cInd i r k + badAgr (inc i k).1 (inc i k).2 r) := by
    intro i r
    by_cases hne : (V'.acceptingViews (i, r)).Nonempty
    · let w₀ := Classical.choose (hexBest (i, r) hne)
      have hspec := Classical.choose_spec (Classical.choose_spec (hexBest (i, r) hne))
      have ha_eq : alpha i r = Classical.choose (Classical.choose_spec (hexBest (i, r) hne)) :=
        dite_eq_left hne
      rw [hspec.1, relAgr_prod]
      have hDpos : (0 : ℝ) < Fintype.card DIdx := Nat.cast_pos.mpr Fintype.card_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hDpos)]
      refine sum_le_sum fun k _ => ?_
      have hViewBlock :
          (fun t : Q_in => V'.localView π (i, r) (k, t)) =
            D_dec.localView (inc i k).1 (inc i k).2 r (fun p => π ((inc i k).1, p)) := rfl
      rw [hViewBlock]
      by_cases hCons : alpha i r ∈ coordProjSet (candList (inc i k).1) (inc i k).2
      · have hc1 : cInd i r k = 1 := ite_eq_left hCons
        rw [hc1]
        have hle1 := relAgr_le_one
          (D_dec.localView (inc i k).1 (inc i k).2 r (fun p => π ((inc i k).1, p)))
          (fun t => w₀ (k, t))
        have hbad_nn : 0 ≤ badAgr (inc i k).1 (inc i k).2 r := setAgr_nonneg _ _
        linarith
      · have hc0 : cInd i r k = 0 := ite_eq_right hCons
        rw [hc0, zero_add]
        have hwBad : (fun t : Q_in => w₀ (k, t)) ∈
            D_dec.badViews (inc i k).1 (inc i k).2 r (candList (inc i k).1) := by
          rw [D_dec.mem_badViews_iff]
          refine ⟨alpha i r, ha_eq ▸ hspec.2 k, fun y hy heq => ?_⟩
          exact hCons ((mem_coordProjSet_iff _ _ _).2 ⟨y, hy, heq⟩)
        exact relAgr_le_setAgr _ hwBad
    · have hemp : V'.acceptingViews (i, r) = ∅ := not_nonempty_iff_eq_empty.1 hne
      rw [hemp, setAgr_empty, zero_mul]
      refine sum_nonneg fun k _ => add_nonneg ?_ (setAgr_nonneg _ _)
      dsimp [cInd]
      split_ifs <;> norm_num
  -- Step 4: Global sum of `badAgr` via `eInc` re-indexing and inner robust soundness.
  have hReindexGen : ∀ g : R_out × Q_out → R_in → ℝ,
      (∑ ir : P_out × R_in, ∑ k : DIdx, g (inc ir.1 k) ir.2) =
        ∑ R : R_out, ∑ jr : Q_out × R_in, g (R, jr.1) jr.2 := by
    intro g
    rw [Fintype.sum_prod_type]
    simp_rw [sum_comm (s := (univ : Finset R_in))]
    change (∑ x : P_out, ∑ y : DIdx, ∑ r : R_in, g (eInc (x, y)) r) = _
    rw [← Fintype.sum_prod_type (f := fun ik : P_out × DIdx => ∑ r : R_in, g (eInc ik) r),
      eInc.sum_comp (fun Rj : R_out × Q_out => ∑ r : R_in, g Rj r),
      Fintype.sum_prod_type]
    exact sum_congr rfl fun R _ =>
      (Fintype.sum_prod_type (fun jr : Q_out × R_in => g (R, jr.1) jr.2)).symm
  have hBadSum :
      (∑ ir : P_out × R_in, ∑ k : DIdx, badAgr (inc ir.1 k).1 (inc ir.1 k).2 ir.2) ≤
        (Fintype.card P_out : ℝ) * Fintype.card DIdx * Fintype.card R_in * δ := by
    rw [hReindexGen (fun Rj r => badAgr Rj.1 Rj.2 r)]
    have hJRpos : (0 : ℝ) < Fintype.card (Q_out × R_in) := Nat.cast_pos.mpr Fintype.card_pos
    have hPerR : ∀ R : R_out,
        (∑ jr : Q_out × R_in, badAgr R jr.1 jr.2) ≤
          (Fintype.card Q_out : ℝ) * Fintype.card R_in * δ := by
      intro R
      have herr := hCandErr R
      unfold PCPDecoder.robustErr PCPDecoder.funcRobustErr at herr
      rw [ite_eq_right Fintype.card_ne_zero, div_le_iff₀ hJRpos] at herr
      have hcardJR : (Fintype.card (Q_out × R_in) : ℝ) =
          (Fintype.card Q_out : ℝ) * Fintype.card R_in := by
        rw [Fintype.card_prod, Nat.cast_mul]
      rw [hcardJR] at herr
      change (∑ jr : Q_out × R_in, badAgr R jr.1 jr.2) ≤ _ at herr
      linarith
    calc
      ∑ R : R_out, ∑ jr : Q_out × R_in, badAgr R jr.1 jr.2
        ≤ ∑ _R : R_out, (Fintype.card Q_out : ℝ) * Fintype.card R_in * δ :=
          sum_le_sum fun R _ => hPerR R
      _ = (Fintype.card R_out : ℝ) * Fintype.card Q_out * Fintype.card R_in * δ := by
          simp; ring
      _ = (Fintype.card P_out : ℝ) * Fintype.card DIdx * Fintype.card R_in * δ := by
          rw [← hCardEq]
  -- Step 5: For each fixed `r : R_in`, bound the consistency indicators via list-agreement and
  -- outer robust soundness on the extracted outer proof `i ↦ alpha i r`.
  have hCSumPerR : ∀ r : R_in,
      (∑ i : P_out, ∑ k : DIdx, cInd i r k) ≤
        (Fintype.card P_out : ℝ) * Fintype.card DIdx * ((L : ℝ) * Δ) := by
    intro r
    let P_r : P_out → A := fun i => alpha i r
    have hRewrite : ∀ ik : P_out × DIdx,
        cInd ik.1 r ik.2 =
          if V.localView P_r (eInc ik).1 (eInc ik).2 ∈
              coordProjSet (candList (eInc ik).1) (eInc ik).2
          then 1 else 0 := by
      intro ik
      have hwin : V.localView P_r (eInc ik).1 (eInc ik).2 = alpha ik.1 r := by
        change alpha (V.query (inc ik.1 ik.2).1 (inc ik.1 ik.2).2) r = alpha ik.1 r
        rw [hInc.1 ik.1 ik.2]
      change (if alpha ik.1 r ∈ coordProjSet (candList (eInc ik).1) (eInc ik).2
        then (1 : ℝ) else 0) = _
      rw [hwin]
    have hQpos : (0 : ℝ) < Fintype.card Q_out := Nat.cast_pos.mpr Fintype.card_pos
    have hReindex :
        (∑ i : P_out, ∑ k : DIdx, cInd i r k) =
          ∑ R : R_out, (Fintype.card Q_out : ℝ) *
            coordConsistentProb (V.localView P_r R) (candList R) := by
      rw [← Fintype.sum_prod_type (f := fun ik : P_out × DIdx => cInd ik.1 r ik.2)]
      simp_rw [hRewrite]
      rw [eInc.sum_comp (fun Rj : R_out × Q_out =>
        if V.localView P_r Rj.1 Rj.2 ∈ coordProjSet (candList Rj.1) Rj.2 then (1 : ℝ) else 0),
        Fintype.sum_prod_type]
      refine sum_congr rfl fun R _ => ?_
      unfold coordConsistentProb
      rw [ite_eq_right Fintype.card_ne_zero, mul_div_cancel₀ _ (ne_of_gt hQpos),
        sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    rw [hReindex]
    have hPerOuter : ∀ R : R_out,
        coordConsistentProb (V.localView P_r R) (candList R) ≤
          (L : ℝ) * setAgr (V.localView P_r R) (V.acceptingViews R) := fun R =>
      (coordConsistentProb_le_mul_setAgr _ _ (hCandCard R)).trans
        (mul_le_mul_of_nonneg_left (setAgr_mono _ (hCandSub R)) (Nat.cast_nonneg L))
    have hOCpos : (0 : ℝ) < Fintype.card R_out := Nat.cast_pos.mpr Fintype.card_pos
    have hOutBound :
        (∑ R : R_out, setAgr (V.localView P_r R) (V.acceptingViews R)) ≤
          (Fintype.card R_out : ℝ) * Δ := by
      have ho := hOuterSound P_r
      unfold LocalTest.robustAgr at ho
      rw [ite_eq_right Fintype.card_ne_zero, div_le_iff₀ hOCpos] at ho
      linarith
    calc
      ∑ R : R_out, (Fintype.card Q_out : ℝ) *
            coordConsistentProb (V.localView P_r R) (candList R)
        ≤ ∑ R : R_out, (Fintype.card Q_out : ℝ) *
            ((L : ℝ) * setAgr (V.localView P_r R) (V.acceptingViews R)) :=
          sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hPerOuter R) (Nat.cast_nonneg _)
      _ = (Fintype.card Q_out : ℝ) * L *
            ∑ R : R_out, setAgr (V.localView P_r R) (V.acceptingViews R) := by
          simp_rw [← mul_assoc, ← mul_sum]
      _ ≤ (Fintype.card Q_out : ℝ) * L * ((Fintype.card R_out : ℝ) * Δ) :=
          mul_le_mul_of_nonneg_left hOutBound (by positivity)
      _ = (Fintype.card R_out : ℝ) * Fintype.card Q_out * ((L : ℝ) * Δ) := by ring
      _ = (Fintype.card P_out : ℝ) * Fintype.card DIdx * ((L : ℝ) * Δ) := by rw [← hCardEq]
  -- Step 6: Combine pointwise, bad-agreement, and outer-consistency sums.
  have hIRpos : (0 : ℝ) < Fintype.card (P_out × R_in) := Nat.cast_pos.mpr Fintype.card_pos
  have hDpos : (0 : ℝ) < Fintype.card DIdx := Nat.cast_pos.mpr Fintype.card_pos
  unfold LocalTest.robustAgr
  rw [ite_eq_right Fintype.card_ne_zero, div_le_iff₀ hIRpos]
  have hMulD :
      (∑ ir : P_out × R_in, setAgr (V'.localView π ir) (V'.acceptingViews ir)) *
        Fintype.card DIdx ≤
      (δ + (L : ℝ) * Δ) * Fintype.card (P_out × R_in) * Fintype.card DIdx := by
    rw [sum_mul]
    calc
      ∑ ir : P_out × R_in,
            setAgr (V'.localView π ir) (V'.acceptingViews ir) * Fintype.card DIdx
        ≤ ∑ ir : P_out × R_in,
            ∑ k : DIdx, (cInd ir.1 ir.2 k + badAgr (inc ir.1 k).1 (inc ir.1 k).2 ir.2) :=
          sum_le_sum fun ir _ => hPointwise ir.1 ir.2
      _ = (∑ r : R_in, ∑ i : P_out, ∑ k : DIdx, cInd i r k) +
            (∑ ir : P_out × R_in, ∑ k : DIdx, badAgr (inc ir.1 k).1 (inc ir.1 k).2 ir.2) := by
          simp_rw [sum_add_distrib]
          congr 1
          rw [Fintype.sum_prod_type_right]
      _ ≤ (∑ _r : R_in, (Fintype.card P_out : ℝ) * Fintype.card DIdx * ((L : ℝ) * Δ)) +
            (Fintype.card P_out : ℝ) * Fintype.card DIdx * Fintype.card R_in * δ :=
          add_le_add (sum_le_sum fun r _ => hCSumPerR r) hBadSum
      _ = (δ + (L : ℝ) * Δ) * Fintype.card (P_out × R_in) * Fintype.card DIdx := by
          simp [Fintype.card_prod]
          ring
  nlinarith

/-- Optimal robust-soundness form of modular `dPCP` composition:
`(composeLocalTest V inc D_dec).maxRobustAgr ≤ δ + L · V.maxRobustAgr`. -/
theorem maxRobustAgr_composeLocalTest_le
    {P_out R_out Q_out P_in R_in Q_in DIdx A Γ : Type*} {L : ℕ} {δ : ℝ}
    [Fintype P_out] [DecidableEq P_out] [Nonempty P_out]
    [Fintype R_out] [DecidableEq R_out] [Nonempty R_out]
    [Fintype Q_out] [Nonempty Q_out]
    [Fintype P_in] [DecidableEq P_in]
    [Fintype R_in] [Nonempty R_in]
    [Fintype Q_in] [Nonempty Q_in]
    [Fintype DIdx] [Nonempty DIdx]
    [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    (V : LocalTest P_out R_out Q_out A)
    {inc : P_out → DIdx → R_out × Q_out} (hInc : V.IsValidIncidence inc)
    (D_dec : PCPDecoder R_out Q_out R_in P_in A Γ Q_in)
    (hInnerSound : D_dec.HasRobustSoundness V.Accepts L δ) :
    (composeLocalTest V inc D_dec).maxRobustAgr ≤ δ + (L : ℝ) * V.maxRobustAgr :=
  ((composeLocalTest V inc D_dec).maxRobustAgr_le_iff _).2 fun π =>
    robustAgr_composeLocalTest_le V hInc D_dec V.robustAgr_le_maxRobustAgr hInnerSound π

/-- Standard acceptance-probability corollary of modular `dPCP` composition. -/
theorem acceptProb_composeLocalTest_le
    {P_out R_out Q_out P_in R_in Q_in DIdx A Γ : Type*} {L : ℕ} {Δ δ : ℝ}
    [Fintype P_out] [Nonempty P_out]
    [Fintype R_out] [Nonempty R_out]
    [Fintype Q_out] [Nonempty Q_out]
    [Fintype R_in] [Nonempty R_in]
    [Fintype Q_in] [Nonempty Q_in]
    [Finite DIdx] [Nonempty DIdx]
    [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype Γ] [DecidableEq Γ]
    (V : LocalTest P_out R_out Q_out A)
    {inc : P_out → DIdx → R_out × Q_out} (hInc : V.IsValidIncidence inc)
    (D_dec : PCPDecoder R_out Q_out R_in P_in A Γ Q_in)
    (hOuterSound : ∀ P_out_proof : P_out → A, V.robustAgr P_out_proof ≤ Δ)
    (hInnerSound : D_dec.HasRobustSoundness V.Accepts L δ)
    (π : R_out × P_in → Γ) :
    (composeLocalTest V inc D_dec).acceptProb π ≤ δ + (L : ℝ) * Δ := by
  let := Fintype.ofFinite DIdx
  exact ((composeLocalTest V inc D_dec).acceptProb_le_robustAgr π).trans
    (robustAgr_composeLocalTest_le V hInc D_dec hOuterSound hInnerSound π)

/-! ### Concrete Non-Vacuity Witnesses (`L = 1` Hadamard Decoder & `L = 2` Multi-Witness Decoder) -/

/-- Explicit enumeration `Fin 4 ≃ (Fin 2 → Bool)` of 2-bit strings. -/
def enumTwoBits : Fin 4 ≃ (Fin 2 → Bool) where
  toFun t i := if i.val = 0 then decide (t.val % 2 = 1) else decide (t.val / 2 = 1)
  invFun x :=
    ⟨(if x 0 then 1 else 0) + 2 * (if x 1 then 1 else 0), by split_ifs <;> omega⟩
  left_inv t := by fin_cases t <;> rfl
  right_inv x := by
    funext i
    rcases i with ⟨_ | _ | k, hk⟩
    · cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1]
    · cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1]
    · omega

open Classical in
/-- Concrete 2-bit Hadamard `PCPDecoder` built directly on `Cslib.BitString.hadamardCode`:
reads all 4 Hadamard codeword coordinates and outputs `some (y j)` iff the view matches the
Hadamard encoding of a satisfying 2-bit witness `y`. -/
noncomputable def hadamard2BitDecoder {C : Type*} (satPred : C → (Fin 2 → Bool) → Prop) :
    PCPDecoder C (Fin 2) Unit (Fin 2 → Bool) Bool Bool (Fin 4) where
  query := fun _ _ _ t => enumTwoBits t
  decode := fun c j _ w =>
    if h : ∃ y : Fin 2 → Bool,
        satPred c y ∧ ∀ t : Fin 4, w t = BitString.hadamardCode y (enumTwoBits t)
    then some (Classical.choose h j)
    else none

/-- Satisfiable 4-coin, 2-bit outer `LocalTest` accepting only the all-false 2-bit view. -/
def satConstZeroOuter : LocalTest (Fin 2) (Fin 4) (Fin 2) Bool where
  query := fun _ j => j
  Accepts _ w := w = fun _ => false

/-- Unsatisfiable 4-coin, 2-bit outer `LocalTest` demanding all four 2-bit assignments. -/
def unsatAllFourOuter : LocalTest (Fin 2) (Fin 4) (Fin 2) Bool where
  query := fun _ j => j
  Accepts c w := w = enumTwoBits c

/-- Regular incidence bijection for 4-coin, 2-position outer verifiers. -/
def allFour2BitInc : Fin 2 → Fin 4 → Fin 4 × Fin 2 :=
  fun i k => (k, i)

/-- **Concrete non-vacuity witness A (`L = 1`, Hadamard `dPCP` composition)**:
`hadamard2BitDecoder` is `2`-proof-regular, complete, and `(1, 0)`-robustly sound on
`unsatAllFourOuter`; composing it yields `acceptProb = 1` and `robustAgr = 1` on the satisfiable
outer test, and `maxRobustAgr ≤ 1 / 2` with exact proof degree `2` on the unsatisfiable test. -/
theorem hadamard2Bit_composition_witness :
    (hadamard2BitDecoder unsatAllFourOuter.Accepts).IsProofRegular 2 ∧
      (hadamard2BitDecoder satConstZeroOuter.Accepts).IsComplete satConstZeroOuter.Accepts ∧
      (hadamard2BitDecoder unsatAllFourOuter.Accepts).HasRobustSoundness
        unsatAllFourOuter.Accepts 1 0 ∧
      unsatAllFourOuter.IsValidIncidence allFour2BitInc ∧
      (∃ π_sat,
        (composeLocalTest satConstZeroOuter allFour2BitInc
          (hadamard2BitDecoder satConstZeroOuter.Accepts)).acceptProb π_sat = 1 ∧
        (composeLocalTest satConstZeroOuter allFour2BitInc
          (hadamard2BitDecoder satConstZeroOuter.Accepts)).robustAgr π_sat = 1) ∧
      (composeLocalTest unsatAllFourOuter allFour2BitInc
        (hadamard2BitDecoder unsatAllFourOuter.Accepts)).maxRobustAgr ≤ 1 / 2 ∧
      (composeLocalTest unsatAllFourOuter allFour2BitInc
        (hadamard2BitDecoder unsatAllFourOuter.Accepts)).IsProofRegular 2 := by
  have hHInj : ∀ y₁ y₂ : Fin 2 → Bool,
      (∀ t : Fin 4, BitString.hadamardCode y₁ (enumTwoBits t) =
        BitString.hadamardCode y₂ (enumTwoBits t)) → y₁ = y₂ := by
    intro y₁ y₂ hall
    refine BitString.hadamardCode_injective (funext fun a => ?_)
    have ht := hall (enumTwoBits.symm a)
    simpa only [Equiv.apply_symm_apply] using ht
  have hDecReg : ∀ sp : Fin 4 → (Fin 2 → Bool) → Prop,
      (hadamard2BitDecoder sp).IsProofRegular 2 := by
    intro sp c p
    unfold PCPDecoder.probeIncidence hadamard2BitDecoder
    dsimp only
    let t₀ := enumTwoBits.symm p
    have hfilt : (univ.filter fun jrt : Fin 2 × Unit × Fin 4 => enumTwoBits jrt.2.2 = p) =
        {(0, (), t₀), (1, (), t₀)} := by
      ext ⟨j, r, t⟩
      rcases r with ⟨⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · intro htp
        have ht : t = t₀ := by dsimp [t₀]; rw [← htp, enumTwoBits.symm_apply_apply]
        rcases j with ⟨_ | _ | k, hk⟩
        · exact Or.inl ⟨rfl, ht⟩
        · exact Or.inr ⟨rfl, ht⟩
        · omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact enumTwoBits.apply_symm_apply p
    rw [hfilt]
    exact card_pair (by intro h; cases h)
  have hComp : ∀ sp : Fin 4 → (Fin 2 → Bool) → Prop,
      (hadamard2BitDecoder sp).IsComplete sp := by
    intro sp c y hy
    refine ⟨BitString.hadamardCode y, fun j _ => ?_⟩
    unfold hadamard2BitDecoder PCPDecoder.localView
    dsimp only
    have hne : ∃ y' : Fin 2 → Bool,
        sp c y' ∧ ∀ t : Fin 4,
          BitString.hadamardCode y (enumTwoBits t) = BitString.hadamardCode y' (enumTwoBits t) :=
      ⟨y, hy, fun _ => rfl⟩
    rw [dite_eq_left hne]
    have hspec := Classical.choose_spec hne
    exact congrArg some (congrFun (hHInj y _ hspec.2).symm j)
  have hSoundUnsat :
      (hadamard2BitDecoder unsatAllFourOuter.Accepts).HasRobustSoundness
        unsatAllFourOuter.Accepts 1 0 := by
    intro c π
    let cand : Finset (Fin 2 → Bool) := {enumTwoBits c}
    refine ⟨cand, by simp [cand], ?_, ?_⟩
    · intro y hy
      rw [mem_singleton.1 hy]
      rfl
    · unfold PCPDecoder.funcRobustErr
      have hbadEmpty : ∀ (j : Fin 2) (r : Unit),
          (hadamard2BitDecoder unsatAllFourOuter.Accepts).funcBadViews
            (fun _ y j => y j) c j r cand = ∅ := by
        intro j r
        rw [eq_empty_iff_forall_notMem]
        intro w hw
        rw [PCPDecoder.mem_funcBadViews_iff] at hw
        obtain ⟨a, hdec, hne_a⟩ := hw
        unfold hadamard2BitDecoder at hdec
        dsimp only at hdec
        split_ifs at hdec with hmne
        cases hdec
        have hyc : Classical.choose hmne = enumTwoBits c := (Classical.choose_spec hmne).1
        exact hne_a (enumTwoBits c) (mem_singleton_self _) (by rw [hyc])
      simp [hbadEmpty]
  have hIncU : unsatAllFourOuter.IsValidIncidence allFour2BitInc := by
    refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro p₁ p₂ h; cases p₁; cases p₂; cases h; rfl
    · intro Rj; exact ⟨(Rj.2, Rj.1), rfl⟩
  have hIncS : satConstZeroOuter.IsValidIncidence allFour2BitInc := ⟨fun _ _ => rfl, hIncU.2⟩
  have hOuterHalf : ∀ P_out : Fin 2 → Bool, unsatAllFourOuter.robustAgr P_out ≤ 1 / 2 := by
    intro P_out
    unfold LocalTest.robustAgr
    simp only [Fintype.card_fin, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
    have hSing : ∀ c : Fin 4, unsatAllFourOuter.acceptingViews c = {enumTwoBits c} := by
      intro c
      ext w
      simp [unsatAllFourOuter]
    have hSetSing : ∀ c : Fin 4,
        setAgr (unsatAllFourOuter.localView P_out c) (unsatAllFourOuter.acceptingViews c) =
          relAgr P_out (enumTwoBits c) := by
      intro c
      rw [hSing c]
      unfold setAgr
      rw [dite_eq_left (singleton_nonempty _), sup'_singleton]
      rfl
    simp_rw [hSetSing]
    rw [Fin.sum_univ_four]
    unfold relAgr
    simp only [Fintype.card_fin, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
    have hsum4 :
        (univ.filter fun j : Fin 2 => P_out j = enumTwoBits 0 j).card +
        (univ.filter fun j : Fin 2 => P_out j = enumTwoBits 1 j).card +
        (univ.filter fun j : Fin 2 => P_out j = enumTwoBits 2 j).card +
        (univ.filter fun j : Fin 2 => P_out j = enumTwoBits 3 j).card = 4 := by
      have h01 : ∀ b0 b1 : Bool,
          let f : Fin 2 → Bool := fun j => if j.val = 0 then b0 else b1
          (univ.filter fun j : Fin 2 => f j = enumTwoBits 0 j).card +
          (univ.filter fun j : Fin 2 => f j = enumTwoBits 1 j).card +
          (univ.filter fun j : Fin 2 => f j = enumTwoBits 2 j).card +
          (univ.filter fun j : Fin 2 => f j = enumTwoBits 3 j).card = 4 := by
        decide
      have hP_out : P_out = fun j : Fin 2 => if j.val = 0 then P_out 0 else P_out 1 := by
        funext j
        fin_cases j <;> rfl
      rw [hP_out]
      exact h01 (P_out 0) (P_out 1)
    have hreal4 :
        ((univ.filter fun j : Fin 2 => P_out j = enumTwoBits 0 j).card : ℝ) +
        ((univ.filter fun j : Fin 2 => P_out j = enumTwoBits 1 j).card : ℝ) +
        ((univ.filter fun j : Fin 2 => P_out j = enumTwoBits 2 j).card : ℝ) +
        ((univ.filter fun j : Fin 2 => P_out j = enumTwoBits 3 j).card : ℝ) = 4 := by
      exact_mod_cast hsum4
    linarith
  obtain ⟨π_sat, _, hAccSat, hRobSat⟩ :=
    composeLocalTest_complete satConstZeroOuter hIncS.1 (hComp satConstZeroOuter.Accepts)
      (P_out_proof := fun _ => false) (fun _ => rfl)
  refine ⟨hDecReg _, hComp _, hSoundUnsat, hIncU, ⟨π_sat, hAccSat, hRobSat⟩, ?_,
    isProofRegular_composeLocalTest unsatAllFourOuter hIncU (hDecReg _)⟩
  rw [(composeLocalTest unsatAllFourOuter allFour2BitInc
    (hadamard2BitDecoder unsatAllFourOuter.Accepts)).maxRobustAgr_le_iff]
  intro π
  have hb := robustAgr_composeLocalTest_le unsatAllFourOuter hIncU
    (hadamard2BitDecoder unsatAllFourOuter.Accepts) hOuterHalf hSoundUnsat π
  linarith

/-- Disjoint-pair 3-coin outer `LocalTest` over `Fin 6` where every coin has `2` distinct
accepting views (`L = 2`) and `maxRobustAgr ≤ 1 / 3`. -/
def disjointPairsFin6Outer : LocalTest (Fin 2) (Fin 3) (Fin 2) (Fin 6) where
  query := fun _ j => j
  Accepts c w :=
    (w 0 = ⟨2 * c.val, by omega⟩ ∧ w 1 = ⟨2 * c.val, by omega⟩) ∨
      (w 0 = ⟨2 * c.val + 1, by omega⟩ ∧ w 1 = ⟨2 * c.val + 1, by omega⟩)

/-- Regular incidence bijection for 3-coin, 2-position outer verifiers. -/
def allThree2CoordInc : Fin 2 → Fin 3 → Fin 3 × Fin 2 :=
  fun i k => (k, i)

open Classical in
/-- Direct 2-symbol decoder over `Fin 6` with list size `L = 2` and `δ = 0`. -/
noncomputable def direct2PairFin6Decoder :
    PCPDecoder (Fin 3) (Fin 2) Unit (Fin 2) (Fin 6) (Fin 6) (Fin 2) where
  query := fun _ _ _ t => t
  decode c j _ w := if disjointPairsFin6Outer.Accepts c w then some (w j) else none

/-- **Concrete non-vacuity witness B (`L = 2` multi-witness list decoding)**: every coin of
`disjointPairsFin6Outer` has `2` accepting views, outer `maxRobustAgr ≤ 1 / 3`, and
`composeLocalTest` achieves nontrivial soundness `maxRobustAgr ≤ 2 / 3 < 1`. -/
theorem multiWitness_L2_composition_witness :
    (∀ c : Fin 3, (disjointPairsFin6Outer.acceptingViews c).card = 2) ∧
      disjointPairsFin6Outer.maxRobustAgr ≤ 1 / 3 ∧
      direct2PairFin6Decoder.HasRobustSoundness disjointPairsFin6Outer.Accepts 2 0 ∧
      (composeLocalTest disjointPairsFin6Outer allThree2CoordInc
        direct2PairFin6Decoder).maxRobustAgr ≤ 2 / 3 := by
  have hCard2 : ∀ c : Fin 3, (disjointPairsFin6Outer.acceptingViews c).card = 2 := by
    intro c
    let y₀ : Fin 2 → Fin 6 := fun _ => ⟨2 * c.val, by omega⟩
    let y₁ : Fin 2 → Fin 6 := fun _ => ⟨2 * c.val + 1, by omega⟩
    have hset : disjointPairsFin6Outer.acceptingViews c = {y₀, y₁} := by
      ext w
      simp only [LocalTest.mem_acceptingViews, mem_insert, mem_singleton, disjointPairsFin6Outer]
      constructor
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
        · left; funext j; fin_cases j <;> simp_all [y₀]
        · right; funext j; fin_cases j <;> simp_all [y₁]
      · rintro (rfl | rfl) <;> simp [y₀, y₁]
    have hne : y₀ ≠ y₁ := by
      intro h
      have hv := congrArg Fin.val (congrFun h 0)
      simp [y₀, y₁] at hv
    rw [hset, card_pair hne]
  have hOuterThird : ∀ P_out : Fin 2 → Fin 6, disjointPairsFin6Outer.robustAgr P_out ≤ 1 / 3 := by
    intro P_out
    unfold LocalTest.robustAgr
    simp only [Fintype.card_fin, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
    have hPerC : ∀ c : Fin 3,
        setAgr (disjointPairsFin6Outer.localView P_out c)
          (disjointPairsFin6Outer.acceptingViews c) ≤
          ((if (P_out 0).val / 2 = c.val then (1 : ℝ) else 0) +
           (if (P_out 1).val / 2 = c.val then (1 : ℝ) else 0)) / 2 := by
      intro c
      rw [setAgr_le_iff _ _ (by positivity)]
      intro w hw
      have hpred := (disjointPairsFin6Outer.mem_acceptingViews c w).1 hw
      unfold relAgr disjointPairsFin6Outer LocalTest.localView
      simp only [Fintype.card_fin, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have hsub : ∀ j : Fin 2,
          (if P_out j = w j then (1 : ℝ) else 0) ≤
            if (P_out j).val / 2 = c.val then 1 else 0 := by
        intro j
        split_ifs with heq hdiv
        · norm_num
        · exfalso
          apply hdiv
          rw [heq]
          rcases hpred with (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> fin_cases j
          · change (w 0).val / 2 = c.val; rw [h0]; dsimp only; omega
          · change (w 1).val / 2 = c.val; rw [h1]; dsimp only; omega
          · change (w 0).val / 2 = c.val; rw [h0]; dsimp only; omega
          · change (w 1).val / 2 = c.val; rw [h1]; dsimp only; omega
        · norm_num
        · norm_num
      have hcard_sum :
          ((univ.filter fun j : Fin 2 => P_out j = w j).card : ℝ) =
            (if P_out 0 = w 0 then (1 : ℝ) else 0) + (if P_out 1 = w 1 then (1 : ℝ) else 0) := by
        rw [card_filter, Nat.cast_sum, Fin.sum_univ_two]
        split_ifs <;> norm_num
      rw [hcard_sum]
      linarith [hsub 0, hsub 1]
    have hDivSum : ∀ a : Fin 6,
        (∑ c : Fin 3, if a.val / 2 = c.val then (1 : ℝ) else 0) = 1 := by
      intro a
      let c₀ : Fin 3 := ⟨a.val / 2, by omega⟩
      rw [sum_eq_single c₀]
      · simp [c₀]
      · intro c _ hc
        exact ite_eq_right fun heq => hc (Fin.ext heq.symm)
      · intro hn; exact (hn (mem_univ _)).elim
    have hSum3 :
        (∑ c : Fin 3, setAgr (disjointPairsFin6Outer.localView P_out c)
          (disjointPairsFin6Outer.acceptingViews c)) ≤ 1 := by
      calc
        ∑ c : Fin 3, setAgr (disjointPairsFin6Outer.localView P_out c)
            (disjointPairsFin6Outer.acceptingViews c)
          ≤ ∑ c : Fin 3, (((if (P_out 0).val / 2 = c.val then (1 : ℝ) else 0) +
              (if (P_out 1).val / 2 = c.val then (1 : ℝ) else 0)) / 2) :=
            sum_le_sum fun c _ => hPerC c
        _ = ((∑ c : Fin 3, if (P_out 0).val / 2 = c.val then (1 : ℝ) else 0) +
              (∑ c : Fin 3, if (P_out 1).val / 2 = c.val then (1 : ℝ) else 0)) / 2 := by
            rw [← sum_div, sum_add_distrib]
        _ = 1 := by rw [hDivSum (P_out 0), hDivSum (P_out 1)]; norm_num
    linarith
  have hMaxOuter : disjointPairsFin6Outer.maxRobustAgr ≤ 1 / 3 :=
    (disjointPairsFin6Outer.maxRobustAgr_le_iff _).2 hOuterThird
  have hDecSound :
      direct2PairFin6Decoder.HasRobustSoundness disjointPairsFin6Outer.Accepts 2 0 := by
    intro c π
    refine ⟨disjointPairsFin6Outer.acceptingViews c, le_of_eq (hCard2 c),
      fun y hy => (disjointPairsFin6Outer.mem_acceptingViews c y).1 hy, ?_⟩
    unfold PCPDecoder.funcRobustErr
    have hbad0 : ∀ (j : Fin 2) (r : Unit),
        direct2PairFin6Decoder.funcBadViews (fun _ y j => y j) c j r
          (disjointPairsFin6Outer.acceptingViews c) = ∅ := by
      intro j r
      rw [eq_empty_iff_forall_notMem]
      intro w hw
      rw [PCPDecoder.mem_funcBadViews_iff] at hw
      obtain ⟨a, hdec, hnot⟩ := hw
      unfold direct2PairFin6Decoder at hdec
      dsimp only at hdec
      split_ifs at hdec with hp
      cases hdec
      exact hnot w ((disjointPairsFin6Outer.mem_acceptingViews c w).2 hp) rfl
    simp [hbad0]
  have hInc : disjointPairsFin6Outer.IsValidIncidence allThree2CoordInc := by
    refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro p₁ p₂ h; cases p₁; cases p₂; cases h; rfl
    · intro Rj; exact ⟨(Rj.2, Rj.1), rfl⟩
  refine ⟨hCard2, hMaxOuter, hDecSound, ?_⟩
  rw [(composeLocalTest disjointPairsFin6Outer allThree2CoordInc
    direct2PairFin6Decoder).maxRobustAgr_le_iff]
  intro π
  have hb := robustAgr_composeLocalTest_le disjointPairsFin6Outer hInc direct2PairFin6Decoder
    hOuterThird hDecSound π
  linarith

/-! ## 6. Projection-Game Degree Reduction, Alphabet Reduction, and Biregularization -/

namespace ProjectionGame

/-- Fiber cloud `Σ v : V, {e : E // e ∈ I.rightIncEdges v}` splitting each right vertex into its
incident edges. -/
abbrev RightSlot {E U V A B : Type*} [Fintype E] [DecidableEq V]
    (I : ProjectionGame E U V A B) :=
  Σ v : V, { e : E // e ∈ I.rightIncEdges v }

/-- Canonical bijection `RightSlot I ≃ E`. -/
def rightSlotEquivEdge {E U V A B : Type*} [Fintype E] [DecidableEq V]
    (I : ProjectionGame E U V A B) : RightSlot I ≃ E where
  toFun ve := ve.2.1
  invFun e := ⟨I.rightVert e, ⟨e, (I.mem_rightIncEdges _ _).2 rfl⟩⟩
  left_inv ve := by
    rcases ve with ⟨v, ⟨e, he⟩⟩
    have hrv : I.rightVert e = v := (I.mem_rightIncEdges v e).1 he
    ext
    · exact hrv
    · simp
  right_inv _ := rfl

/-- Decidable equality on `RightSlot I` transported from `E`. -/
@[instance_reducible, instance 2000]
def instDecidableEqRightSlot {E U V A B : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (I : ProjectionGame E U V A B) : DecidableEq (RightSlot I) :=
  fun a b => decidable_of_iff ((rightSlotEquivEdge I) a = (rightSlotEquivEdge I) b)
    (rightSlotEquivEdge I).apply_eq_iff_eq

/-- Nonemptiness of `RightSlot I` transported from `E`. -/
instance instNonemptyRightSlot {E U V A B : Type*} [Fintype E] [Nonempty E] [DecidableEq V]
    (I : ProjectionGame E U V A B) : Nonempty (RightSlot I) :=
  ⟨(rightSlotEquivEdge I).symm (Classical.arbitrary E)⟩

/-- **Expander degree reduction**: replaces each right vertex `v` by its incident-edge cloud
equipped with a `D`-regular rotation map `H v : Cslib.RotationMap _ D`. -/
def degreeReduce {E U V A B D : Type*} [Fintype E] [DecidableEq V]
    (I : ProjectionGame E U V A B)
    (H : ∀ v : V, RotationMap { e : E // e ∈ I.rightIncEdges v } D) :
    ProjectionGame (RightSlot I × D) U (RightSlot I) A B where
  leftVert vek := I.leftVert ((H vek.1.1).neighbor vek.1.2 vek.2).1
  rightVert := Prod.fst
  proj vek := I.proj ((H vek.1.1).neighbor vek.1.2 vek.2).1

/-- **Degree reduction theorem**: replacing right-vertex clouds with `D`-regular expanders of
spectral expansion at most `λ` produces a right-`|D|`-regular projection game with
`|RightSlot I| = |E|`, preserving completeness `1 → 1`, and achieving value at most `I.val + λ`. -/
theorem degreeReduce_spec {E U V A B D : Type*} {lam : ℝ}
    [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype D] [Nonempty D]
    (I : ProjectionGame E U V A B)
    (H : ∀ v : V, RotationMap { e : E // e ∈ I.rightIncEdges v } D)
    (hSpec : ∀ v : V, (H v).spectralExpansion ≤ lam) :
    Fintype.card (RightSlot I) = Fintype.card E ∧
      (I.degreeReduce H).IsRightRegular (Fintype.card D) ∧
      (I.val = 1 → (I.degreeReduce H).val = 1) ∧
      (I.degreeReduce H).val ≤ I.val + lam := by
  let I' := I.degreeReduce H
  have hCardSlot : Fintype.card (RightSlot I) = Fintype.card E :=
    Fintype.card_congr (rightSlotEquivEdge I)
  have hRReg : I'.IsRightRegular (Fintype.card D) := by
    intro ve
    have hcard : (I'.rightIncEdges ve).card = (univ : Finset D).card := by
      refine card_bij (fun vek _ => vek.2) (fun _ _ => mem_univ _) ?_ ?_
      · intro vek₁ h₁ vek₂ h₂ h2
        exact Prod.ext
          (((I'.mem_rightIncEdges ve _).1 h₁).trans ((I'.mem_rightIncEdges ve _).1 h₂).symm) h2
      · intro k _
        exact ⟨(ve, k), (I'.mem_rightIncEdges ve _).2 rfl, rfl⟩
    rw [rightDeg, hcard, card_univ]
  have hComp : I.val = 1 → I'.val = 1 := by
    rw [I.val_eq_one_iff, I'.val_eq_one_iff]
    rintro ⟨L₁, L₂, hall⟩
    refine ⟨L₁, fun ve => L₂ ve.1, fun vek => ?_⟩
    let j := (H vek.1.1).neighbor vek.1.2 vek.2
    have hjv : I.rightVert j.1 = vek.1.1 := (I.mem_rightIncEdges _ _).1 j.2
    change I.proj j.1 (L₁ (I.leftVert j.1)) = L₂ vek.1.1
    rw [hall j.1, hjv]
  refine ⟨hCardSlot, hRReg, hComp, ?_⟩
  rw [I'.val_le_iff]
  intro L₁' L₂'
  let Cloud (v : V) := { e : E // e ∈ I.rightIncEdges v }
  let X (v : V) (σ : B) : Finset (Cloud v) := univ.filter fun i : Cloud v => L₂' ⟨v, i⟩ = σ
  let Y (v : V) (σ : B) : Finset (Cloud v) :=
    univ.filter fun j : Cloud v => I.proj j.1 (L₁' (I.leftVert j.1)) = σ
  have hSatCountI' :
      (I'.satCount L₁' L₂' : ℝ) =
        ∑ v : V, ∑ σ : B, (#((H v).interedges (X v σ) (Y v σ)) : ℝ) := by
    classical
    have hnat :
        I'.satCount L₁' L₂' = ∑ v : V, ∑ σ : B, #((H v).interedges (X v σ) (Y v σ)) := by
      unfold satCount
      have hPerV : ∀ v : V,
          (∑ σ : B, #((H v).interedges (X v σ) (Y v σ))) =
          (univ.filter fun ik : Cloud v × D =>
            I.proj ((H v).neighbor ik.1 ik.2).1 (L₁' (I.leftVert ((H v).neighbor ik.1 ik.2).1)) =
              L₂' ⟨v, ik.1⟩).card := by
        intro v
        rw [← card_biUnion]
        · congr 1
          ext ik
          simp only [mem_biUnion, mem_univ, true_and, RotationMap.mem_interedges, mem_filter, X, Y]
          exact ⟨fun ⟨σ, h1, h2⟩ => h2.trans h1.symm, fun h => ⟨L₂' ⟨v, ik.1⟩, rfl, h⟩⟩
        · intro σ₁ _ σ₂ _ hne
          dsimp only [Function.onFun]
          rw [disjoint_left]
          intro ik h1 h2
          rw [RotationMap.mem_interedges] at h1 h2
          have hx1 : L₂' ⟨v, ik.1⟩ = σ₁ := (mem_filter.1 h1.1).2
          have hx2 : L₂' ⟨v, ik.1⟩ = σ₂ := (mem_filter.1 h2.1).2
          exact hne (hx1.symm.trans hx2)
      rw [sum_congr rfl fun v _ => hPerV v, ← card_sigma]
      refine card_bij (fun vek _ => ⟨vek.1.1, (vek.1.2, vek.2)⟩) ?_ ?_ ?_
      · intro vek hvek
        exact mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hvek).2⟩⟩
      · rintro ⟨⟨v₁, i₁⟩, k₁⟩ _ ⟨⟨v₂, i₂⟩, k₂⟩ _ h
        cases h; rfl
      · rintro ⟨v, ⟨i, k⟩⟩ hmem
        exact ⟨(⟨v, i⟩, k), mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_sigma.1 hmem).2).2⟩, rfl⟩
    exact_mod_cast hnat
  let b₀ : B := Classical.arbitrary B
  have hexMaxI : ∀ v : V, Nonempty (Cloud v) →
      ∃ i₀ : Cloud v, ∀ i : Cloud v, (Y v (L₂' ⟨v, i⟩)).card ≤ (Y v (L₂' ⟨v, i₀⟩)).card := by
    intro v hne
    obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_sup' univ_nonempty
      (fun i : Cloud v => (Y v (L₂' ⟨v, i⟩)).card)
    exact ⟨i₀, fun i => hi₀ ▸ le_sup' (fun j : Cloud v => (Y v (L₂' ⟨v, j⟩)).card) (mem_univ i)⟩
  classical
  let L₂_opt : V → B := fun v =>
    if hne : Nonempty (Cloud v) then L₂' ⟨v, Classical.choose (hexMaxI v hne)⟩ else b₀
  have hPerVertex : ∀ v : V,
      (∑ σ : B, (#((H v).interedges (X v σ) (Y v σ)) : ℝ)) ≤
        (Fintype.card D : ℝ) *
          ((I.rightIncEdges v).filter fun e =>
            I.proj e (L₁' (I.leftVert e)) = L₂_opt (I.rightVert e)).card +
          lam * Fintype.card D * I.rightDeg v := by
    intro v
    rcases isEmpty_or_nonempty (Cloud v) with hEmp | hNe
    · have hX0 : ∀ σ : B, #((H v).interedges (X v σ) (Y v σ)) = 0 := by
        intro σ
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro ik _
        exact hEmp.false ik.1
      have hInc0 : I.rightIncEdges v = ∅ :=
        eq_empty_iff_forall_notMem.2 fun e he => hEmp.false ⟨e, he⟩
      simp [hX0, hInc0, rightDeg]
    · have hCardCloud : Fintype.card (Cloud v) = I.rightDeg v := Fintype.card_coe _
      have hDegPos : (0 : ℝ) < I.rightDeg v := by
        rw [← hCardCloud]; exact Nat.cast_pos.mpr Fintype.card_pos
      have hEML : ∀ σ : B,
          (#((H v).interedges (X v σ) (Y v σ)) : ℝ) ≤
            (Fintype.card D : ℝ) * (X v σ).card * (Y v σ).card / I.rightDeg v +
              lam * Fintype.card D * √(((X v σ).card : ℝ) * (Y v σ).card) := by
        intro σ
        have heml := (H v).abs_card_interedges_sub_le_mul_sqrt (X v σ) (Y v σ)
        rw [hCardCloud] at heml
        have hlam_step :
            (H v).spectralExpansion * Fintype.card D * √(((X v σ).card : ℝ) * (Y v σ).card) ≤
              lam * Fintype.card D * √(((X v σ).card : ℝ) * (Y v σ).card) := by
          gcongr
          exact hSpec v
        linarith [(abs_le.1 heml).2]
      have hSumX : (∑ σ : B, ((X v σ).card : ℝ)) = I.rightDeg v := by
        have hnat : (∑ σ : B, (X v σ).card) = Fintype.card (Cloud v) := by
          have hp := card_eq_sum_card_fiberwise (f := fun i : Cloud v => L₂' ⟨v, i⟩)
            (s := univ) (t := univ) (fun _ _ => mem_univ _)
          simpa [X] using hp.symm
        rw [← hCardCloud]; exact_mod_cast hnat
      have hSumY : (∑ σ : B, ((Y v σ).card : ℝ)) = I.rightDeg v := by
        have hnat : (∑ σ : B, (Y v σ).card) = Fintype.card (Cloud v) := by
          have hp := card_eq_sum_card_fiberwise
            (f := fun j : Cloud v => I.proj j.1 (L₁' (I.leftVert j.1)))
            (s := univ) (t := univ) (fun _ _ => mem_univ _)
          simpa [Y] using hp.symm
        rw [← hCardCloud]; exact_mod_cast hnat
      have hCS : (∑ σ : B, √(((X v σ).card : ℝ) * (Y v σ).card)) ≤ I.rightDeg v := by
        have hcs := Real.expect_mul_le_sqrt_mul_sqrt (univ : Finset B)
          (fun σ => √((X v σ).card : ℝ)) (fun σ => √((Y v σ).card : ℝ))
        have hSpos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
        have hdiv_nn : 0 ≤ (I.rightDeg v : ℝ) / Fintype.card B := by positivity
        simp only [Fintype.expect_eq_sum_div_card, Real.sq_sqrt (Nat.cast_nonneg _),
          ← Real.sqrt_mul (Nat.cast_nonneg _), hSumX, hSumY, Real.mul_self_sqrt hdiv_nn] at hcs
        exact (div_le_div_iff_of_pos_right hSpos).1 hcs
      have hOptTerm :
          (∑ σ : B, (Fintype.card D : ℝ) * (X v σ).card * (Y v σ).card / I.rightDeg v) ≤
            (Fintype.card D : ℝ) *
              (((I.rightIncEdges v).filter fun e =>
                I.proj e (L₁' (I.leftVert e)) = L₂_opt (I.rightVert e)).card : ℝ) := by
        have hProdLe :
            (∑ σ : B, ((X v σ).card : ℝ) * (Y v σ).card) ≤
              (I.rightDeg v : ℝ) * (Y v (L₂_opt v)).card := by
          have hL2_eq : L₂_opt v = L₂' ⟨v, Classical.choose (hexMaxI v hNe)⟩ := dite_eq_left hNe
          have hMax := Classical.choose_spec (hexMaxI v hNe)
          have hFiber :
              (∑ σ : B, ((X v σ).card : ℝ) * (Y v σ).card) =
                ∑ i : Cloud v, ((Y v (L₂' ⟨v, i⟩)).card : ℝ) := by
            symm
            rw [← sum_fiberwise_of_maps_to (g := fun i : Cloud v => L₂' ⟨v, i⟩)
              (t := univ) (fun _ _ => mem_univ _)]
            refine sum_congr rfl fun σ _ => ?_
            have hcongr : ∀ i ∈ X v σ, ((Y v (L₂' ⟨v, i⟩)).card : ℝ) = (Y v σ).card :=
              fun i hi => by rw [(mem_filter.1 hi).2]
            change (∑ i ∈ X v σ, ((Y v (L₂' ⟨v, i⟩)).card : ℝ)) = _
            rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul]
          rw [hFiber, hL2_eq]
          calc
            ∑ i : Cloud v, ((Y v (L₂' ⟨v, i⟩)).card : ℝ)
              ≤ ∑ _i : Cloud v, ((Y v (L₂' ⟨v, Classical.choose (hexMaxI v hNe)⟩)).card : ℝ) :=
                sum_le_sum fun i _ => by exact_mod_cast hMax i
            _ = (I.rightDeg v : ℝ) * (Y v (L₂' ⟨v, Classical.choose (hexMaxI v hNe)⟩)).card := by
                simp [hCardCloud]
        have hYCard : (Y v (L₂_opt v)).card =
            ((I.rightIncEdges v).filter fun e =>
              I.proj e (L₁' (I.leftVert e)) = L₂_opt (I.rightVert e)).card := by
          refine card_bij (fun j _ => j.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro j hj
            have hrv : I.rightVert j.1 = v := (I.mem_rightIncEdges v _).1 j.2
            exact mem_filter.2 ⟨j.2, by rw [hrv]; exact (mem_filter.1 hj).2⟩
          · intro e he
            rcases mem_filter.1 he with ⟨heInc, heSat⟩
            have hrv : I.rightVert e = v := (I.mem_rightIncEdges v _).1 heInc
            rw [hrv] at heSat
            exact ⟨⟨e, heInc⟩, mem_filter.2 ⟨mem_univ _, heSat⟩, rfl⟩
        have hDiv :
            (∑ σ : B, (Fintype.card D : ℝ) * (X v σ).card * (Y v σ).card / I.rightDeg v) =
              (Fintype.card D : ℝ) / I.rightDeg v *
                ∑ σ : B, ((X v σ).card : ℝ) * (Y v σ).card := by
          rw [mul_sum]
          exact sum_congr rfl fun σ _ => by ring
        rw [hDiv, ← hYCard]
        calc
          (Fintype.card D : ℝ) / I.rightDeg v * ∑ σ : B, ((X v σ).card : ℝ) * (Y v σ).card
            ≤ (Fintype.card D : ℝ) / I.rightDeg v * ((I.rightDeg v : ℝ) * (Y v (L₂_opt v)).card) :=
              mul_le_mul_of_nonneg_left hProdLe (by positivity)
          _ = (Fintype.card D : ℝ) * (Y v (L₂_opt v)).card := by
              rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hDegPos)]
      have hlam_nn : 0 ≤ lam := (RotationMap.spectralExpansion_nonneg (H v)).trans (hSpec v)
      calc
        ∑ σ : B, (#((H v).interedges (X v σ) (Y v σ)) : ℝ)
          ≤ ∑ σ : B, ((Fintype.card D : ℝ) * (X v σ).card * (Y v σ).card / I.rightDeg v +
              lam * Fintype.card D * √(((X v σ).card : ℝ) * (Y v σ).card)) :=
            sum_le_sum fun σ _ => hEML σ
        _ = (∑ σ : B, (Fintype.card D : ℝ) * (X v σ).card * (Y v σ).card / I.rightDeg v) +
              lam * Fintype.card D * ∑ σ : B, √(((X v σ).card : ℝ) * (Y v σ).card) := by
            rw [sum_add_distrib, ← mul_sum]
        _ ≤ _ := add_le_add hOptTerm (mul_le_mul_of_nonneg_left hCS (by positivity))
  have hSumSatI :
      (∑ v : V, (((I.rightIncEdges v).filter fun e =>
        I.proj e (L₁' (I.leftVert e)) = L₂_opt (I.rightVert e)).card : ℝ)) =
      I.satCount L₁' L₂_opt := by
    have hnat :
        (∑ v : V, ((I.rightIncEdges v).filter fun e =>
          I.proj e (L₁' (I.leftVert e)) = L₂_opt (I.rightVert e)).card) =
        I.satCount L₁' L₂_opt := by
      unfold satCount rightIncEdges
      rw [card_eq_sum_card_fiberwise (f := I.rightVert) (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun v _ => ?_
      congr 1
      ext e
      simp [and_comm]
    exact_mod_cast hnat
  have hSumDeg : (∑ v : V, (I.rightDeg v : ℝ)) = Fintype.card E := by
    exact_mod_cast I.sum_rightDeg
  have hEpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hE'card : Fintype.card (RightSlot I × D) = Fintype.card E * Fintype.card D := by
    rw [Fintype.card_prod, hCardSlot]
  have hE'pos : (0 : ℝ) < Fintype.card (RightSlot I × D) := Nat.cast_pos.mpr Fintype.card_pos
  have hTotalCount :
      (I'.satCount L₁' L₂' : ℝ) ≤
        (Fintype.card D : ℝ) * I.satCount L₁' L₂_opt + lam * Fintype.card D * Fintype.card E := by
    rw [hSatCountI']
    calc
      ∑ v : V, ∑ σ : B, (#((H v).interedges (X v σ) (Y v σ)) : ℝ)
        ≤ ∑ v : V, ((Fintype.card D : ℝ) *
            (((I.rightIncEdges v).filter fun e =>
              I.proj e (L₁' (I.leftVert e)) = L₂_opt (I.rightVert e)).card : ℝ) +
            lam * Fintype.card D * I.rightDeg v) := sum_le_sum fun v _ => hPerVertex v
      _ = (Fintype.card D : ℝ) *
            (∑ v : V, (((I.rightIncEdges v).filter fun e =>
              I.proj e (L₁' (I.leftVert e)) = L₂_opt (I.rightVert e)).card : ℝ)) +
            lam * Fintype.card D * ∑ v : V, (I.rightDeg v : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = _ := by rw [hSumSatI, hSumDeg]
  have hFracBound : I'.satFrac L₁' L₂' ≤ I.satFrac L₁' L₂_opt + lam := by
    unfold satFrac
    rw [ite_eq_right Fintype.card_ne_zero, ite_eq_right Fintype.card_ne_zero, div_le_iff₀ hE'pos]
    have hE'real : (Fintype.card (RightSlot I × D) : ℝ) = Fintype.card E * Fintype.card D := by
      exact_mod_cast hE'card
    rw [hE'real]
    have hRHS :
        ((I.satCount L₁' L₂_opt : ℝ) / Fintype.card E + lam) * (Fintype.card E * Fintype.card D) =
          (Fintype.card D : ℝ) * I.satCount L₁' L₂_opt + lam * Fintype.card D * Fintype.card E := by
      field_simp [ne_of_gt hEpos]
    linarith
  linarith [I.satFrac_le_val L₁' L₂_opt]

end ProjectionGame

/-! ### Pairwise-Agreement Codes, Johnson List Bound, and Alphabet Reduction -/

/-- Pairwise relative agreement upper bound `relAgr (encode a) (encode b) ≤ δ` for distinct
messages `a ≠ b` (equivalently, minimum relative distance at least `1 - δ`). -/
def HasPairwiseAgrLe {α K σ : Type*} [Fintype K] [DecidableEq σ]
    (encode : α → K → σ) (δ : ℝ) : Prop :=
  ∀ a b : α, a ≠ b → relAgr (encode a) (encode b) ≤ δ

private theorem nat_le_one_add_choose_two (m : ℕ) :
    (m : ℝ) ≤ 1 + ((m * (m - 1) : ℕ) : ℝ) / 2 := by
  rcases m with _ | _ | n
  · norm_num
  · norm_num
  · have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub]
    push_cast
    nlinarith

/-- **Inclusion-exclusion agreement sum bound**: for any code `encode : α → K → σ` (`[Nonempty K]`)
with pairwise agreement at most `δ`, any received word `w`, and any finite candidate set `T`,
`∑ c ∈ T, relAgr w (encode c) ≤ 1 + (|T| (|T| - 1) / 2) · δ`. -/
theorem sum_relAgr_le_one_add_choose_two {α K σ : Type*} {δ : ℝ}
    [Fintype K] [Nonempty K] [DecidableEq σ]
    (encode : α → K → σ) (hCode : HasPairwiseAgrLe encode δ)
    (w : K → σ) (T : Finset α) :
    (∑ c ∈ T, relAgr w (encode c)) ≤
      1 + ((T.card * (T.card - 1) : ℕ) : ℝ) / 2 * δ := by
  classical
  have hk_ne : Fintype.card K ≠ 0 := Fintype.card_ne_zero
  have hk_pos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  let m : K → ℕ := fun i => (T.filter fun c => w i = encode c i).card
  have hLHS : (Fintype.card K : ℝ) * (∑ c ∈ T, relAgr w (encode c)) = ∑ i : K, (m i : ℝ) := by
    rw [mul_sum]
    have h1 : ∀ c ∈ T, (Fintype.card K : ℝ) * relAgr w (encode c) =
        ((univ.filter fun i : K => w i = encode c i).card : ℝ) := fun c _ => by
      unfold relAgr
      rw [ite_eq_right hk_ne, mul_div_cancel₀ _ (ne_of_gt hk_pos)]
    rw [sum_congr rfl h1]
    have hnat :
        (∑ c ∈ T, (univ.filter fun i : K => w i = encode c i).card) = ∑ i : K, m i := by
      simp_rw [card_eq_sum_ones, m, card_eq_sum_ones, sum_filter]
      exact sum_comm
    exact_mod_cast hnat
  have hOffDiag :
      (∑ i : K, ((m i * (m i - 1) : ℕ) : ℝ)) ≤
        ((T.card * (T.card - 1) : ℕ) : ℝ) * Fintype.card K * δ := by
    have hPairEq : ∀ i : K,
        m i * (m i - 1) =
          (T.offDiag.filter fun p => w i = encode p.1 i ∧ w i = encode p.2 i).card := by
      intro i
      let S_i := T.filter fun c => w i = encode c i
      have hcard_off : S_i.offDiag.card = m i * (m i - 1) := by
        change S_i.offDiag.card = S_i.card * (S_i.card - 1)
        calc
          S_i.offDiag.card = S_i.card * S_i.card - S_i.card * 1 := by
            rw [offDiag_card, Nat.mul_one]
          _ = S_i.card * (S_i.card - 1) := (Nat.mul_sub_left_distrib S_i.card S_i.card 1).symm
      rw [← hcard_off]
      congr 1
      ext ⟨c₁, c₂⟩
      simp only [S_i, mem_offDiag, mem_filter]
      tauto
    have hSubPair : ∀ i : K,
        (T.offDiag.filter fun p => w i = encode p.1 i ∧ w i = encode p.2 i).card ≤
          (T.offDiag.filter fun p => encode p.1 i = encode p.2 i).card := fun i =>
      card_le_card fun p hp => by
        rw [mem_filter] at hp ⊢
        exact ⟨hp.1, hp.2.1.symm.trans hp.2.2⟩
    have hSwap :
        (∑ i : K, ((T.offDiag.filter fun p => encode p.1 i = encode p.2 i).card : ℝ)) =
          ∑ p ∈ T.offDiag, (Fintype.card K : ℝ) * relAgr (encode p.1) (encode p.2) := by
      have hnat :
          (∑ i : K, (T.offDiag.filter fun p => encode p.1 i = encode p.2 i).card) =
            ∑ p ∈ T.offDiag, (univ.filter fun i : K => encode p.1 i = encode p.2 i).card := by
        simp_rw [card_eq_sum_ones, sum_filter]
        exact sum_comm
      have hreal :
          (∑ i : K, ((T.offDiag.filter fun p => encode p.1 i = encode p.2 i).card : ℝ)) =
            ∑ p ∈ T.offDiag, ((univ.filter fun i : K => encode p.1 i = encode p.2 i).card : ℝ) := by
        exact_mod_cast hnat
      rw [hreal]
      refine sum_congr rfl fun p _ => ?_
      unfold relAgr
      rw [ite_eq_right hk_ne, mul_div_cancel₀ _ (ne_of_gt hk_pos)]
    calc
      ∑ i : K, ((m i * (m i - 1) : ℕ) : ℝ)
        ≤ ∑ i : K, ((T.offDiag.filter fun p => encode p.1 i = encode p.2 i).card : ℝ) :=
          sum_le_sum fun i _ => by rw [hPairEq i]; exact_mod_cast hSubPair i
      _ = ∑ p ∈ T.offDiag, (Fintype.card K : ℝ) * relAgr (encode p.1) (encode p.2) := hSwap
      _ ≤ ∑ _p ∈ T.offDiag, (Fintype.card K : ℝ) * δ :=
          sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
            (hCode p.1 p.2 (mem_offDiag.1 hp).2.2) hk_pos.le
      _ = (T.offDiag.card : ℝ) * ((Fintype.card K : ℝ) * δ) := by simp
      _ = ((T.card * (T.card - 1) : ℕ) : ℝ) * Fintype.card K * δ := by
          have hT_off : T.offDiag.card = T.card * (T.card - 1) := by
            calc
              T.offDiag.card = T.card * T.card - T.card * 1 := by rw [offDiag_card, Nat.mul_one]
              _ = T.card * (T.card - 1) := (Nat.mul_sub_left_distrib T.card T.card 1).symm
          rw [hT_off]; ring
  have hMulK :
      (Fintype.card K : ℝ) * (∑ c ∈ T, relAgr w (encode c)) ≤
        (Fintype.card K : ℝ) * (1 + ((T.card * (T.card - 1) : ℕ) : ℝ) / 2 * δ) := by
    rw [hLHS]
    calc
      ∑ i : K, (m i : ℝ)
        ≤ ∑ i : K, (1 + ((m i * (m i - 1) : ℕ) : ℝ) / 2) :=
          sum_le_sum fun i _ => nat_le_one_add_choose_two (m i)
      _ = (Fintype.card K : ℝ) + (∑ i : K, ((m i * (m i - 1) : ℕ) : ℝ)) / 2 := by
          rw [sum_add_distrib, ← sum_div]; simp
      _ ≤ (Fintype.card K : ℝ) + (((T.card * (T.card - 1) : ℕ) : ℝ) * Fintype.card K * δ) / 2 := by
          linarith
      _ = (Fintype.card K : ℝ) * (1 + ((T.card * (T.card - 1) : ℕ) : ℝ) / 2 * δ) := by ring
  nlinarith

/-- **Johnson list-decoding bound**: if `encode` has pairwise agreement at most `δ` (`4 δ < η²`
with `0 < η`), then at most `2 / η` codewords agree with a received word `w` on at least an `η`
fraction of coordinates. -/
theorem card_le_two_div_of_pairwiseAgr_le {α K σ : Type*} {δ η : ℝ}
    [Fintype K] [Nonempty K] [DecidableEq σ]
    (encode : α → K → σ) (hη0 : 0 < η) (hGap : 4 * δ < η ^ 2)
    (hCode : HasPairwiseAgrLe encode δ) (w : K → σ) (T : Finset α)
    (hAgree : ∀ c ∈ T, η ≤ relAgr w (encode c)) :
    (T.card : ℝ) ≤ 2 / η := by
  classical
  by_contra hgt
  push Not at hgt
  have hTpos : 0 < T.card := by
    by_contra h0
    have hcard0 : T.card = 0 := by omega
    rw [hcard0, Nat.cast_zero] at hgt
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) hη0]
  obtain ⟨c₀, hc₀⟩ := card_pos.1 hTpos
  have hη_le_one : η ≤ 1 := (hAgree c₀ hc₀).trans (relAgr_le_one w (encode c₀))
  let l₀ : ℕ := Nat.floor (2 / η) + 1
  have hl₀_le_T : l₀ ≤ T.card := by
    have hfl : Nat.floor (2 / η) < T.card := (Nat.floor_lt (by positivity)).2 hgt
    omega
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := exists_subset_card_eq hl₀_le_T
  have h2_le_div : 2 ≤ 2 / η := (le_div_iff₀ hη0).2 (by linarith)
  have hl₀_ge3 : 3 ≤ l₀ := by
    have hfl_ge2 : 2 ≤ Nat.floor (2 / η) := (Nat.le_floor_iff (by positivity)).2 h2_le_div
    dsimp [l₀]; omega
  have hUpper := sum_relAgr_le_one_add_choose_two encode hCode w T₀
  have hLower : (l₀ : ℝ) * η ≤ ∑ c ∈ T₀, relAgr w (encode c) := by
    calc
      (l₀ : ℝ) * η = ∑ _c ∈ T₀, η := by simp [hT₀_card]
      _ ≤ ∑ c ∈ T₀, relAgr w (encode c) := sum_le_sum fun c hc => hAgree c (hT₀_sub hc)
  rw [hT₀_card] at hUpper
  let x : ℝ := (l₀ : ℝ)
  have hx_gt : 2 / η < x := by
    dsimp [x, l₀]; push_cast; exact Nat.lt_floor_add_one (2 / η)
  have hx_sub_le : x - 1 ≤ 2 / η := by
    dsimp [x, l₀]; push_cast; rw [add_sub_cancel_right]; exact Nat.floor_le (by positivity)
  have hx_mul : ((l₀ * (l₀ - 1) : ℕ) : ℝ) = x * (x - 1) := by
    have h1 : 1 ≤ l₀ := by omega
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
  rw [hx_mul] at hUpper
  have hx_prod_pos : 0 < x * (x - 1) := by
    have hx3 : (3 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hl₀_ge3
    nlinarith
  have hStrictQuad : x * (x - 1) / 2 * δ < x * (x - 1) / 2 * (η ^ 2 / 4) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have hxη_gt2 : 2 < x * η := (div_lt_iff₀ hη0).1 hx_gt
  have hxm1_η_le2 : (x - 1) * η ≤ 2 := (le_div_iff₀ hη0).1 hx_sub_le
  have hContra : 1 < x * η - x * (x - 1) / 2 * (η ^ 2 / 4) := by
    have hid : x * η - x * (x - 1) / 2 * (η ^ 2 / 4) = (x * η / 8) * (8 - (x - 1) * η) := by ring
    rw [hid]
    nlinarith
  linarith

/-- **Hadamard code pairwise agreement and concrete list-decoding bound**:
`Cslib.BitString.hadamardCode` has pairwise relative agreement at most `1 / 2`, so at most `2`
distinct Hadamard codewords agree with any table on at least a `7 / 8` fraction of inputs. -/
theorem hadamardCode_pairwiseAgr_and_list_bound (ι : Type*) [Fintype ι] [DecidableEq ι] :
    HasPairwiseAgrLe (BitString.hadamardCode (ι := ι)) (1 / 2) ∧
      ∀ (w : (ι → Bool) → Bool) (T : Finset (ι → Bool)),
        (∀ u ∈ T, (7 / 8 : ℝ) ≤ relAgr w (BitString.hadamardCode u)) → T.card ≤ 2 := by
  have hPair : HasPairwiseAgrLe (BitString.hadamardCode (ι := ι)) (1 / 2) := by
    intro u v huv
    have hsum := relAgr_add_hammingDist_div (BitString.hadamardCode u) (BitString.hadamardCode v)
    have hdist : 2 * hammingDist (BitString.hadamardCode u) (BitString.hadamardCode v) =
        Fintype.card (ι → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool]
      exact BitString.two_mul_hammingDist_hadamardCode huv
    have hpos : (0 : ℝ) < Fintype.card (ι → Bool) := Nat.cast_pos.mpr Fintype.card_pos
    have hdistR : (hammingDist (BitString.hadamardCode u) (BitString.hadamardCode v) : ℝ) /
        Fintype.card (ι → Bool) = 1 / 2 := by
      rw [div_eq_iff (ne_of_gt hpos)]
      have hR : 2 * (hammingDist (BitString.hadamardCode u) (BitString.hadamardCode v) : ℝ) =
          Fintype.card (ι → Bool) := by exact_mod_cast hdist
      linarith
    linarith
  refine ⟨hPair, fun w T hAgr => ?_⟩
  by_contra hgt
  have h3 : 3 ≤ T.card := by omega
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := exists_subset_card_eq h3
  have hUpper := sum_relAgr_le_one_add_choose_two (BitString.hadamardCode (ι := ι)) hPair w T₀
  have hLower : (3 : ℝ) * (7 / 8 : ℝ) ≤ ∑ u ∈ T₀, relAgr w (BitString.hadamardCode u) := by
    calc
      (3 : ℝ) * (7 / 8 : ℝ) = ∑ _u ∈ T₀, (7 / 8 : ℝ) := by
        rw [sum_const, hT₀_card, nsmul_eq_mul]; norm_num
      _ ≤ ∑ u ∈ T₀, relAgr w (BitString.hadamardCode u) :=
          sum_le_sum fun u hu => hAgr u (hT₀_sub hu)
  rw [hT₀_card] at hUpper
  norm_num at hUpper hLower
  linarith

namespace ProjectionGame

/-- **Alphabet reduction** of a projection game `I` via an encoding `encode : B → K → σ`:
replaces each right vertex `v` by `K` copies `(v, i)` and projects via `encode · i`. -/
def alphabetReduce {E U V A B K σ : Type*}
    (I : ProjectionGame E U V A B) (encode : B → K → σ) :
    ProjectionGame (E × K) U (V × K) A σ where
  leftVert ei := I.leftVert ei.1
  rightVert ei := (I.rightVert ei.1, ei.2)
  proj ei a := encode (I.proj ei.1 a) ei.2

/-- **Alphabet reduction theorem**: for any encoding `encode : B → K → σ` (`[Nonempty K]`) with
pairwise agreement at most `η ^ 3` (`0 < η < 1 / 4`), `I.alphabetReduce encode` multiplies left
degrees by `|K|`, preserves right degrees, preserves completeness `1 → 1`, and has value at most
`I.val + 3 * η`. -/
theorem alphabetReduce_spec {E U V A B K σ : Type*} {η : ℝ}
    [Fintype E] [Nonempty E]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype σ] [Nonempty σ] [DecidableEq σ]
    (I : ProjectionGame E U V A B) (encode : B → K → σ)
    (hη0 : 0 < η) (hηQuarter : η < 1 / 4) (hCode : HasPairwiseAgrLe encode (η ^ 3)) :
    (∀ u : U, (I.alphabetReduce encode).leftDeg u = I.leftDeg u * Fintype.card K) ∧
      (∀ vi : V × K, (I.alphabetReduce encode).rightDeg vi = I.rightDeg vi.1) ∧
      (I.val = 1 → (I.alphabetReduce encode).val = 1) ∧
      (I.alphabetReduce encode).val ≤ I.val + 3 * η := by
  classical
  let I' := I.alphabetReduce encode
  have hLDeg : ∀ u : U, I'.leftDeg u = I.leftDeg u * Fintype.card K := by
    intro u
    unfold leftDeg leftIncEdges I' alphabetReduce
    dsimp only
    have hprod : (univ.filter fun ei : E × K => I.leftVert ei.1 = u) =
        (I.leftIncEdges u) ×ˢ (univ : Finset K) := by
      ext ei; simp [leftIncEdges]
    rw [hprod, card_product, card_univ]
    rfl
  have hRDeg : ∀ vi : V × K, I'.rightDeg vi = I.rightDeg vi.1 := by
    intro vi
    unfold rightDeg rightIncEdges I' alphabetReduce
    dsimp only
    refine card_bij (fun ei _ => ei.1) ?_ ?_ ?_
    · intro ei hei
      exact mem_filter.2 ⟨mem_univ _, congrArg Prod.fst (mem_filter.1 hei).2⟩
    · intro ei₁ h₁ ei₂ h₂ heq
      have hr₁ := congrArg Prod.snd (mem_filter.1 h₁).2
      have hr₂ := congrArg Prod.snd (mem_filter.1 h₂).2
      exact Prod.ext heq (hr₁.trans hr₂.symm)
    · intro e he
      exact ⟨(e, vi.2), mem_filter.2 ⟨mem_univ _, Prod.ext (mem_filter.1 he).2 rfl⟩, rfl⟩
  have hComp : I.val = 1 → I'.val = 1 := by
    rw [I.val_eq_one_iff, I'.val_eq_one_iff]
    rintro ⟨L₁, L₂, hall⟩
    refine ⟨L₁, fun vi => encode (L₂ vi.1) vi.2, fun ei => ?_⟩
    change encode (I.proj ei.1 (L₁ (I.leftVert ei.1))) ei.2 = encode (L₂ (I.rightVert ei.1)) ei.2
    rw [hall ei.1]
  refine ⟨hLDeg, hRDeg, hComp, ?_⟩
  rw [I'.val_le_iff]
  intro π₁ π₂'
  let countV (v : V) (β : B) : ℕ :=
    ((I.rightIncEdges v).filter fun e => I.proj e (π₁ (I.leftVert e)) = β).card
  have hexArgmax : ∀ v : V, ∃ β₀ : B, ∀ β : B, countV v β ≤ countV v β₀ := by
    intro v
    obtain ⟨β₀, _, hβ₀⟩ := exists_mem_eq_sup' univ_nonempty (fun β : B => countV v β)
    exact ⟨β₀, fun β => hβ₀ ▸ le_sup' (fun b : B => countV v b) (mem_univ β)⟩
  let π₂ : V → B := fun v => Classical.choose (hexArgmax v)
  have hCountMax : ∀ (v : V) (β : B), (countV v β : ℝ) ≤ countV v (π₂ v) := fun v β => by
    exact_mod_cast Classical.choose_spec (hexArgmax v) β
  have hSumCountV : ∀ v : V, (∑ β : B, (countV v β : ℝ)) = I.rightDeg v := by
    intro v
    have hnat : (∑ β : B, countV v β) = I.rightDeg v := by
      unfold countV rightDeg
      exact (card_eq_sum_card_fiberwise (f := fun e : E => I.proj e (π₁ (I.leftVert e)))
        (s := I.rightIncEdges v) (t := univ) (fun _ _ => mem_univ _)).symm
    exact_mod_cast hnat
  have hCountLeDeg : ∀ v : V, (countV v (π₂ v) : ℝ) ≤ I.rightDeg v := fun v =>
    (hSumCountV v) ▸ single_le_sum (fun _ _ => Nat.cast_nonneg _) (mem_univ (π₂ v))
  have hk_ne : Fintype.card K ≠ 0 := Fintype.card_ne_zero
  have hk_pos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hSatCountI' :
      (I'.satCount π₁ π₂' : ℝ) =
        (Fintype.card K : ℝ) * ∑ v : V, ∑ β : B,
          (countV v β : ℝ) * relAgr (fun i => π₂' (v, i)) (encode β) := by
    have hnat :
        I'.satCount π₁ π₂' =
          ∑ v : V, ∑ β : B,
            countV v β * (univ.filter fun i : K => π₂' (v, i) = encode β i).card := by
      unfold satCount
      have hByE :
          (univ.filter fun ei : E × K =>
            I'.proj ei (π₁ (I'.leftVert ei)) = π₂' (I'.rightVert ei)).card =
          ∑ e : E, (univ.filter fun i : K =>
            π₂' (I.rightVert e, i) = encode (I.proj e (π₁ (I.leftVert e))) i).card := by
        simp only [card_filter, Fintype.sum_prod_type, I', alphabetReduce, eq_comm]
      rw [hByE, ← sum_fiberwise_of_maps_to (g := I.rightVert) (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun v _ => ?_
      change (∑ e ∈ I.rightIncEdges v, _) = _
      rw [← sum_fiberwise_of_maps_to (g := fun e : E => I.proj e (π₁ (I.leftVert e)))
        (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun β _ => ?_
      have hcongr :
          ∀ e ∈ (I.rightIncEdges v).filter (fun e => I.proj e (π₁ (I.leftVert e)) = β),
            (univ.filter fun i : K =>
              π₂' (I.rightVert e, i) = encode (I.proj e (π₁ (I.leftVert e))) i).card =
            (univ.filter fun i : K => π₂' (v, i) = encode β i).card := by
        intro e he
        rcases mem_filter.1 he with ⟨heV, heB⟩
        rw [(I.mem_rightIncEdges v e).1 heV, heB]
      rw [sum_congr rfl hcongr, sum_const, smul_eq_mul]
    have hreal :
        (I'.satCount π₁ π₂' : ℝ) =
          ∑ v : V, ∑ β : B,
            (countV v β : ℝ) * ((univ.filter fun i : K => π₂' (v, i) = encode β i).card : ℝ) := by
      exact_mod_cast hnat
    rw [hreal, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun β _ => ?_
    unfold relAgr
    rw [ite_eq_right hk_ne]
    field_simp [ne_of_gt hk_pos]
  have hPerV : ∀ v : V,
      (∑ β : B, (countV v β : ℝ) * relAgr (fun i => π₂' (v, i)) (encode β)) ≤
        (countV v (π₂ v) : ℝ) + 3 * η * I.rightDeg v := by
    intro v
    let w_v : K → σ := fun i => π₂' (v, i)
    let listV : Finset B := univ.filter fun β : B => η ≤ relAgr w_v (encode β)
    have hGap : 4 * η ^ 3 < η ^ 2 := by
      have hsq : 0 < η ^ 2 := sq_pos_of_pos hη0
      nlinarith
    have hListBound : (listV.card : ℝ) ≤ 2 / η :=
      card_le_two_div_of_pairwiseAgr_le encode hη0 hGap hCode w_v listV
        fun β hβ => (mem_filter.1 hβ).2
    have hListSumAgr : (∑ β ∈ listV, relAgr w_v (encode β)) ≤ 1 + 2 * η := by
      have hIE := sum_relAgr_le_one_add_choose_two encode hCode w_v listV
      have hChooseBound : ((listV.card * (listV.card - 1) : ℕ) : ℝ) / 2 * η ^ 3 ≤ 2 * η := by
        have hle_sq : ((listV.card * (listV.card - 1) : ℕ) : ℝ) ≤ (listV.card : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos listV.card with h0 | hpos
          · rw [h0]; norm_num
          · rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
            nlinarith
        have hsq_div : (listV.card : ℝ) ^ 2 ≤ (2 / η) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hListBound 2
        calc
          ((listV.card * (listV.card - 1) : ℕ) : ℝ) / 2 * η ^ 3
            ≤ (2 / η) ^ 2 / 2 * η ^ 3 :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (hle_sq.trans hsq_div) (by norm_num)) (by positivity)
          _ = 2 * η := by field_simp [ne_of_gt hη0]
      linarith
    have hSplit :
        (∑ β : B, (countV v β : ℝ) * relAgr w_v (encode β)) =
          (∑ β ∈ listV, (countV v β : ℝ) * relAgr w_v (encode β)) +
          (∑ β ∈ univ \ listV, (countV v β : ℝ) * relAgr w_v (encode β)) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
    have hInList :
        (∑ β ∈ listV, (countV v β : ℝ) * relAgr w_v (encode β)) ≤
          (countV v (π₂ v) : ℝ) * (1 + 2 * η) := by
      calc
        ∑ β ∈ listV, (countV v β : ℝ) * relAgr w_v (encode β)
          ≤ ∑ β ∈ listV, (countV v (π₂ v) : ℝ) * relAgr w_v (encode β) :=
            sum_le_sum fun β _ => mul_le_mul_of_nonneg_right (hCountMax v β) (relAgr_nonneg _ _)
        _ = (countV v (π₂ v) : ℝ) * ∑ β ∈ listV, relAgr w_v (encode β) := (mul_sum _ _ _).symm
        _ ≤ (countV v (π₂ v) : ℝ) * (1 + 2 * η) :=
            mul_le_mul_of_nonneg_left hListSumAgr (Nat.cast_nonneg _)
    have hOutList :
        (∑ β ∈ univ \ listV, (countV v β : ℝ) * relAgr w_v (encode β)) ≤ η * I.rightDeg v := by
      calc
        ∑ β ∈ univ \ listV, (countV v β : ℝ) * relAgr w_v (encode β)
          ≤ ∑ β ∈ univ \ listV, (countV v β : ℝ) * η :=
            sum_le_sum fun β hβ => by
              have hnot : ¬(η ≤ relAgr w_v (encode β)) := by simpa [listV] using (mem_sdiff.1 hβ).2
              exact mul_le_mul_of_nonneg_left (le_of_not_ge hnot) (Nat.cast_nonneg _)
        _ ≤ ∑ β : B, (countV v β : ℝ) * η :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
        _ = (∑ β : B, (countV v β : ℝ)) * η := (sum_mul _ _ _).symm
        _ = η * I.rightDeg v := by rw [hSumCountV v, mul_comm]
    rw [hSplit]
    nlinarith [hCountLeDeg v]
  have hSumOpt : (∑ v : V, (countV v (π₂ v) : ℝ)) = I.satCount π₁ π₂ := by
    have hnat : (∑ v : V, countV v (π₂ v)) = I.satCount π₁ π₂ := by
      unfold countV satCount rightIncEdges
      rw [card_eq_sum_card_fiberwise (f := I.rightVert) (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun v _ => ?_
      congr 1
      ext e
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hrv, hpr⟩ => ⟨by rwa [hrv], hrv⟩, fun ⟨hpr, hrv⟩ => ⟨hrv, by rwa [← hrv]⟩⟩
    exact_mod_cast hnat
  have hSumDeg : (∑ v : V, (I.rightDeg v : ℝ)) = Fintype.card E := by
    exact_mod_cast I.sum_rightDeg
  have hEpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hE'pos : (0 : ℝ) < Fintype.card (E × K) := Nat.cast_pos.mpr Fintype.card_pos
  have hBoundCount :
      (I'.satCount π₁ π₂' : ℝ) ≤
        (Fintype.card K : ℝ) * ((I.satCount π₁ π₂ : ℝ) + 3 * η * Fintype.card E) := by
    rw [hSatCountI']
    refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
    calc
      ∑ v : V, ∑ β : B, (countV v β : ℝ) * relAgr (fun i => π₂' (v, i)) (encode β)
        ≤ ∑ v : V, ((countV v (π₂ v) : ℝ) + 3 * η * I.rightDeg v) :=
          sum_le_sum fun v _ => hPerV v
      _ = (∑ v : V, (countV v (π₂ v) : ℝ)) + 3 * η * ∑ v : V, (I.rightDeg v : ℝ) := by
          rw [sum_add_distrib, ← mul_sum]
      _ = (I.satCount π₁ π₂ : ℝ) + 3 * η * Fintype.card E := by rw [hSumOpt, hSumDeg]
  have hFracBound : I'.satFrac π₁ π₂' ≤ I.satFrac π₁ π₂ + 3 * η := by
    unfold satFrac
    rw [ite_eq_right Fintype.card_ne_zero, ite_eq_right Fintype.card_ne_zero, div_le_iff₀ hE'pos]
    have hE'real : (Fintype.card (E × K) : ℝ) = Fintype.card E * Fintype.card K := by
      rw [Fintype.card_prod, Nat.cast_mul]
    rw [hE'real]
    have hRHS :
        ((I.satCount π₁ π₂ : ℝ) / Fintype.card E + 3 * η) * (Fintype.card E * Fintype.card K) =
          (Fintype.card K : ℝ) * ((I.satCount π₁ π₂ : ℝ) + 3 * η * Fintype.card E) := by
      field_simp [ne_of_gt hEpos]
    linarith
  linarith [I.satFrac_le_val π₁ π₂]

/-- Combined alphabet and degree reduction: applies `alphabetReduce` followed by `degreeReduce`. -/
def reduced {E U V A B K σ D : Type*} [Fintype E] [DecidableEq V] [Fintype K] [DecidableEq K]
    (I : ProjectionGame E U V A B) (encode : B → K → σ)
    (H : ∀ vi : V × K,
      RotationMap { ei : E × K // ei ∈ (I.alphabetReduce encode).rightIncEdges vi } D) :
    ProjectionGame (RightSlot (I.alphabetReduce encode) × D) U
      (RightSlot (I.alphabetReduce encode)) A σ :=
  (I.alphabetReduce encode).degreeReduce H

/-- **Combined alphabet-and-degree reduction**: produces a right-`|D|`-regular projection game over
right alphabet `σ`, preserving completeness `1 → 1`, with value at most `I.val + 3 * η + λ`. -/
theorem reduced_spec {E U V A B K σ D : Type*} {η lam : ℝ}
    [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype σ] [Nonempty σ] [DecidableEq σ]
    [Fintype D] [Nonempty D]
    (I : ProjectionGame E U V A B) (encode : B → K → σ)
    (H : ∀ vi : V × K,
      RotationMap { ei : E × K // ei ∈ (I.alphabetReduce encode).rightIncEdges vi } D)
    (hη0 : 0 < η) (hηQuarter : η < 1 / 4)
    (hCode : HasPairwiseAgrLe encode (η ^ 3))
    (hSpec : ∀ vi : V × K, (H vi).spectralExpansion ≤ lam) :
    (I.reduced encode H).IsRightRegular (Fintype.card D) ∧
      (I.val = 1 → (I.reduced encode H).val = 1) ∧
      (I.reduced encode H).val ≤ I.val + 3 * η + lam := by
  have hAlpha := I.alphabetReduce_spec encode hη0 hηQuarter hCode
  have hDeg := (I.alphabetReduce encode).degreeReduce_spec H hSpec
  refine ⟨hDeg.2.1, fun h1 => hDeg.2.2.1 (hAlpha.2.2.1 h1), ?_⟩
  unfold reduced
  linarith [hAlpha.2.2.2, hDeg.2.2.2]

/-- Certificate that `rInc : V → D → E` bijectively enumerates the incident edges of every right
vertex `v`. -/
def IsValidRightIncidence {E U V A B D : Type*}
    (I : ProjectionGame E U V A B) (rInc : V → D → E) : Prop :=
  (∀ (v : V) (t : D), I.rightVert (rInc v t) = v) ∧
    Function.Bijective (fun vt : V × D => rInc vt.1 vt.2)

/-- Every right-`d`-regular projection game admits a valid right-incidence bijection
`rInc : V → Fin d → E`. -/
theorem exists_validRightIncidence_of_isRightRegular {E U V A B : Type*} {d : ℕ}
    [Fintype E] [DecidableEq V]
    (I : ProjectionGame E U V A B) (hReg : I.IsRightRegular d) :
    ∃ rInc : V → Fin d → E, I.IsValidRightIncidence rInc := by
  have heqv : ∀ v : V, Nonempty (Fin d ≃ { e : E // e ∈ I.rightIncEdges v }) := by
    intro v
    have hc : Fintype.card { e : E // e ∈ I.rightIncEdges v } = Fintype.card (Fin d) := by
      rw [Fintype.card_coe, Fintype.card_fin]; exact hReg v
    exact ⟨(Fintype.equivOfCardEq hc).symm⟩
  let eqv : ∀ v : V, Fin d ≃ { e : E // e ∈ I.rightIncEdges v } :=
    fun v => Classical.choice (heqv v)
  let rInc : V → Fin d → E := fun v t => (eqv v t).1
  refine ⟨rInc, fun v t => (I.mem_rightIncEdges v _).1 (eqv v t).2, ?_, ?_⟩
  · rintro ⟨v₁, t₁⟩ ⟨v₂, t₂⟩ heq
    dsimp only at heq
    have hv₁ : I.rightVert (rInc v₁ t₁) = v₁ := (I.mem_rightIncEdges v₁ _).1 (eqv v₁ t₁).2
    have hv₂ : I.rightVert (rInc v₂ t₂) = v₂ := (I.mem_rightIncEdges v₂ _).1 (eqv v₂ t₂).2
    have hv : v₁ = v₂ := by rw [← hv₁, ← hv₂, heq]
    subst hv
    exact Prod.ext rfl ((eqv v₁).injective (Subtype.ext heq))
  · intro e
    let v := I.rightVert e
    have hm : e ∈ I.rightIncEdges v := (I.mem_rightIncEdges v e).2 rfl
    refine ⟨(v, (eqv v).symm ⟨e, hm⟩), ?_⟩
    change (eqv v ((eqv v).symm ⟨e, hm⟩)).1 = e
    simp

open Classical in
/-- Locally consistent left-label tuples `aVec : D → A` at a right vertex `v` whose projections
along all incident edges agree on a common right symbol `b : B`. -/
noncomputable def consistentLeftTuples {E U V A B D : Type*}
    [Fintype D] [Fintype A] [DecidableEq A]
    (I : ProjectionGame E U V A B) (rInc : V → D → E) (v : V) : Finset (D → A) :=
  univ.filter fun aVec : D → A => ∃ b : B, ∀ t : D, I.proj (rInc v t) (aVec t) = b

/-- Membership in `consistentLeftTuples`. -/
@[simp]
theorem mem_consistentLeftTuples {E U V A B D : Type*}
    [Fintype D] [Fintype A] [DecidableEq A]
    (I : ProjectionGame E U V A B) (rInc : V → D → E) (v : V) (aVec : D → A) :
    aVec ∈ I.consistentLeftTuples rInc v ↔
      ∃ b : B, ∀ t : D, I.proj (rInc v t) (aVec t) = b := by
  classical
  simp [consistentLeftTuples]

/-- Surjective edge projections guarantee nonempty `consistentLeftTuples` at every right vertex. -/
theorem consistentLeftTuples_nonempty_of_surjective {E U V A B D : Type*}
    [Fintype D] [Fintype A] [DecidableEq A] [Nonempty B]
    (I : ProjectionGame E U V A B) (rInc : V → D → E)
    (hSurj : ∀ e : E, Function.Surjective (I.proj e)) (v : V) :
    (I.consistentLeftTuples rInc v).Nonempty := by
  let b₀ : B := Classical.arbitrary B
  refine ⟨fun t => Classical.choose (hSurj (rInc v t) b₀), ?_⟩
  rw [I.mem_consistentLeftTuples]
  exact ⟨b₀, fun t => Classical.choose_spec (hSurj (rInc v t) b₀)⟩

open Classical in
/-- **Side-flip** of a right-regular projection game: swaps `(U, V)` to `(V, U)` with left
alphabet `D → A` (coerced into `consistentLeftTuples`) and right alphabet `A`, turning
right-`|D|`-regularity into left-`|D|`-regularity with zero soundness loss. -/
noncomputable def flipRightRegular {E U V A B D : Type*}
    [Fintype D] [Fintype A] [DecidableEq A]
    (I : ProjectionGame E U V A B) (rInc : V → D → E) :
    ProjectionGame (V × D) V U (D → A) A where
  leftVert := Prod.fst
  rightVert vt := I.leftVert (rInc vt.1 vt.2)
  proj vt aVec :=
    if h : (I.consistentLeftTuples rInc vt.1).Nonempty then
      (if aVec ∈ I.consistentLeftTuples rInc vt.1 then aVec else Classical.choose h) vt.2
    else aVec vt.2

/-- **Side-flip completeness and zero-loss soundness**: produces a left-`|D|`-regular game whose
right degrees match `I`'s left degrees, preserving completeness `1 → 1` with value at most
`I.val`. -/
theorem flipRightRegular_spec {E U V A B D : Type*}
    [Fintype E] [Nonempty E]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype D] [DecidableEq D] [Nonempty D]
    (I : ProjectionGame E U V A B)
    {rInc : V → D → E} (hRInc : I.IsValidRightIncidence rInc)
    (hCons : ∀ v : V, (I.consistentLeftTuples rInc v).Nonempty) :
    (I.flipRightRegular rInc).IsLeftRegular (Fintype.card D) ∧
      (∀ u : U, (I.flipRightRegular rInc).rightDeg u = I.leftDeg u) ∧
      (I.val = 1 → (I.flipRightRegular rInc).val = 1) ∧
      (I.flipRightRegular rInc).val ≤ I.val := by
  classical
  let I_flip := I.flipRightRegular rInc
  let eR : V × D ≃ E := Equiv.ofBijective _ hRInc.2
  have hLReg : I_flip.IsLeftRegular (Fintype.card D) := by
    intro v
    unfold leftDeg leftIncEdges I_flip flipRightRegular
    dsimp only
    have hbij : (univ.filter fun vt : V × D => vt.1 = v) =
        (univ : Finset D).image (fun t => (v, t)) := by
      ext ⟨v', t⟩; simp [eq_comm]
    rw [hbij, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_univ]
  have hRDeg : ∀ u : U, I_flip.rightDeg u = I.leftDeg u := by
    intro u
    unfold rightDeg rightIncEdges leftDeg leftIncEdges I_flip flipRightRegular
    dsimp only
    refine card_bij (fun vt _ => eR vt) ?_ (fun _ _ _ _ h => eR.injective h) ?_
    · intro vt hvt
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hvt).2⟩
    · intro e he
      let vt := eR.symm e
      have hvt_eq : rInc vt.1 vt.2 = e := eR.apply_symm_apply e
      exact ⟨vt, mem_filter.2 ⟨mem_univ _, by rw [hvt_eq]; exact (mem_filter.1 he).2⟩, hvt_eq⟩
  have hComp : I.val = 1 → I_flip.val = 1 := by
    rw [I.val_eq_one_iff, I_flip.val_eq_one_iff]
    rintro ⟨L₁, L₂, hall⟩
    let L₁_flip : V → D → A := fun v t => L₁ (I.leftVert (rInc v t))
    have hMemCons : ∀ v : V, L₁_flip v ∈ I.consistentLeftTuples rInc v := by
      intro v
      rw [I.mem_consistentLeftTuples]
      exact ⟨L₂ v, fun t => by dsimp [L₁_flip]; rw [hall (rInc v t), hRInc.1 v t]⟩
    refine ⟨L₁_flip, L₁, fun vt => ?_⟩
    change (if h : (I.consistentLeftTuples rInc vt.1).Nonempty then
      (if L₁_flip vt.1 ∈ I.consistentLeftTuples rInc vt.1
        then L₁_flip vt.1 else Classical.choose h) vt.2
      else L₁_flip vt.1 vt.2) = L₁ (I.leftVert (rInc vt.1 vt.2))
    rw [dite_eq_left (hCons vt.1), ite_eq_left (hMemCons vt.1)]
  refine ⟨hLReg, hRDeg, hComp, ?_⟩
  rw [I_flip.val_le_iff]
  intro L₁_flip L₂_flip
  let validVec : V → D → A := fun v =>
    if L₁_flip v ∈ I.consistentLeftTuples rInc v then L₁_flip v else Classical.choose (hCons v)
  have hValidMem : ∀ v : V, validVec v ∈ I.consistentLeftTuples rInc v := fun v => by
    dsimp [validVec]
    split_ifs with hm
    · exact hm
    · exact Classical.choose_spec (hCons v)
  have hexB : ∀ v : V, ∃ b : B, ∀ t : D, I.proj (rInc v t) (validVec v t) = b :=
    fun v => (I.mem_consistentLeftTuples rInc v _).1 (hValidMem v)
  let L₂_orig : V → B := fun v => Classical.choose (hexB v)
  have hSatCountLe : I_flip.satCount L₁_flip L₂_flip ≤ I.satCount L₂_flip L₂_orig := by
    unfold satCount
    calc
      (univ.filter fun vt : V × D =>
          I_flip.proj vt (L₁_flip (I_flip.leftVert vt)) = L₂_flip (I_flip.rightVert vt)).card
        = ((univ.filter fun vt : V × D =>
            I_flip.proj vt (L₁_flip (I_flip.leftVert vt)) =
              L₂_flip (I_flip.rightVert vt)).image eR).card :=
          (card_image_of_injective _ eR.injective).symm
      _ ≤ (univ.filter fun e : E =>
            I.proj e (L₂_flip (I.leftVert e)) = L₂_orig (I.rightVert e)).card := by
          refine card_le_card fun e he => ?_
          obtain ⟨vt, hvt, rfl⟩ := mem_image.1 he
          have hs := (mem_filter.1 hvt).2
          unfold I_flip flipRightRegular at hs
          dsimp only at hs
          rw [dite_eq_left (hCons vt.1)] at hs
          have hvEq : validVec vt.1 vt.2 = L₂_flip (I.leftVert (rInc vt.1 vt.2)) := hs
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          change I.proj (rInc vt.1 vt.2) (L₂_flip (I.leftVert (rInc vt.1 vt.2))) =
            L₂_orig (I.rightVert (rInc vt.1 vt.2))
          rw [← hvEq, hRInc.1 vt.1 vt.2]
          exact Classical.choose_spec (hexB vt.1) vt.2
  have hCardEq : Fintype.card (V × D) = Fintype.card E := Fintype.card_congr eR
  have hEpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hFracLe : I_flip.satFrac L₁_flip L₂_flip ≤ I.satFrac L₂_flip L₂_orig := by
    unfold satFrac
    rw [ite_eq_right Fintype.card_ne_zero, ite_eq_right Fintype.card_ne_zero, hCardEq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hSatCountLe) hEpos.le
  exact hFracLe.trans (I.satFrac_le_val L₂_flip L₂_orig)

/-- **Four-step biregularization theorem**: composing
1. expander degree reduction (`+ λ`),
2. side-flip (`+ 0`, left degree `|D|`),
3. expander degree reduction (`+ λ`, left degree `|D|²`, right degree `|D|`), and
4. block-code alphabet reduction (`+ 3 η`, left degree `|D|² |K|`, right degree `|D|`)
produces a `(|D|² |K|, |D|)`-biregular projection game over right alphabet `σ`, preserving
completeness `1 → 1`, with value at most `I.val + 2 * λ + 3 * η`. -/
theorem biregularize_spec {E U V A B D K σ : Type*} {lam η : ℝ}
    [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype U] [DecidableEq U] [Nonempty U]
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype σ] [Nonempty σ] [DecidableEq σ]
    (I : ProjectionGame E U V A B)
    (hSurj : ∀ e : E, Function.Surjective (I.proj e))
    (hη0 : 0 < η) (hηQuarter : η < 1 / 4)
    (H₁ : ∀ v : V, RotationMap { e : E // e ∈ I.rightIncEdges v } D)
    (hSpec₁ : ∀ v : V, (H₁ v).spectralExpansion ≤ lam)
    {rInc₁ : RightSlot I → D → RightSlot I × D}
    (hRInc₁ : (I.degreeReduce H₁).IsValidRightIncidence rInc₁)
    (H₂ : ∀ u : U, RotationMap
      { e₂ : RightSlot I × D // e₂ ∈ ((I.degreeReduce H₁).flipRightRegular rInc₁).rightIncEdges u }
      D)
    (hSpec₂ : ∀ u : U, (H₂ u).spectralExpansion ≤ lam)
    (encode : A → K → σ) (hCode : HasPairwiseAgrLe encode (η ^ 3)) :
    let I₁ := I.degreeReduce H₁
    let I₂ := I₁.flipRightRegular rInc₁
    let I₃ := I₂.degreeReduce H₂
    let I₄ := I₃.alphabetReduce encode
    I₄.IsBiregular (Fintype.card D * Fintype.card D * Fintype.card K) (Fintype.card D) ∧
      (I.val = 1 → I₄.val = 1) ∧
      I₄.val ≤ I.val + 2 * lam + 3 * η := by
  intro I₁ I₂ I₃ I₄
  have hStep1 := I.degreeReduce_spec H₁ hSpec₁
  have hCons₁ : ∀ ve : RightSlot I, (I₁.consistentLeftTuples rInc₁ ve).Nonempty :=
    I₁.consistentLeftTuples_nonempty_of_surjective rInc₁ fun _ => hSurj _
  have hStep2 := I₁.flipRightRegular_spec hRInc₁ hCons₁
  have hStep3 := I₂.degreeReduce_spec H₂ hSpec₂
  have hLeftReg₃ : I₃.IsLeftRegular (Fintype.card D * Fintype.card D) := by
    intro ve
    unfold leftDeg leftIncEdges I₃ degreeReduce
    dsimp only
    have hSumByU :
        (univ.filter fun uk : RightSlot I₂ × D =>
          I₂.leftVert ((H₂ uk.1.1).neighbor uk.1.2 uk.2).1 = ve).card =
        ∑ u : U, (univ.filter fun ik : { e₂ // e₂ ∈ I₂.rightIncEdges u } × D =>
          I₂.leftVert ((H₂ u).neighbor ik.1 ik.2).1 = ve).card := by
      rw [← card_sigma]
      refine card_bij (fun uk _ => ⟨uk.1.1, (uk.1.2, uk.2)⟩) ?_ ?_ ?_
      · intro uk huk
        exact mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_filter.1 huk).2⟩⟩
      · rintro ⟨⟨u₁, i₁⟩, k₁⟩ _ ⟨⟨u₂, i₂⟩, k₂⟩ _ h; cases h; rfl
      · rintro ⟨u, ⟨i, k⟩⟩ hm
        exact ⟨(⟨u, i⟩, k), mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_sigma.1 hm).2).2⟩, rfl⟩
    have hPerU : ∀ u : U,
        (univ.filter fun ik : { e₂ // e₂ ∈ I₂.rightIncEdges u } × D =>
          I₂.leftVert ((H₂ u).neighbor ik.1 ik.2).1 = ve).card =
        ((I₂.rightIncEdges u).filter fun e₂ => I₂.leftVert e₂ = ve).card * Fintype.card D := by
      intro u
      have hRotCard :
          (univ.filter fun ik : { e₂ // e₂ ∈ I₂.rightIncEdges u } × D =>
            I₂.leftVert ((H₂ u).neighbor ik.1 ik.2).1 = ve).card =
          (univ.filter fun jk : { e₂ // e₂ ∈ I₂.rightIncEdges u } × D =>
            I₂.leftVert jk.1.1 = ve).card := by
        refine card_bij (fun ik _ => (H₂ u).rot ik) ?_
          (fun _ _ _ _ h => (H₂ u).rot_involutive.injective h) ?_
        · intro ik hik
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hik).2⟩
        · intro jk hjk
          refine ⟨(H₂ u).rot jk, mem_filter.2 ⟨mem_univ _, ?_⟩, (H₂ u).rot_rot jk⟩
          change I₂.leftVert (((H₂ u).rot ((H₂ u).rot jk)).1.1) = ve
          rw [(H₂ u).rot_rot jk]
          exact (mem_filter.1 hjk).2
      rw [hRotCard]
      have hProd :
          (univ.filter fun jk : { e₂ // e₂ ∈ I₂.rightIncEdges u } × D =>
            I₂.leftVert jk.1.1 = ve) =
          (univ.filter fun j : { e₂ // e₂ ∈ I₂.rightIncEdges u } => I₂.leftVert j.1 = ve) ×ˢ
            (univ : Finset D) := by
        ext jk; simp
      rw [hProd, card_product, card_univ]
      congr 1
      refine card_bij (fun j _ => j.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro j hj
        exact mem_filter.2 ⟨j.2, (mem_filter.1 hj).2⟩
      · intro e₂ he₂
        rcases mem_filter.1 he₂ with ⟨heU, heV⟩
        exact ⟨⟨e₂, heU⟩, mem_filter.2 ⟨mem_univ _, heV⟩, rfl⟩
    rw [hSumByU]
    simp_rw [hPerU, ← sum_mul]
    have hSumE2 :
        (∑ u : U, ((I₂.rightIncEdges u).filter fun e₂ => I₂.leftVert e₂ = ve).card) =
          I₂.leftDeg ve := by
      have hp := card_eq_sum_card_fiberwise (f := I₂.rightVert)
        (s := I₂.leftIncEdges ve) (t := univ) (fun _ _ => mem_univ _)
      rw [leftDeg, hp]
      refine sum_congr rfl fun u _ => ?_
      congr 1
      ext e₂
      simp [leftIncEdges, rightIncEdges, and_comm]
    rw [hSumE2, hStep2.1 ve]
  have hStep4 := I₃.alphabetReduce_spec encode hη0 hηQuarter hCode
  refine ⟨⟨fun ve => ?_, fun vik => ?_⟩, fun h1 => ?_, ?_⟩
  · rw [hStep4.1 ve, hLeftReg₃ ve]
  · rw [hStep4.2.1 vik, hStep3.2.1 vik.1]
  · exact hStep4.2.2.1 (hStep3.2.2.1 (hStep2.2.2.1 (hStep1.2.2.1 h1)))
  · linarith [hStep1.2.2.2, hStep2.2.2.2, hStep3.2.2.2, hStep4.2.2.2]

end ProjectionGame

/-! ## 7. Iterated Low-Error Composition Schedule and Geometric Randomness Bound -/

/-- Cube-root iterated error schedule `ε₀ ^ (3⁻¹ ^ i)` governing multi-round composition
`V_{i+1} = red_{ε_{i+1}}(V_i ⊛ D)`. -/
noncomputable def iterError (ε₀ : ℝ) (i : ℕ) : ℝ :=
  ε₀ ^ ((1 / 3 : ℝ) ^ i)

/-- Base step `iterError ε₀ 0 = ε₀`. -/
@[simp]
theorem iterError_zero (ε₀ : ℝ) : iterError ε₀ 0 = ε₀ := by
  unfold iterError
  rw [pow_zero, Real.rpow_one]

/-- Exact cube recurrence `(iterError ε₀ (i + 1)) ^ 3 = iterError ε₀ i`. -/
theorem iterError_succ_cubed {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (i : ℕ) :
    (iterError ε₀ (i + 1)) ^ 3 = iterError ε₀ i := by
  unfold iterError
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hε₀]
  congr 1
  rw [pow_succ]
  ring

/-- Strict monotonicity `0 < ε_i < ε_{i+1} < 1` along composition rounds for `0 < ε₀ < 1`. -/
theorem iterError_strictMono_step {ε₀ : ℝ} (hpos : 0 < ε₀) (hlt1 : ε₀ < 1) (i : ℕ) :
    0 < iterError ε₀ i ∧
      iterError ε₀ i < iterError ε₀ (i + 1) ∧
      iterError ε₀ (i + 1) < 1 := by
  have hPosAll : ∀ k : ℕ, 0 < iterError ε₀ k := fun k => Real.rpow_pos_of_pos hpos _
  have hLtOneAll : ∀ k : ℕ, iterError ε₀ k < 1 := by
    intro k
    induction k with
    | zero => rw [iterError_zero]; exact hlt1
    | succ k ih =>
      have hcube := iterError_succ_cubed hpos.le k
      have hp := hPosAll (k + 1)
      by_contra hge
      have h1 : 1 ≤ iterError ε₀ (k + 1) := le_of_not_gt hge
      have h2 : 1 ≤ (iterError ε₀ (k + 1)) ^ 2 := by nlinarith
      nlinarith
  have hu_pos : 0 < iterError ε₀ (i + 1) := hPosAll (i + 1)
  have hu_lt1 : iterError ε₀ (i + 1) < 1 := hLtOneAll (i + 1)
  have hcube := iterError_succ_cubed hpos.le i
  refine ⟨hPosAll i, ?_, hu_lt1⟩
  have hu2_lt : (iterError ε₀ (i + 1)) ^ 2 < iterError ε₀ (i + 1) := by nlinarith
  have hu3_lt : (iterError ε₀ (i + 1)) ^ 3 < (iterError ε₀ (i + 1)) ^ 2 := by nlinarith
  linarith

/-- **Iterated soundness-balancing inequality**: when the outer verifier has robust soundness
error `2 ε_i = 2 ε_{i+1}³`, the inner `dPCP` has list size `L ≤ 2 / δ` and robust error `δ`, and
reduction adds `ε_{i+1}`, for `0 < ε_{i+1} ≤ 1 / 16` the interval `[8 ε_{i+1}², ε_{i+1} / 2]` is
nonempty and every `δ` in it satisfies `δ + (2 / δ) · (2 ε_i) + ε_{i+1} ≤ 2 ε_{i+1}`. -/
theorem iterError_delta_balance {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (i : ℕ)
    (hSmall : iterError ε₀ (i + 1) ≤ 1 / 16) (hPos : 0 < iterError ε₀ (i + 1)) :
    let ε_i := iterError ε₀ i
    let ε_next := iterError ε₀ (i + 1)
    8 * ε_next ^ 2 ≤ ε_next / 2 ∧
      ∀ δ : ℝ, 8 * ε_next ^ 2 ≤ δ → δ ≤ ε_next / 2 →
        δ + (2 / δ) * (2 * ε_i) + ε_next ≤ 2 * ε_next := by
  intro ε_i ε_next
  have hCube : ε_next ^ 3 = ε_i := iterError_succ_cubed hε₀ i
  refine ⟨by nlinarith, fun δ hLo hHi => ?_⟩
  have hδ_pos : 0 < δ := by
    have hsq_pos : 0 < ε_next ^ 2 := sq_pos_of_pos hPos
    linarith
  have hListTerm : (2 / δ) * (2 * ε_i) ≤ ε_next / 2 := by
    rw [← hCube]
    have h1 : (2 / δ) * (2 * ε_next ^ 3) = 4 * ε_next ^ 3 / δ := by ring
    rw [h1, div_le_iff₀ hδ_pos]
    nlinarith
  linarith

/-- Exact fixed-point contraction threshold for the composed-plus-reduced query exponent:
`3 (2 + (c₁ + 1) / 8) + 8 < c₁` holds iff `23 < c₁` (satisfied at `c₁ = 24`). -/
theorem queryExponent_contraction_iff (c₁ : ℝ) :
    (3 * (2 + (c₁ + 1) / 8) + 8 < c₁ ↔ (23 : ℝ) < c₁) ∧
      3 * (2 + ((24 : ℝ) + 1) / 8) + 8 < (24 : ℝ) :=
  ⟨⟨fun h => by linarith, fun h => by linarith⟩, by norm_num⟩

/-- **Geometric randomness overhead bound**: summing per-round randomness overhead `(1 / 3)^j · L₀`
across `i + 1` composition rounds equals `(3 / 2)(1 - (1 / 3)^(i + 1)) · L₀ < (3 / 2) L₀`,
showing multi-round `dPCP` composition preserves additive randomness up to a constant factor. -/
theorem geometric_randomness_overhead (i : ℕ) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    (∑ j ∈ range (i + 1), (1 / 3 : ℝ) ^ j * L₀) =
      (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ (i + 1)) * L₀ ∧
      (∑ j ∈ range (i + 1), (1 / 3 : ℝ) ^ j * L₀) < (3 / 2 : ℝ) * L₀ := by
  have hClosed :
      (∑ j ∈ range (i + 1), (1 / 3 : ℝ) ^ j * L₀) =
        (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ (i + 1)) * L₀ := by
    rw [← sum_mul]
    have hGeom : ∀ m : ℕ, (∑ j ∈ range m, (1 / 3 : ℝ) ^ j) =
        (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, ih, pow_succ]
        ring
    rw [hGeom (i + 1)]
  refine ⟨hClosed, ?_⟩
  rw [hClosed]
  have hpow_pos : 0 < (1 / 3 : ℝ) ^ (i + 1) := by positivity
  nlinarith

end Cslib.PCP
