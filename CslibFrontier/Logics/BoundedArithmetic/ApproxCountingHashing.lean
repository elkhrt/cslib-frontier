/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google LLC
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Counting
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.BitString.AffineHash
public import CslibFrontier.Probability.BitString.LinearHash
public import CslibFrontier.Probability.PairwiseIndependentHash
public import CslibFrontier.Probability.PairwiseIndependentHash.Affine
public import CslibFrontier.Probability.PairwiseIndependentHash.Covering
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Probability.PairwiseIndependentHash.Universal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate counting by pairwise-independent hashing in bounded arithmetic

This module formalizes finite-set approximate counting predicates and cardinality comparisons
motivated by bounded arithmetic theories with the dual weak pigeonhole principle (`PV₁ + dWPHP`
and `APC₁`), connecting them to the library's universal and pairwise-independent hash families and
Boolean circuits.

* **Dual weak pigeonhole principle (`dWPHP`) and witness density:**
  `WeakPHPSlack ξ` expresses the `(1 + ξ)`-slack weak pigeonhole principle for partial maps
  `Fin M → Option (Fin N)`, holding for every `ξ ≥ 0` and failing at `ξ = -1 / 2`. For maps
  between `BitString n` and `BitString (2 * n)` (`1 ≤ n`), every retraction pair admits a
  non-retracted witness (`wphpWitness_exists`) with density at least `1 / 2`
  (`wphpWitness_dens_ge_half`), while `n = 0` admits none (`not_wphpWitness_zero`).
* **Multiplicative-copy surjection ordering:**
  `CopySurjLe X Y e` asserts the existence of `v > 0` and a partial surjection
  `Fin v × (Y ⊕ Fin e) → Option (Fin v × α)` covering `Fin v × X`. It is sound under
  `WeakPHPSlack ξ` alone (`copySurjLe_card_le_of_weakPHPSlack`), characterizes `X.card ≤ Y.card + e`
  in the standard model (`copySurjLe_iff_card_le`), and is constructively closed under error
  monotonicity, subset inclusion, `v₁ * v₂`-copy transitivity, disjoint union (with a counterexample
  when disjointness fails), and Cartesian product. On `BitString n`, this induces relative
  approximate cardinality comparisons (`RelApproxCardLe`, `RelApproxSizeEq`) satisfying product,
  interval, linearity, complementation, and binary inclusion–exclusion laws.
* **Pairwise-independent and linear hashing isolation and covering witnesses:**
  For any two-universal hash family `H` under uniform seeds (`Cslib.Probability.IsTwoUniversal`),
  the collision deficit of `isolatedInSet H k S` satisfies the second-moment bound
  `twoUniversal_isolated_deficit_bound`, yielding an isolating seed covering at least half of `S`
  whenever `2 * S.card ≤ |Y|` (`exists_seed_isolated_ge_half`). Together with
  `Cslib.Probability.Covers` (`copySurjLe_of_covers`), pairwise-independent families furnish
  two-sided surjective-hash approximate counting witnesses
  (`pairwiseIndependent_two_sided_witness`), instantiated on `Cslib.BitString.LinearHash.hash`,
  `Cslib.BitString.LinearHash.affineHash`, and `Cslib.Probability.affineHash` over any finite
  field, alongside linear-kernel sharpness theorems showing `isolatedInSet = ∅` on `Finset.univ`
  whenever `m < n`.
* **Bounded-arithmetic counting toolbox and stabilized real estimators:**
  Disjoint sums (`copySurjLe_disjointSum`), fiberwise averaging and contrapositive pigeonhole
  (`copySurjLe_fiberwise_averaging`, `exists_fiberSlice_card_gt`), hybrid discrepancy for
  average-case hard Boolean functions (`nwHybrid_card_diff`, `nwHybrid_copySurjEq`,
  `isAvgCaseHard_imp_not_mem_computableFunctions`), truncated inclusion–exclusion / Bonferroni
  inequalities with a parity-flip sharpness witness, odd-sample medians, and `1`-Lipschitz clamped
  Cauchy stabilization (`cauchyCutSeq`).

## Main definitions

* `Cslib.Logic.BoundedArithmetic.WeakPHPSlack`: `(1 + ξ)`-slack weak pigeonhole principle.
* `Cslib.Logic.BoundedArithmetic.WPHPWitnessInst`, `Cslib.Logic.BoundedArithmetic.IsWPHPWitness`:
  retraction dual weak pigeonhole search instances and witnesses on bit strings.
* `Cslib.Logic.BoundedArithmetic.CopySurjLe`, `Cslib.Logic.BoundedArithmetic.CopySurjEq`:
  multiplicative-copy surjection cardinality comparisons.
* `Cslib.Logic.BoundedArithmetic.RelApproxCardLe`, `Cslib.Logic.BoundedArithmetic.RelApproxSizeEq`:
  relative approximate cardinality comparisons on `BitString n`.
* `Cslib.Logic.BoundedArithmetic.isolatedInSet`: collision-free elements of a finite set under a
  seeded hash function.
* `Cslib.Logic.BoundedArithmetic.IsAvgCaseHard`, `Cslib.Logic.BoundedArithmetic.nwHybridU`,
  `Cslib.Logic.BoundedArithmetic.nwHybridV`: average-case circuit hardness and hybrid sets.
* `Cslib.Logic.BoundedArithmetic.inclExclTrunc`: truncated inclusion–exclusion estimator.
* `Cslib.Logic.BoundedArithmetic.oddSampleMedian`, `Cslib.Logic.BoundedArithmetic.cutOff`,
  `Cslib.Logic.BoundedArithmetic.cauchyCutSeq`: sample median and clamped Cauchy stabilization.

## Main results

* `Cslib.Logic.BoundedArithmetic.weakPHPSlack_of_nonneg`,
  `Cslib.Logic.BoundedArithmetic.wphpWitness_dens_ge_half`: soundness and `1 / 2`-density of
  dual weak pigeonhole witnesses.
* `Cslib.Logic.BoundedArithmetic.copySurjLe_card_le_of_weakPHPSlack`,
  `Cslib.Logic.BoundedArithmetic.copySurjLe_trans`,
  `Cslib.Logic.BoundedArithmetic.copySurjLe_union_of_disjoint`,
  `Cslib.Logic.BoundedArithmetic.copySurjLe_product`: `dWPHP` soundness and constructive
  multi-copy closure laws for approximate cardinality.
* `Cslib.Logic.BoundedArithmetic.twoUniversal_isolated_deficit_bound`,
  `Cslib.Logic.BoundedArithmetic.exists_seed_isolated_ge_half`,
  `Cslib.Logic.BoundedArithmetic.pairwiseIndependent_two_sided_witness`: surjective-hash isolation
  and covering bounds for universal and pairwise-independent families.
* `Cslib.Logic.BoundedArithmetic.bitString_linearHash_exists_isolating_matrix`,
  `Cslib.Logic.BoundedArithmetic.bitString_linearHash_univ_isolated_empty_of_lt`,
  `Cslib.Logic.BoundedArithmetic.affineHash_exists_isolating_seed`,
  `Cslib.Logic.BoundedArithmetic.affineHash_univ_isolated_empty_of_lt`: concrete linear and affine
  hash isolation bounds and linear-kernel sharpness.
* `Cslib.Logic.BoundedArithmetic.card_biUnion_le_inclExclTrunc_of_odd`,
  `Cslib.Logic.BoundedArithmetic.inclExclTrunc_le_card_biUnion_of_even`,
  `Cslib.Logic.BoundedArithmetic.cauchyCutSeq_tail_le`,
  `Cslib.Logic.BoundedArithmetic.cauchyCutSeq_two_scale_consistency`: truncated
  inclusion–exclusion and clamped Cauchy stabilization.
-/

public section

namespace Cslib.Logic.BoundedArithmetic

open Cslib Cslib.Probability
open scoped BigOperators

/-! ## §1. Dual Weak Pigeonhole Principle (`dWPHP`) & Witness Density -/

/-- The `(1 + ξ)`-slack weak pigeonhole principle for partial maps `Fin M → Option (Fin N)`:
whenever `(1 + ξ) * M < N`, some element of `Fin N` has no preimage. At `ξ = 1` this is the
standard `2 * M < N` dual weak pigeonhole principle. -/
@[expose] def WeakPHPSlack (ξ : ℝ) : Prop :=
  ∀ (M N : ℕ), (1 + ξ) * (M : ℝ) < (N : ℝ) →
    ∀ f : Fin M → Option (Fin N), ∃ z : Fin N, ∀ u : Fin M, f u ≠ some z

/-- In the standard model `ℕ`, `WeakPHPSlack ξ` holds for every nonnegative slack `0 ≤ ξ`. -/
theorem weakPHPSlack_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) : WeakPHPSlack ξ := by
  intro M N hlt f
  have hMN_r : (M : ℝ) < (N : ℝ) := by nlinarith
  have hMN : M < N := by exact_mod_cast hMN_r
  let hit : Finset (Fin N) := Finset.univ.biUnion fun u : Fin M =>
    match f u with
    | some z => {z}
    | none => ∅
  have hhit_le : hit.card ≤ M := by
    calc
      hit.card ≤ ∑ u : Fin M,
          (match f u with | some z => ({z} : Finset (Fin N)) | none => ∅).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _u : Fin M, 1 := by
        refine Finset.sum_le_sum fun u _ => ?_
        cases f u <;> simp
      _ = M := by simp
  have hcard_lt : hit.card < (Finset.univ : Finset (Fin N)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using lt_of_le_of_lt hhit_le hMN
  obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨z, fun u hfu => hz_not ?_⟩
  refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩
  rw [hfu]
  exact Finset.mem_singleton_self z

/-- Sharpness of nonnegative slack in `WeakPHPSlack`: at `ξ = -1 / 2`, the identity map
`some : Fin 2 → Option (Fin 2)` refutes `WeakPHPSlack (-1 / 2)`. -/
theorem not_weakPHPSlack_neg_half : ¬ WeakPHPSlack (-(1 : ℝ) / 2) := by
  intro hW
  have hlt : (1 + (-(1 : ℝ) / 2)) * ((2 : ℕ) : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
  obtain ⟨z, hz⟩ := hW 2 2 hlt some
  exact hz z rfl

/-- An instance of the retraction dual weak pigeonhole search problem on `BitString n` and
`BitString (2 * n)`, consisting of an expanding map `expand` and a compressing map `compress`. -/
structure WPHPWitnessInst (n : ℕ) : Type where
  /-- Expanding map from `n`-bit strings to `(2 * n)`-bit strings. -/
  expand : BitString n → BitString (2 * n)
  /-- Compressing map from `(2 * n)`-bit strings to `n`-bit strings. -/
  compress : BitString (2 * n) → BitString n

/-- A string `y : BitString (2 * n)` witnesses failure of retraction for `inst` when
`inst.expand (inst.compress y) ≠ y`. -/
@[expose] def IsWPHPWitness {n : ℕ} (inst : WPHPWitnessInst n) (y : BitString (2 * n)) : Prop :=
  inst.expand (inst.compress y) ≠ y

/-- Decidability of `IsWPHPWitness`. -/
instance instDecidableIsWPHPWitness {n : ℕ} (inst : WPHPWitnessInst n) :
    DecidablePred (IsWPHPWitness inst) :=
  fun y => inferInstanceAs (Decidable (inst.expand (inst.compress y) ≠ y))

/-- Counting abundance of `dWPHP` witnesses: for `1 ≤ n`, at least half of all `(2 * n)`-bit
strings satisfy `inst.expand (inst.compress y) ≠ y`. -/
theorem wphpWitness_card_ge_half {n : ℕ} (hn : 1 ≤ n) (inst : WPHPWitnessInst n) :
    2 ^ (2 * n) ≤ 2 * (Finset.univ.filter (IsWPHPWitness inst)).card := by
  let fixed : Finset (BitString (2 * n)) :=
    Finset.univ.filter fun y => inst.expand (inst.compress y) = y
  have hsub : fixed ⊆ Finset.univ.image inst.expand := by
    intro y hy
    rw [Finset.mem_filter] at hy
    exact Finset.mem_image.mpr ⟨inst.compress y, Finset.mem_univ _, hy.2⟩
  have hfixed_le : fixed.card ≤ 2 ^ n := by
    calc
      fixed.card ≤ (Finset.univ.image inst.expand).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (BitString n)).card := Finset.card_image_le
      _ = 2 ^ n := by simp
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (BitString (2 * n))))
    (p := fun y => inst.expand (inst.compress y) = y)
  have hnot : (Finset.univ.filter fun y : BitString (2 * n) =>
      ¬ inst.expand (inst.compress y) = y) =
      Finset.univ.filter (IsWPHPWitness inst) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsWPHPWitness, ne_eq]
  rw [hnot, Finset.card_univ, BitString.card] at hpart
  have hpow : 2 * 2 ^ n ≤ 2 ^ (2 * n) := by
    have h1 : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ']
    rw [h1]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  change fixed.card + (Finset.univ.filter (IsWPHPWitness inst)).card = 2 ^ (2 * n) at hpart
  omega

/-- Density form of `dWPHP` witness abundance: for `1 ≤ n`, the non-retracted witnesses have
density at least `1 / 2` in `BitString (2 * n)`. -/
theorem wphpWitness_dens_ge_half {n : ℕ} (hn : 1 ≤ n) (inst : WPHPWitnessInst n) :
    (1 / 2 : ℚ≥0) ≤ Finset.dens (Finset.univ.filter (IsWPHPWitness inst)) := by
  rw [Finset.dens_eq_card_div_card, BitString.card]
  have hpos : (0 : ℚ≥0) < (2 ^ (2 * n) : ℕ) := by positivity
  rw [div_le_div_iff₀ (by norm_num) hpos, one_mul]
  exact_mod_cast (wphpWitness_card_ge_half hn inst).trans_eq (Nat.mul_comm _ _)

/-- Totality of the `dWPHP` witness search problem for every `1 ≤ n`. -/
theorem wphpWitness_exists {n : ℕ} (hn : 1 ≤ n) (inst : WPHPWitnessInst n) :
    ∃ y : BitString (2 * n), IsWPHPWitness inst y := by
  have hcard := wphpWitness_card_ge_half hn inst
  have hpos : 0 < (Finset.univ.filter (IsWPHPWitness inst)).card := by
    have h2 : 0 < 2 ^ (2 * n) := by positivity
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact ⟨y, (Finset.mem_filter.mp hy).2⟩

/-- Sharpness at `n = 0`: the identity instance `⟨id, id⟩ : WPHPWitnessInst 0` admits no witness,
so the positivity guard `1 ≤ n` in `wphpWitness_exists` is necessary. -/
theorem not_wphpWitness_zero :
    ¬ ∃ y : BitString (2 * 0), IsWPHPWitness ⟨id, id⟩ y := by
  rintro ⟨y, hy⟩
  exact hy rfl

/-! ## §2. Multiplicative-Copy Surjection Cardinality Ordering (`CopySurjLe`, `CopySurjEq`) -/

/-- Multiplicative-copy surjection comparison `X ≼_e Y`: there exist `v > 0` and a partial map
`G : Fin v × (Y ⊕ Fin e) → Option (Fin v × α)` covering every pair `(i, x) ∈ Fin v × X`.
Returning `Option` models a partial surjection from a subset of `Fin v × (Y ⊕ Fin e)` onto
`Fin v × X` without requiring `α` to be inhabited when `X = ∅`. -/
@[expose] def CopySurjLe {α β : Type*} (X : Finset α) (Y : Finset β) (e : ℕ) : Prop :=
  ∃ (v : ℕ) (G : Fin v × ({y : β // y ∈ Y} ⊕ Fin e) → Option (Fin v × α)),
    0 < v ∧ ∀ (i : Fin v) (x : α), x ∈ X → ∃ q, G q = some (i, x)

/-- Two-sided multiplicative-copy approximate equicardinality `X ≈_e Y`. -/
@[expose] def CopySurjEq {α β : Type*} (X : Finset α) (Y : Finset β) (e : ℕ) : Prop :=
  CopySurjLe X Y e ∧ CopySurjLe Y X e

/-- Exact finite-pigeonhole soundness of `CopySurjLe`: `CopySurjLe X Y e → X.card ≤ Y.card + e`. -/
theorem copySurjLe_card_le {α β : Type*} {X : Finset α} {Y : Finset β} {e : ℕ}
    (h : CopySurjLe X Y e) : X.card ≤ Y.card + e := by
  classical
  rcases h with ⟨v, G, hv, hOnto⟩
  let Dom := Fin v × ({y : β // y ∈ Y} ⊕ Fin e)
  let Cod := Fin v × {x : α // x ∈ X}
  let φ : Cod → Dom := fun p => Classical.choose (hOnto p.1 p.2.1 p.2.2)
  have hφ_spec : ∀ p : Cod, G (φ p) = some (p.1, p.2.1) :=
    fun p => Classical.choose_spec (hOnto p.1 p.2.1 p.2.2)
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ heq
    have hg := (hφ_spec p₁).symm.trans ((congrArg G heq).trans (hφ_spec p₂))
    injection hg with hpair
    rcases p₁ with ⟨i₁, ⟨x₁, hx₁⟩⟩
    rcases p₂ with ⟨i₂, ⟨x₂, hx₂⟩⟩
    injection hpair with hi hx
    subst hi hx
    rfl
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  have hCod : Fintype.card Cod = v * X.card := by simp [Cod]
  have hDom : Fintype.card Dom = v * (Y.card + e) := by simp [Dom]
  rw [hCod, hDom] at hcard
  exact Nat.le_of_mul_le_mul_left hcard hv

/-- Completeness of `CopySurjLe` at `v = 1`: `X.card ≤ Y.card + e → CopySurjLe X Y e`. -/
theorem copySurjLe_of_card_le {α β : Type*} {X : Finset α} {Y : Finset β} {e : ℕ}
    (hle : X.card ≤ Y.card + e) : CopySurjLe X Y e := by
  classical
  let eqX := Fintype.equivFin {x : α // x ∈ X}
  let eqDom := Fintype.equivFin ({y : β // y ∈ Y} ⊕ Fin e)
  have hDomCard : Fintype.card ({y : β // y ∈ Y} ⊕ Fin e) = Y.card + e := by simp
  refine ⟨1, fun q =>
    let idx := (eqDom q.2).val
    if hlt : idx < X.card then
      some (q.1, (eqX.symm ⟨idx, by simpa only [Fintype.card_coe] using hlt⟩).1)
    else
      none, Nat.zero_lt_one, ?_⟩
  intro i x hx
  let k := eqX ⟨x, hx⟩
  have hk_lt : k.val < X.card := by simpa only [Fintype.card_coe] using k.isLt
  have hk_dom : k.val < Fintype.card ({y : β // y ∈ Y} ⊕ Fin e) := by
    rw [hDomCard]
    exact lt_of_lt_of_le hk_lt hle
  let s := eqDom.symm ⟨k.val, hk_dom⟩
  refine ⟨(i, s), ?_⟩
  have hs_val : (eqDom s).val = k.val := by simp [s]
  dsimp only
  simp only [hs_val, hk_lt, ↓reduceDIte]
  have hsymm : eqX.symm ⟨k.val, k.isLt⟩ = ⟨x, hx⟩ := eqX.symm_apply_apply ⟨x, hx⟩
  rw [hsymm]

/-- Exact characterization of `CopySurjLe` in the standard model:
`CopySurjLe X Y e ↔ X.card ≤ Y.card + e`. -/
theorem copySurjLe_iff_card_le {α β : Type*} (X : Finset α) (Y : Finset β) (e : ℕ) :
    CopySurjLe X Y e ↔ X.card ≤ Y.card + e :=
  ⟨copySurjLe_card_le, copySurjLe_of_card_le⟩

/-- Soundness of `CopySurjLe` using `WeakPHPSlack ξ` alone (without invoking exact PHP):
cancelling the copy factor `v > 0` yields `(X.card : ℝ) ≤ (1 + ξ) * (Y.card + e)`. -/
theorem copySurjLe_card_le_of_weakPHPSlack {α β : Type*} {X : Finset α} {Y : Finset β}
    {e : ℕ} {ξ : ℝ} (hWPHP : WeakPHPSlack ξ) (hSurj : CopySurjLe X Y e) :
    (X.card : ℝ) ≤ (1 + ξ) * ((Y.card + e : ℕ) : ℝ) := by
  classical
  rcases hSurj with ⟨v, G, hv, hOnto⟩
  by_contra hgt
  push Not at hgt
  have hv_r : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  let M := v * (Y.card + e)
  let N := v * X.card
  have hMulLt : (1 + ξ) * (M : ℝ) < (N : ℝ) := by
    have hM : (M : ℝ) = (v : ℝ) * ((Y.card + e : ℕ) : ℝ) := Nat.cast_mul v (Y.card + e)
    have hN : (N : ℝ) = (v : ℝ) * (X.card : ℝ) := Nat.cast_mul v X.card
    rw [hM, hN]
    nlinarith
  let eqDom : Fin M ≃ Fin v × ({y : β // y ∈ Y} ⊕ Fin e) :=
    Fintype.equivOfCardEq (by simp [M])
  let eqCod : Fin v × {x : α // x ∈ X} ≃ Fin N :=
    Fintype.equivOfCardEq (by simp [N])
  let f : Fin M → Option (Fin N) := fun u =>
    match G (eqDom u) with
    | some (i, x) => if hx : x ∈ X then some (eqCod (i, ⟨x, hx⟩)) else none
    | none => none
  obtain ⟨z, hz⟩ := hWPHP M N hMulLt f
  let ix := eqCod.symm z
  obtain ⟨q, hGq⟩ := hOnto ix.1 ix.2.1 ix.2.2
  have hfz : f (eqDom.symm q) = some z := by
    simp only [f, eqDom.apply_symm_apply, hGq, ix.2.2, ↓reduceDIte]
    exact congrArg some (eqCod.apply_symm_apply z)
  exact hz (eqDom.symm q) hfz

/-! ### Constructive multi-copy surjection closure laws -/

/-- Error monotonicity of `CopySurjLe`, constructed directly on the same copy count `v`. -/
theorem copySurjLe_mono_err {α β : Type*} {X : Finset α} {Y : Finset β} {e₁ e₂ : ℕ}
    (h : CopySurjLe X Y e₁) (hle : e₁ ≤ e₂) : CopySurjLe X Y e₂ := by
  rcases h with ⟨v, G, hv, hOnto⟩
  refine ⟨v, fun q =>
    match q.2 with
    | Sum.inl y => G (q.1, Sum.inl y)
    | Sum.inr k => if hk : k.val < e₁ then G (q.1, Sum.inr ⟨k.val, hk⟩) else none,
    hv, fun i x hx => ?_⟩
  obtain ⟨⟨j, s⟩, hGs⟩ := hOnto i x hx
  cases s with
  | inl y => exact ⟨(j, Sum.inl y), hGs⟩
  | inr k =>
    refine ⟨(j, Sum.inr ⟨k.val, lt_of_lt_of_le k.isLt hle⟩), ?_⟩
    dsimp only
    rw [dite_eq_left k.isLt]
    exact hGs

/-- Subset inclusion implies `CopySurjLe X Y 0` via the identity map at `v = 1`. -/
theorem copySurjLe_of_subset {α : Type*} {X Y : Finset α} (hsub : X ⊆ Y) :
    CopySurjLe X Y 0 :=
  ⟨1, fun q =>
    match q.2 with
    | Sum.inl y => some (q.1, y.1)
    | Sum.inr k => k.elim0,
    Nat.zero_lt_one, fun i x hx => ⟨(i, Sum.inl ⟨x, hsub hx⟩), rfl⟩⟩

/-- Constructive transitivity of `CopySurjLe` by tensoring `v₁ * v₂` copies:
`CopySurjLe X Y e₁ → CopySurjLe Y Z e₂ → CopySurjLe X Z (e₁ + e₂)`. -/
theorem copySurjLe_trans {α β γ : Type*} {X : Finset α} {Y : Finset β} {Z : Finset γ}
    {e₁ e₂ : ℕ} (h₁ : CopySurjLe X Y e₁) (h₂ : CopySurjLe Y Z e₂) :
    CopySurjLe X Z (e₁ + e₂) := by
  classical
  rcases h₁ with ⟨v₁, G₁, hv₁, hOnto₁⟩
  rcases h₂ with ⟨v₂, G₂, hv₂, hOnto₂⟩
  let eqV := finProdFinEquiv (m := v₁) (n := v₂)
  refine ⟨v₁ * v₂, fun q =>
    let ij := eqV.symm q.1
    match q.2 with
    | Sum.inl z =>
      match G₂ (ij.2, Sum.inl z) with
      | some (b₂, y) =>
        if hy : y ∈ Y then
          (G₁ (ij.1, Sum.inl ⟨y, hy⟩)).map fun p => (eqV (p.1, b₂), p.2)
        else none
      | none => none
    | Sum.inr k =>
      if hk : k.val < e₁ then
        (G₁ (ij.1, Sum.inr ⟨k.val, hk⟩)).map fun p => (eqV (p.1, ij.2), p.2)
      else
        match G₂ (ij.2, Sum.inr ⟨k.val - e₁, by omega⟩) with
        | some (b₂, y) =>
          if hy : y ∈ Y then
            (G₁ (ij.1, Sum.inl ⟨y, hy⟩)).map fun p => (eqV (p.1, b₂), p.2)
          else none
        | none => none,
    Nat.mul_pos hv₁ hv₂, ?_⟩
  intro idx x hx
  let i₁ := (eqV.symm idx).1
  let i₂ := (eqV.symm idx).2
  have hidx : eqV (i₁, i₂) = idx := eqV.apply_symm_apply idx
  obtain ⟨⟨j₁, s₁⟩, hG₁⟩ := hOnto₁ i₁ x hx
  cases s₁ with
  | inl y =>
    obtain ⟨⟨j₂, s₂⟩, hG₂⟩ := hOnto₂ i₂ y.1 y.2
    cases s₂ with
    | inl z =>
      refine ⟨(eqV (j₁, j₂), Sum.inl z), ?_⟩
      dsimp only
      rw [eqV.symm_apply_apply, hG₂]
      dsimp only
      rw [dite_eq_left y.2, hG₁]
      simp [hidx]
    | inr k₂ =>
      refine ⟨(eqV (j₁, j₂), Sum.inr ⟨e₁ + k₂.val, by omega⟩), ?_⟩
      have hnlt : ¬ (e₁ + k₂.val < e₁) := by omega
      have hsub : (⟨e₁ + k₂.val - e₁, by omega⟩ : Fin e₂) = k₂ := by
        ext
        dsimp only
        omega
      dsimp only
      rw [eqV.symm_apply_apply, dite_eq_right hnlt, hsub, hG₂]
      dsimp only
      rw [dite_eq_left y.2, hG₁]
      simp [hidx]
  | inr k₁ =>
    refine ⟨(eqV (j₁, i₂), Sum.inr ⟨k₁.val, by omega⟩), ?_⟩
    dsimp only
    rw [eqV.symm_apply_apply, dite_eq_left k₁.isLt, hG₁]
    simp [hidx]

/-- Constructive disjoint union for `CopySurjLe` over `v₁ * v₂` copies:
`CopySurjLe X X' e₁ → CopySurjLe Y Y' e₂ → Disjoint X' Y' → CopySurjLe (X ∪ Y) (X' ∪ Y') (e₁ + e₂)`.
-/
theorem copySurjLe_union_of_disjoint {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X Y : Finset α} {X' Y' : Finset β} {e₁ e₂ : ℕ}
    (hX : CopySurjLe X X' e₁) (hY : CopySurjLe Y Y' e₂) (hDisj : Disjoint X' Y') :
    CopySurjLe (X ∪ Y) (X' ∪ Y') (e₁ + e₂) := by
  rcases hX with ⟨v₁, G₁, hv₁, hOnto₁⟩
  rcases hY with ⟨v₂, G₂, hv₂, hOnto₂⟩
  let eqV := finProdFinEquiv (m := v₁) (n := v₂)
  refine ⟨v₁ * v₂, fun q =>
    let ij := eqV.symm q.1
    match q.2 with
    | Sum.inl z =>
      if hzX : z.1 ∈ X' then
        (G₁ (ij.1, Sum.inl ⟨z.1, hzX⟩)).map fun p => (eqV (p.1, ij.2), p.2)
      else
        have hzY : z.1 ∈ Y' := by
          rcases Finset.mem_union.mp z.2 with h1 | h2
          · exact False.elim (hzX h1)
          · exact h2
        (G₂ (ij.2, Sum.inl ⟨z.1, hzY⟩)).map fun p => (eqV (ij.1, p.1), p.2)
    | Sum.inr k =>
      if hk : k.val < e₁ then
        (G₁ (ij.1, Sum.inr ⟨k.val, hk⟩)).map fun p => (eqV (p.1, ij.2), p.2)
      else
        (G₂ (ij.2, Sum.inr ⟨k.val - e₁, by omega⟩)).map fun p => (eqV (ij.1, p.1), p.2),
    Nat.mul_pos hv₁ hv₂, ?_⟩
  intro idx w hw
  let i₁ := (eqV.symm idx).1
  let i₂ := (eqV.symm idx).2
  have hidx : eqV (i₁, i₂) = idx := eqV.apply_symm_apply idx
  rcases Finset.mem_union.mp hw with hwX | hwY
  · obtain ⟨⟨j₁, s₁⟩, hG₁⟩ := hOnto₁ i₁ w hwX
    cases s₁ with
    | inl x' =>
      refine ⟨(eqV (j₁, i₂), Sum.inl ⟨x'.1, Finset.mem_union_left Y' x'.2⟩), ?_⟩
      dsimp only
      rw [eqV.symm_apply_apply, dite_eq_left x'.2, hG₁]
      simp [hidx]
    | inr k₁ =>
      refine ⟨(eqV (j₁, i₂), Sum.inr ⟨k₁.val, by omega⟩), ?_⟩
      dsimp only
      rw [eqV.symm_apply_apply, dite_eq_left k₁.isLt, hG₁]
      simp [hidx]
  · obtain ⟨⟨j₂, s₂⟩, hG₂⟩ := hOnto₂ i₂ w hwY
    cases s₂ with
    | inl y' =>
      have hnotX : y'.1 ∉ X' := Finset.disjoint_right.mp hDisj y'.2
      refine ⟨(eqV (i₁, j₂), Sum.inl ⟨y'.1, Finset.mem_union_right X' y'.2⟩), ?_⟩
      dsimp only
      rw [eqV.symm_apply_apply, dite_eq_right hnotX, hG₂]
      simp [hidx]
    | inr k₂ =>
      have hnlt : ¬ (e₁ + k₂.val < e₁) := by omega
      have hsub : (⟨e₁ + k₂.val - e₁, by omega⟩ : Fin e₂) = k₂ := by
        ext
        dsimp only
        omega
      refine ⟨(eqV (i₁, j₂), Sum.inr ⟨e₁ + k₂.val, by omega⟩), ?_⟩
      dsimp only
      rw [eqV.symm_apply_apply, dite_eq_right hnlt, hsub, hG₂]
      simp [hidx]

/-- Sharpness witness for `copySurjLe_union_of_disjoint`: without `Disjoint X' Y'`, both
`{false} ≼_0 {false}` and `{true} ≼_0 {false}` hold, whereas
`{false} ∪ {true} ≼_0 {false} ∪ {false}` fails. -/
theorem copySurjLe_union_fails_without_disjoint :
    CopySurjLe ({false} : Finset Bool) ({false} : Finset Bool) 0 ∧
    CopySurjLe ({true} : Finset Bool) ({false} : Finset Bool) 0 ∧
    ¬ Disjoint ({false} : Finset Bool) ({false} : Finset Bool) ∧
    ¬ CopySurjLe (({false} : Finset Bool) ∪ {true}) (({false} : Finset Bool) ∪ {false}) 0 := by
  refine ⟨copySurjLe_of_card_le (by simp), copySurjLe_of_card_le (by simp), by simp, ?_⟩
  intro hBad
  have hcard := copySurjLe_card_le hBad
  simp at hcard

/-- Constructive Cartesian product for `CopySurjLe` over `v₁ * v₂` copies:
`CopySurjLe X X' e₁ → CopySurjLe W W' e₂ →
 CopySurjLe (X ×ˢ W) (X' ×ˢ W') (e₁ * W'.card + X'.card * e₂ + e₁ * e₂)`. -/
theorem copySurjLe_product {α α' β β' : Type*} {X : Finset α} {X' : Finset α'}
    {W : Finset β} {W' : Finset β'} {e₁ e₂ : ℕ}
    (hX : CopySurjLe X X' e₁) (hW : CopySurjLe W W' e₂) :
    CopySurjLe (X ×ˢ W) (X' ×ˢ W') (e₁ * W'.card + X'.card * e₂ + e₁ * e₂) := by
  classical
  rcases hX with ⟨v₁, G₁, hv₁, hOnto₁⟩
  rcases hW with ⟨v₂, G₂, hv₂, hOnto₂⟩
  let eqV := finProdFinEquiv (m := v₁) (n := v₂)
  let ProdDom := ({x' : α' // x' ∈ X'} ⊕ Fin e₁) × ({w' : β' // w' ∈ W'} ⊕ Fin e₂)
  let TargDom :=
    {p : α' × β' // p ∈ X' ×ˢ W'} ⊕ Fin (e₁ * W'.card + X'.card * e₂ + e₁ * e₂)
  have hCardEq : Fintype.card TargDom = Fintype.card ProdDom := by
    simp only [TargDom, ProdDom, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin, Finset.card_product]
    ring
  let eqDom : TargDom ≃ ProdDom := Fintype.equivOfCardEq hCardEq
  refine ⟨v₁ * v₂, fun q =>
    let ij := eqV.symm q.1
    let st := eqDom q.2
    match G₁ (ij.1, st.1), G₂ (ij.2, st.2) with
    | some (a₁, x), some (a₂, w) => some (eqV (a₁, a₂), (x, w))
    | _, _ => none,
    Nat.mul_pos hv₁ hv₂, ?_⟩
  intro idx p hp
  rcases p with ⟨x, w⟩
  rcases Finset.mem_product.mp hp with ⟨hx, hw⟩
  let i₁ := (eqV.symm idx).1
  let i₂ := (eqV.symm idx).2
  have hidx : eqV (i₁, i₂) = idx := eqV.apply_symm_apply idx
  obtain ⟨⟨j₁, s₁⟩, hG₁⟩ := hOnto₁ i₁ x hx
  obtain ⟨⟨j₂, s₂⟩, hG₂⟩ := hOnto₂ i₂ w hw
  refine ⟨(eqV (j₁, j₂), eqDom.symm (s₁, s₂)), ?_⟩
  dsimp only
  rw [eqV.symm_apply_apply, eqDom.apply_symm_apply, hG₁, hG₂]
  simp [hidx]

/-- Padded retraction/coretraction pair: whenever `V.card ≤ U.card + pad`, there exist an injective
map `h : V → U ⊕ Fin pad` and a partial retraction `g : U ⊕ Fin pad → Option α` satisfying
`g (h v) = some v.1`. -/
theorem exists_padded_retraction_coretraction {α : Type*} {U V : Finset α} {pad : ℕ}
    (hle : V.card ≤ U.card + pad) :
    ∃ (g : {u : α // u ∈ U} ⊕ Fin pad → Option α)
      (h : {v : α // v ∈ V} → {u : α // u ∈ U} ⊕ Fin pad),
      Function.Injective h ∧ ∀ v : {v : α // v ∈ V}, g (h v) = some v.1 := by
  classical
  let eqV := Fintype.equivFin {v : α // v ∈ V}
  let eqDom := Fintype.equivFin ({u : α // u ∈ U} ⊕ Fin pad)
  have hDom : Fintype.card ({u : α // u ∈ U} ⊕ Fin pad) = U.card + pad := by simp
  let h : {v : α // v ∈ V} → {u : α // u ∈ U} ⊕ Fin pad := fun v =>
    eqDom.symm ⟨(eqV v).val, by
      rw [hDom]
      exact lt_of_lt_of_le (by simpa only [Fintype.card_coe] using (eqV v).isLt) hle⟩
  let g : {u : α // u ∈ U} ⊕ Fin pad → Option α := fun s =>
    let idx := (eqDom s).val
    if hlt : idx < V.card then
      some (eqV.symm ⟨idx, by simpa only [Fintype.card_coe] using hlt⟩).1
    else none
  refine ⟨g, h, ?_, ?_⟩
  · intro v₁ v₂ heq
    have hidx : (eqV v₁).val = (eqV v₂).val := by
      have h1 := congrArg (fun s => (eqDom s).val) heq
      simpa [h] using h1
    exact eqV.injective (Fin.ext hidx)
  · intro v
    dsimp only [g, h]
    simp only [Equiv.apply_symm_apply]
    have hvlt : (eqV v).val < V.card := by simpa only [Fintype.card_coe] using (eqV v).isLt
    rw [dite_eq_left hvlt]
    have hsymm : eqV.symm ⟨(eqV v).val, (eqV v).isLt⟩ = v := eqV.symm_apply_apply v
    rw [hsymm]

/-! ## §3. Relative Approximate Cardinality Comparisons on `BitString n` -/

/-- Relative approximate cardinality inequality `X ≼_ε Y` for subsets `X, Y ⊆ BitString n`. -/
@[expose] def RelApproxCardLe {n : ℕ} (X Y : Finset (BitString n)) (ε : ℝ) : Prop :=
  ∃ e : ℕ, (e : ℝ) ≤ ε * (2 ^ n : ℝ) ∧ CopySurjLe X Y e

/-- Relative approximate equicardinality `X ≈_ε Y` on `BitString n`. -/
@[expose] def RelApproxCardEq {n : ℕ} (X Y : Finset (BitString n)) (ε : ℝ) : Prop :=
  RelApproxCardLe X Y ε ∧ RelApproxCardLe Y X ε

/-- Relative approximate upper bound `X ≼_ε s` comparing `X ⊆ BitString n` against `Fin s`. -/
@[expose] def RelApproxSizeLe {n : ℕ} (X : Finset (BitString n)) (s : ℕ) (ε : ℝ) : Prop :=
  ∃ e : ℕ, (e : ℝ) ≤ ε * (2 ^ n : ℝ) ∧ CopySurjLe X (Finset.univ : Finset (Fin s)) e

/-- Relative approximate lower bound `s ≼_ε X` comparing `Fin s` against `X ⊆ BitString n`. -/
@[expose] def RelApproxSizeGe {n : ℕ} (X : Finset (BitString n)) (s : ℕ) (ε : ℝ) : Prop :=
  ∃ e : ℕ, (e : ℝ) ≤ ε * (2 ^ n : ℝ) ∧ CopySurjLe (Finset.univ : Finset (Fin s)) X e

/-- Two-sided relative approximate size `X ≈_ε s` on `BitString n`. -/
@[expose] def RelApproxSizeEq {n : ℕ} (X : Finset (BitString n)) (s : ℕ) (ε : ℝ) : Prop :=
  RelApproxSizeLe X s ε ∧ RelApproxSizeGe X s ε

/-- Product rule for relative approximate cardinality: `X ≼_ε X'` on `BitString n` and
`W ≼_δ W'` on `BitString m` yield a multiplicative-copy surjection on `X ×ˢ W` with additive
error at most `(ε + δ + ε * δ) * 2 ^ (n + m)`. -/
theorem relApproxCardLe_product {n m : ℕ} {X X' : Finset (BitString n)}
    {W W' : Finset (BitString m)} {ε δ : ℝ} (hε : 0 ≤ ε)
    (hX : RelApproxCardLe X X' ε) (hW : RelApproxCardLe W W' δ) :
    ∃ pad : ℕ, (pad : ℝ) ≤ (ε + δ + ε * δ) * (2 ^ (n + m) : ℝ) ∧
      CopySurjLe (X ×ˢ W) (X' ×ˢ W') pad := by
  rcases hX with ⟨e₁, he₁, hSX⟩
  rcases hW with ⟨e₂, he₂, hSW⟩
  refine ⟨e₁ * W'.card + X'.card * e₂ + e₁ * e₂, ?_, copySurjLe_product hSX hSW⟩
  have hX'_le : (X'.card : ℝ) ≤ (2 ^ n : ℝ) := by
    have h1 : X'.card ≤ (Finset.univ : Finset (BitString n)).card := Finset.card_le_univ X'
    simpa only [Finset.card_univ, BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr h1
  have hW'_le : (W'.card : ℝ) ≤ (2 ^ m : ℝ) := by
    have h1 : W'.card ≤ (Finset.univ : Finset (BitString m)).card := Finset.card_le_univ W'
    simpa only [Finset.card_univ, BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr h1
  have hpow : (2 ^ (n + m) : ℝ) = (2 ^ n : ℝ) * (2 ^ m : ℝ) := pow_add 2 n m
  push_cast
  rw [hpow]
  have hterm1 : (e₁ : ℝ) * (W'.card : ℝ) ≤ (ε * (2 ^ n : ℝ)) * (2 ^ m : ℝ) :=
    mul_le_mul he₁ hW'_le (by positivity) (mul_nonneg hε (by positivity))
  have hterm2 : (X'.card : ℝ) * (e₂ : ℝ) ≤ (2 ^ n : ℝ) * (δ * (2 ^ m : ℝ)) :=
    mul_le_mul hX'_le he₂ (by positivity) (by positivity)
  have hterm3 : (e₁ : ℝ) * (e₂ : ℝ) ≤ (ε * (2 ^ n : ℝ)) * (δ * (2 ^ m : ℝ)) :=
    mul_le_mul he₁ he₂ (by positivity) (mul_nonneg hε (by positivity))
  linarith

/-- Every `X ⊆ BitString n` admits an approximate size `s ≤ 2 ^ n` with `RelApproxSizeEq X s ξ`
for any `0 ≤ ξ`. -/
theorem exists_relApproxSizeEq {n : ℕ} (X : Finset (BitString n)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∃ s ≤ 2 ^ n, RelApproxSizeEq X s ξ := by
  have hle : X.card ≤ 2 ^ n := by
    simpa only [Finset.card_univ, BitString.card] using Finset.card_le_univ X
  have h0le : ((0 : ℕ) : ℝ) ≤ ξ * (2 ^ n : ℝ) := by
    rw [Nat.cast_zero]
    exact mul_nonneg hξ (by positivity)
  refine ⟨X.card, hle,
    ⟨0, h0le, copySurjLe_of_card_le (by simp)⟩,
    ⟨0, h0le, copySurjLe_of_card_le (by simp)⟩⟩

/-- Interval soundness: if `RelApproxSizeGe X s ε` and `RelApproxSizeLe X t δ`, then
`(s : ℝ) ≤ t + (ε + δ + ξ) * 2 ^ n` for every `0 ≤ ξ`. -/
theorem relApproxSize_interval_bound {n s t : ℕ} {X : Finset (BitString n)}
    {ε δ ξ : ℝ} (hs : RelApproxSizeGe X s ε) (ht : RelApproxSizeLe X t δ) (hξ : 0 ≤ ξ) :
    (s : ℝ) ≤ (t : ℝ) + (ε + δ + ξ) * (2 ^ n : ℝ) := by
  rcases hs with ⟨e₁, he₁, hS₁⟩
  rcases ht with ⟨e₂, he₂, hS₂⟩
  have hc1 : s ≤ X.card + e₁ := by
    simpa only [Finset.card_univ, Fintype.card_fin] using copySurjLe_card_le hS₁
  have hc2 : X.card ≤ t + e₂ := by
    simpa only [Finset.card_univ, Fintype.card_fin] using copySurjLe_card_le hS₂
  have hnat : (s : ℝ) ≤ (t : ℝ) + (e₁ : ℝ) + (e₂ : ℝ) := by
    have hn : s ≤ t + e₁ + e₂ := by omega
    exact_mod_cast hn
  have hξ_nn : 0 ≤ ξ * (2 ^ n : ℝ) := mul_nonneg hξ (by positivity)
  linarith

/-- Soundness of `RelApproxSizeLe` using `WeakPHPSlack ξ` alone: if `WeakPHPSlack ξ` holds and
`RelApproxSizeLe X t δ`, then `(X.card : ℝ) ≤ (1 + ξ) * (t + δ * 2 ^ n)` whenever `-1 ≤ ξ`. -/
theorem relApproxSizeLe_card_le_of_weakPHPSlack {n t : ℕ} {X : Finset (BitString n)}
    {δ ξ : ℝ} (hWPHP : WeakPHPSlack ξ) (hξ : -1 ≤ ξ) (ht : RelApproxSizeLe X t δ) :
    (X.card : ℝ) ≤ (1 + ξ) * ((t : ℝ) + δ * (2 ^ n : ℝ)) := by
  rcases ht with ⟨e, he, hSurj⟩
  have hcard := copySurjLe_card_le_of_weakPHPSlack hWPHP hSurj
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add] at hcard
  have h1ξ : 0 ≤ 1 + ξ := by linarith
  have hmul : (1 + ξ) * ((t : ℝ) + (e : ℝ)) ≤ (1 + ξ) * ((t : ℝ) + δ * (2 ^ n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) h1ξ
  linarith

/-- Approximate linearity on `BitString n`: for any `0 ≤ ξ`, either `X ≼_ξ Y` or `Y ≼_ξ X`. -/
theorem relApproxCardLe_total {n : ℕ} (X Y : Finset (BitString n)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    RelApproxCardLe X Y ξ ∨ RelApproxCardLe Y X ξ := by
  have h0le : ((0 : ℕ) : ℝ) ≤ ξ * (2 ^ n : ℝ) := by
    rw [Nat.cast_zero]
    exact mul_nonneg hξ (by positivity)
  rcases le_total X.card Y.card with hXY | hYX
  · exact Or.inl ⟨0, h0le, copySurjLe_of_card_le (by omega)⟩
  · exact Or.inr ⟨0, h0le, copySurjLe_of_card_le (by omega)⟩

/-- Approximate complementation on `BitString n`: `X ≼_ε Y` implies
`(Finset.univ \ Y) ≼_{ε + ξ} (Finset.univ \ X)` for any `0 ≤ ξ`. -/
theorem relApproxCardLe_compl {n : ℕ} {X Y : Finset (BitString n)} {ε ξ : ℝ}
    (hXY : RelApproxCardLe X Y ε) (hξ : 0 ≤ ξ) :
    RelApproxCardLe (Finset.univ \ Y) (Finset.univ \ X) (ε + ξ) := by
  rcases hXY with ⟨e, he, hSurj⟩
  have hcXY : X.card ≤ Y.card + e := copySurjLe_card_le hSurj
  have hcardX : (Finset.univ \ X).card + X.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (Finset.subset_univ X), Finset.card_univ, BitString.card]
  have hcardY : (Finset.univ \ Y).card + Y.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (Finset.subset_univ Y), Finset.card_univ, BitString.card]
  have hcCompl : (Finset.univ \ Y).card ≤ (Finset.univ \ X).card + e := by omega
  have hξ_nn : 0 ≤ ξ * (2 ^ n : ℝ) := mul_nonneg hξ (by positivity)
  refine ⟨e, ?_, copySurjLe_of_card_le hcCompl⟩
  linarith

/-- Binary approximate inclusion–exclusion on `BitString n`:
if `X ≈_ε s`, `Y ≈_δ t`, `(X ∩ Y) ≈_η u`, and `u ≤ s + t`, then
`(X ∪ Y) ≈_{ε + δ + η + ξ} (s + t - u)` for any `0 ≤ ξ`. -/
theorem relApproxSizeEq_union {n s t u : ℕ} {X Y : Finset (BitString n)}
    {ε δ η ξ : ℝ} (hX : RelApproxSizeEq X s ε) (hY : RelApproxSizeEq Y t δ)
    (hInt : RelApproxSizeEq (X ∩ Y) u η) (hξ : 0 ≤ ξ) (hu : u ≤ s + t) :
    RelApproxSizeEq (X ∪ Y) (s + t - u) (ε + δ + η + ξ) := by
  rcases hX with ⟨⟨ex1, hex1, hXle⟩, ⟨ex2, hex2, hXge⟩⟩
  rcases hY with ⟨⟨ey1, hey1, hYle⟩, ⟨ey2, hey2, hYge⟩⟩
  rcases hInt with ⟨⟨ei1, hei1, hIle⟩, ⟨ei2, hei2, hIge⟩⟩
  have hcX1 : X.card ≤ s + ex1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using copySurjLe_card_le hXle
  have hcX2 : s ≤ X.card + ex2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using copySurjLe_card_le hXge
  have hcY1 : Y.card ≤ t + ey1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using copySurjLe_card_le hYle
  have hcY2 : t ≤ Y.card + ey2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using copySurjLe_card_le hYge
  have hcI1 : (X ∩ Y).card ≤ u + ei1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using copySurjLe_card_le hIle
  have hcI2 : u ≤ (X ∩ Y).card + ei2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using copySurjLe_card_le hIge
  have hIE := Finset.card_union_add_card_inter X Y
  have hξ_nn : 0 ≤ ξ * (2 ^ n : ℝ) := mul_nonneg hξ (by positivity)
  refine ⟨⟨ex1 + ey1 + ei2, ?_, copySurjLe_of_card_le ?_⟩,
    ⟨ex2 + ey2 + ei1, ?_, copySurjLe_of_card_le ?_⟩⟩
  · push_cast
    linarith
  · simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · push_cast
    linarith
  · simp only [Finset.card_univ, Fintype.card_fin]
    omega

/-! ## §4. Pairwise-Independent & Universal Hashing Isolation and Surjective-Hash Witnesses -/

/-- Elements of `S ⊆ X` that suffer zero collisions inside `S` under the hash function `H k`. -/
@[expose] def isolatedInSet {K X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (H : K → X → Y) (k : K) (S : Finset X) : Finset X :=
  S.filter fun x => ∀ x' ∈ S, x' ≠ x → H k x' ≠ H k x

/-- `H k` is injective on `isolatedInSet H k S`. -/
theorem injOn_isolatedInSet {K X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (H : K → X → Y) (k : K) (S : Finset X) :
    Set.InjOn (H k) (isolatedInSet H k S : Set X) := by
  intro x₁ hx₁ x₂ hx₂ hEq
  have h1 := (Finset.mem_filter.mp hx₁).2
  have h2 := (Finset.mem_filter.mp hx₂).1
  by_contra hne
  exact h1 x₂ h2 (Ne.symm hne) hEq.symm

/-- The number of isolated elements in `S` is at most `(S.image (H k)).card`. -/
theorem card_isolatedInSet_le_image {K X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (H : K → X → Y) (k : K) (S : Finset X) :
    (isolatedInSet H k S).card ≤ (S.image (H k)).card := by
  have hsub : (isolatedInSet H k S).image (H k) ⊆ S.image (H k) :=
    Finset.image_subset_image (Finset.filter_subset _ S)
  rw [← Finset.card_image_of_injOn (injOn_isolatedInSet H k S)]
  exact Finset.card_le_card hsub

/-- Explicit seeded hash preimage map recovering every isolated pair `(k, x)` from `(k, H k x)`. -/
theorem seeded_hash_surj_isolated {K X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (H : K → X → Y) (S : Finset X) :
    ∃ invMap : K × Y → Option (K × X),
      ∀ (k : K) (x : X), x ∈ isolatedInSet H k S → invMap (k, H k x) = some (k, x) := by
  classical
  refine ⟨fun ky =>
    if hex : ∃ x ∈ isolatedInSet H ky.1 S, H ky.1 x = ky.2 then
      some (ky.1, Classical.choose hex)
    else
      none, ?_⟩
  intro k x hx
  have hex : ∃ x' ∈ isolatedInSet H k S, H k x' = H k x := ⟨x, hx, rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = x := injOn_isolatedInSet H k S hspec.1 hx hspec.2
  rw [heq]

/-- Direct constructive `CopySurjLe` upper bound from an isolating hash seed: if `H k` isolates
all but at most `e` elements of `S`, then `CopySurjLe S (Finset.univ : Finset Y) e` holds at
`v = 1` via hash inversion on isolated points and padding on colliding points. -/
theorem copySurjLe_of_isolated_ge {K X Y : Type*} [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (H : K → X → Y) (k : K) (S : Finset X) {e : ℕ}
    (hIso : S.card - (isolatedInSet H k S).card ≤ e) :
    CopySurjLe S (Finset.univ : Finset Y) e := by
  classical
  let Rest := S \ isolatedInSet H k S
  have hSubIso : isolatedInSet H k S ⊆ S := Finset.filter_subset _ S
  have hRestCard : Rest.card ≤ e := by
    dsimp only [Rest]
    rwa [Finset.card_sdiff_of_subset hSubIso]
  let eqRest := Fintype.equivFin {x : X // x ∈ Rest}
  refine ⟨1, fun q =>
    match q.2 with
    | Sum.inl y =>
      if hex : ∃ x ∈ isolatedInSet H k S, H k x = y.1 then
        some (q.1, Classical.choose hex)
      else none
    | Sum.inr idx =>
      if hlt : idx.val < Rest.card then
        some (q.1, (eqRest.symm ⟨idx.val, by simpa only [Fintype.card_coe] using hlt⟩).1)
      else none,
    Nat.zero_lt_one, ?_⟩
  intro i x hx
  by_cases hIsoX : x ∈ isolatedInSet H k S
  · refine ⟨(i, Sum.inl ⟨H k x, Finset.mem_univ _⟩), ?_⟩
    have hex : ∃ x' ∈ isolatedInSet H k S, H k x' = H k x := ⟨x, hIsoX, rfl⟩
    dsimp only
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    rw [injOn_isolatedInSet H k S hspec.1 hIsoX hspec.2]
  · have hxRest : x ∈ Rest := Finset.mem_sdiff.mpr ⟨hx, hIsoX⟩
    let j := eqRest ⟨x, hxRest⟩
    have hj_lt : j.val < Rest.card := by simpa only [Fintype.card_coe] using j.isLt
    refine ⟨(i, Sum.inr ⟨j.val, lt_of_lt_of_le hj_lt hRestCard⟩), ?_⟩
    dsimp only
    rw [dite_eq_left hj_lt]
    have hsymm : eqRest.symm ⟨j.val, j.isLt⟩ = ⟨x, hxRest⟩ := eqRest.symm_apply_apply ⟨x, hxRest⟩
    rw [hsymm]

/-- Factor-two `CopySurjLe` upper bound from half-isolation: if
`S.card ≤ 2 * (isolatedInSet H k S).card`, then `CopySurjLe S (Finset.univ : Finset (Bool × Y)) 0`.
-/
theorem copySurjLe_of_isolated_ge_half {K X Y : Type*} [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (H : K → X → Y) (k : K) (S : Finset X)
    (hHalf : S.card ≤ 2 * (isolatedInSet H k S).card) :
    CopySurjLe S (Finset.univ : Finset (Bool × Y)) 0 := by
  have hIsoLeY : (isolatedInSet H k S).card ≤ Fintype.card Y := by
    calc
      (isolatedInSet H k S).card ≤ (S.image (H k)).card := card_isolatedInSet_le_image H k S
      _ ≤ (Finset.univ : Finset Y).card := Finset.card_le_univ _
      _ = Fintype.card Y := Finset.card_univ
  have hCard : S.card ≤ (Finset.univ : Finset (Bool × Y)).card + 0 := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Nat.add_zero]
    omega
  exact copySurjLe_of_card_le hCard

/-- Constructive `CopySurjLe` lower bound from `Cslib.Probability.Covers`: if `p` hash seeds cover
every element of `Y` from `S`, then `Finset.univ : Finset Y` is covered with zero error by
`Finset.univ ×ˢ S` (`CopySurjLe univ (univ ×ˢ S) 0`, witnessing `|Y| ≤ p * |S|`). -/
theorem copySurjLe_of_covers {K X Y : Type*} [Fintype Y] [DecidableEq Y]
    {H : K → X → Y} {S : Finset X} {p : ℕ} {seeds : Fin p → K}
    (hCov : Covers H S seeds) :
    CopySurjLe (Finset.univ : Finset Y) ((Finset.univ : Finset (Fin p)) ×ˢ S) 0 := by
  refine ⟨1, fun q =>
    match q.2 with
    | Sum.inl ⟨⟨j, x⟩, _⟩ => some (q.1, H (seeds j) x)
    | Sum.inr k => k.elim0,
    Nat.zero_lt_one, ?_⟩
  intro i y _
  obtain ⟨j, hj⟩ := hCov y
  obtain ⟨x, hxS, hEq⟩ := Finset.mem_image.mp hj
  refine ⟨(i, Sum.inl ⟨(j, x), Finset.mem_product.mpr ⟨Finset.mem_univ j, hxS⟩⟩), ?_⟩
  simp only [hEq]

/-- Pairwise collision-deficit bound for any two-universal hash family under uniform seeds
(`Cslib.Probability.IsTwoUniversal (PMF.uniformOfFintype K) H`):
`(∑ k : K, (S.card - (isolatedInSet H k S).card)) * |Y| ≤ |S| * (|S| - 1) * |K|`. -/
theorem twoUniversal_isolated_deficit_bound {K X Y : Type*} [Fintype K] [Nonempty K] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {H : K → X → Y}
    (hUniv : IsTwoUniversal (PMF.uniformOfFintype K) H) (S : Finset X) :
    ((∑ k : K, (S.card - (isolatedInSet H k S).card) : ℕ) : ℝ) * (Fintype.card Y : ℝ) ≤
      (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) * (Fintype.card K : ℝ) := by
  have hEachK : ∀ k : K,
      S.card - (isolatedInSet H k S).card ≤
        ∑ x ∈ S, ∑ x' ∈ S.erase x, if H k x = H k x' then 1 else 0 := by
    intro k
    have hSubIso : isolatedInSet H k S ⊆ S := Finset.filter_subset _ S
    have hsdiff : S.card - (isolatedInSet H k S).card = (S \ isolatedInSet H k S).card :=
      (Finset.card_sdiff_of_subset hSubIso).symm
    rw [hsdiff, Finset.card_eq_sum_ones]
    have hsub : S \ isolatedInSet H k S ⊆ S := Finset.sdiff_subset
    calc
      ∑ _x ∈ S \ isolatedInSet H k S, 1
        ≤ ∑ x ∈ S \ isolatedInSet H k S,
            ∑ x' ∈ S.erase x, (if H k x = H k x' then 1 else 0) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [Finset.mem_sdiff, isolatedInSet, Finset.mem_filter] at hx
          have hnot : ¬ (∀ x' ∈ S, x' ≠ x → H k x' ≠ H k x) := fun hall => hx.2 ⟨hx.1, hall⟩
          push Not at hnot
          rcases hnot with ⟨x', hx'S, hne, hcoll⟩
          have hx'E : x' ∈ S.erase x := Finset.mem_erase.mpr ⟨hne, hx'S⟩
          calc
            1 = (if H k x = H k x' then 1 else 0) := by rw [ite_eq_left hcoll.symm]
            _ ≤ ∑ z ∈ S.erase x, (if H k x = H k z then 1 else 0) :=
              Finset.single_le_sum (f := fun z => if H k x = H k z then 1 else 0)
                (fun _ _ => Nat.zero_le _) hx'E
      _ ≤ ∑ x ∈ S, ∑ x' ∈ S.erase x, (if H k x = H k x' then 1 else 0) :=
        Finset.sum_le_sum_of_subset hsub
  have hSumSwap :
      ∑ k : K, (S.card - (isolatedInSet H k S).card) ≤
        ∑ x ∈ S, ∑ x' ∈ S.erase x, (Finset.univ.filter fun k : K => H k x = H k x').card := by
    calc
      ∑ k : K, (S.card - (isolatedInSet H k S).card)
        ≤ ∑ k : K, ∑ x ∈ S, ∑ x' ∈ S.erase x, (if H k x = H k x' then 1 else 0) :=
          Finset.sum_le_sum fun k _ => hEachK k
      _ = ∑ x ∈ S, ∑ k : K, ∑ x' ∈ S.erase x, (if H k x = H k x' then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ x ∈ S, ∑ x' ∈ S.erase x, ∑ k : K, (if H k x = H k x' then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ S, ∑ x' ∈ S.erase x, (Finset.univ.filter fun k : K => H k x = H k x').card := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.card_filter]
  have hPairBound : ∀ x : X, ∀ x' : X, x ≠ x' →
      ((Finset.univ.filter fun k : K => H k x = H k x').card : ℝ) * (Fintype.card Y : ℝ) ≤
        (Fintype.card K : ℝ) := by
    intro x x' hne
    have hExp := hUniv.expect_boole_le hne
    rw [Fintype.expect_eq_sum_div_card] at hExp
    have hCardSum : (∑ s : K, if H s x = H s x' then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun k : K => H k x = H k x').card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [hCardSum] at hExp
    have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have : Nonempty Y := ⟨H (Classical.arbitrary K) x⟩
    have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_iff₀ hK_pos] at hExp
    have hmul := mul_le_mul_of_nonneg_right hExp (le_of_lt hY_pos)
    have hcancel : (Fintype.card Y : ℝ)⁻¹ * (Fintype.card K : ℝ) * (Fintype.card Y : ℝ) =
        (Fintype.card K : ℝ) := by
      field_simp [ne_of_gt hY_pos]
    linarith
  calc
    ((∑ k : K, (S.card - (isolatedInSet H k S).card) : ℕ) : ℝ) * (Fintype.card Y : ℝ)
      ≤ ((∑ x ∈ S, ∑ x' ∈ S.erase x,
          (Finset.univ.filter fun k : K => H k x = H k x').card : ℕ) : ℝ) *
            (Fintype.card Y : ℝ) := by
        gcongr
    _ = ∑ x ∈ S, ∑ x' ∈ S.erase x,
          ((Finset.univ.filter fun k : K => H k x = H k x').card : ℝ) * (Fintype.card Y : ℝ) := by
        push_cast
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
    _ ≤ ∑ x ∈ S, ∑ _x' ∈ S.erase x, (Fintype.card K : ℝ) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' hx' => ?_
        exact hPairBound x x' (Finset.mem_erase.mp hx').1.symm
    _ = (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) * (Fintype.card K : ℝ) := by
        have herase : ∀ x ∈ S, ((S.erase x).card : ℝ) = ((S.card - 1 : ℕ) : ℝ) := by
          intro x hx
          rw [Finset.card_erase_of_mem hx]
        simp only [Finset.sum_const, nsmul_eq_mul]
        have h1 : (∑ x ∈ S, ((S.erase x).card : ℝ) * (Fintype.card K : ℝ)) =
            ∑ _x ∈ S, (((S.card - 1 : ℕ) : ℝ) * (Fintype.card K : ℝ)) :=
          Finset.sum_congr rfl fun x hx => by rw [herase x hx]
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Existential seed isolation for two-universal hash families: whenever `2 * S.card ≤ |Y|`,
there exists a seed `k : K` isolating at least half of `S` (and hence with
`S.card ≤ 2 * (S.image (H k)).card`). -/
theorem exists_seed_isolated_ge_half {K X Y : Type*} [Fintype K] [Nonempty K] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {H : K → X → Y}
    (hUniv : IsTwoUniversal (PMF.uniformOfFintype K) H)
    (S : Finset X) (hSmall : 2 * S.card ≤ Fintype.card Y) :
    ∃ k : K, S.card ≤ 2 * (isolatedInSet H k S).card ∧
      S.card ≤ 2 * (S.image (H k)).card := by
  by_cases hS0 : S.card = 0
  · obtain ⟨k₀⟩ := ‹Nonempty K›
    exact ⟨k₀, by omega, by omega⟩
  · have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := by
      have : 0 < Fintype.card Y := by omega
      exact_mod_cast this
    have hBound := twoUniversal_isolated_deficit_bound hUniv S
    by_contra hNoSeed
    push Not at hNoSeed
    have hEachDef : ∀ k : K, S.card ≤ 2 * (S.card - (isolatedInSet H k S).card) := by
      intro k
      have hk := hNoSeed k
      by_cases h1 : S.card ≤ 2 * (isolatedInSet H k S).card
      · have h2 : S.card ≤ 2 * (S.image (H k)).card :=
          le_trans h1 (Nat.mul_le_mul_left 2 (card_isolatedInSet_le_image H k S))
        have h3 := hk h1
        omega
      · omega
    have hSumGe : Fintype.card K * S.card ≤
        2 * ∑ k : K, (S.card - (isolatedInSet H k S).card) := by
      rw [Finset.mul_sum]
      calc
        Fintype.card K * S.card = ∑ _k : K, S.card := by simp
        _ ≤ ∑ k : K, 2 * (S.card - (isolatedInSet H k S).card) :=
          Finset.sum_le_sum fun k _ => hEachDef k
    have hSumGe_r : (Fintype.card K : ℝ) * (S.card : ℝ) * (Fintype.card Y : ℝ) ≤
        2 * (((∑ k : K, (S.card - (isolatedInSet H k S).card) : ℕ) : ℝ) *
          (Fintype.card Y : ℝ)) := by
      have hr : (Fintype.card K : ℝ) * (S.card : ℝ) ≤
          2 * ((∑ k : K, (S.card - (isolatedInSet H k S).card) : ℕ) : ℝ) := by
        exact_mod_cast hSumGe
      nlinarith
    have hSmall_r : 2 * ((S.card - 1 : ℕ) : ℝ) < (Fintype.card Y : ℝ) := by
      have hn : 2 * (S.card - 1) < Fintype.card Y := by omega
      exact_mod_cast hn
    have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hS0)
    have hKS_pos : (0 : ℝ) < (Fintype.card K : ℝ) * (S.card : ℝ) := mul_pos hK_pos hS_pos
    nlinarith

/-- Specialization of `exists_seed_isolated_ge_half` to any pairwise-independent hash family
`Cslib.Probability.IsPairwiseIndependentHash H`. -/
theorem exists_seed_isolated_ge_half_of_pairwiseIndependent {K X Y : Type*}
    [Fintype K] [Nonempty K] [Fintype Y] [DecidableEq X] [DecidableEq Y] {H : K → X → Y}
    (hPI : IsPairwiseIndependentHash H) (S : Finset X) (hSmall : 2 * S.card ≤ Fintype.card Y) :
    ∃ k : K, S.card ≤ 2 * (isolatedInSet H k S).card ∧
      S.card ≤ 2 * (S.image (H k)).card :=
  exists_seed_isolated_ge_half hPI.isTwoUniversal S hSmall

/-- Two-sided surjective-hash approximate counting witness for any pairwise-independent hash family
`H : K → X → Y`:
* Upper bound (isolation): if `2 * S.card ≤ |Y|`, some seed `k` isolates at least half of `S` and
  witnesses `CopySurjLe S (Finset.univ : Finset (Bool × Y)) 0`.
* Lower bound (covering): if `q * |Y| ≤ S.card` and `|Y| < q ^ p`, some `p` seeds cover `Y` from
  `S`, witnessing `CopySurjLe (Finset.univ : Finset Y) (Finset.univ ×ˢ S) 0` and `|Y| ≤ p * S.card`.
-/
theorem pairwiseIndependent_two_sided_witness {K X Y : Type*}
    [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    {H : K → X → Y} (hPI : IsPairwiseIndependentHash H) (S : Finset X) :
    (2 * S.card ≤ Fintype.card Y →
      ∃ k : K, S.card ≤ 2 * (isolatedInSet H k S).card ∧
        CopySurjLe S (Finset.univ : Finset (Bool × Y)) 0) ∧
    (∀ {q p : ℕ}, q * Fintype.card Y ≤ S.card → Fintype.card Y < q ^ p →
      ∃ seeds : Fin p → K, Covers H S seeds ∧
        CopySurjLe (Finset.univ : Finset Y) ((Finset.univ : Finset (Fin p)) ×ˢ S) 0 ∧
        Fintype.card Y ≤ p * S.card) := by
  refine ⟨?_, ?_⟩
  · intro hSmall
    obtain ⟨k, hIso, _⟩ := exists_seed_isolated_ge_half_of_pairwiseIndependent hPI S hSmall
    exact ⟨k, hIso, copySurjLe_of_isolated_ge_half H k S hIso⟩
  · intro q p hLarge hp
    obtain ⟨seeds, hCov⟩ := hPI.exists_covers_of_card hLarge hp
    exact ⟨seeds, hCov, copySurjLe_of_covers hCov, hCov.card_le_mul⟩

/-! ### Concrete linear and affine hash instantiations & linear-kernel sharpness -/

/-- Boolean linear hash isolation (`Cslib.BitString.LinearHash.hash`): whenever
`2 * S.card ≤ 2 ^ m`, some Boolean matrix `rows : Fin m → BitString n` isolates at least half of
`S` and witnesses `CopySurjLe S (Finset.univ : Finset (Bool × BitString m)) 0`. -/
theorem bitString_linearHash_exists_isolating_matrix {m n : ℕ} (S : Finset (BitString n))
    (hSmall : 2 * S.card ≤ 2 ^ m) :
    ∃ rows : Fin m → BitString n,
      S.card ≤ 2 * (isolatedInSet BitString.LinearHash.hash rows S).card ∧
      CopySurjLe S (Finset.univ : Finset (Bool × BitString m)) 0 := by
  have hY : Fintype.card (BitString m) = 2 ^ m := BitString.card
  obtain ⟨rows, hIso, _⟩ :=
    exists_seed_isolated_ge_half (BitString.LinearHash.isTwoUniversal n m) S (by rwa [hY])
  exact ⟨rows, hIso, copySurjLe_of_isolated_ge_half BitString.LinearHash.hash rows S hIso⟩

/-- Boolean affine hash isolation (`Cslib.BitString.LinearHash.affineHash`): whenever
`2 * S.card ≤ 2 ^ m`, some `(rows, b)` isolates at least half of `S`. -/
theorem bitString_affineHash_exists_isolating_seed {m n : ℕ} (S : Finset (BitString n))
    (hSmall : 2 * S.card ≤ 2 ^ m) :
    ∃ seed : (Fin m → BitString n) × BitString m,
      S.card ≤ 2 * (isolatedInSet BitString.LinearHash.affineHash seed S).card := by
  have hY : Fintype.card (BitString m) = 2 ^ m := BitString.card
  obtain ⟨seed, hIso, _⟩ := exists_seed_isolated_ge_half_of_pairwiseIndependent
    (BitString.LinearHash.isPairwiseIndependentHash_affineHash m n) S (by rwa [hY])
  exact ⟨seed, hIso⟩

/-- Finite-field affine hash isolation (`Cslib.Probability.affineHash`): over any finite field `F`,
whenever `2 * S.card ≤ Fintype.card F ^ m`, some `(A, b)` isolates at least half of `S`. -/
theorem affineHash_exists_isolating_seed {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (S : Finset (Fin n → F)) (hSmall : 2 * S.card ≤ Fintype.card F ^ m) :
    ∃ seed : Matrix (Fin m) (Fin n) F × (Fin m → F),
      S.card ≤ 2 * (isolatedInSet (affineHash (m := Fin m) (n := Fin n) (F := F)) seed S).card := by
  have hY : Fintype.card (Fin m → F) = Fintype.card F ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin]
  obtain ⟨seed, hIso, _⟩ := exists_seed_isolated_ge_half_of_pairwiseIndependent
    (isPairwiseIndependentHash_affineHash (F := F) (m := Fin m) (n := Fin n)) S (by rwa [hY])
  exact ⟨seed, hIso⟩

/-- Linear-kernel sharpness for Boolean linear hashing: whenever `m < n`, every Boolean matrix
`rows : Fin m → BitString n` has a nonzero kernel vector `δ`, so every `x : BitString n` collides
with `x + δ ≠ x`, forcing `isolatedInSet BitString.LinearHash.hash rows Finset.univ = ∅`. -/
theorem bitString_linearHash_univ_isolated_empty_of_lt {m n : ℕ} (hmn : m < n)
    (rows : Fin m → BitString n) :
    isolatedInSet BitString.LinearHash.hash rows Finset.univ = ∅ := by
  have hcard_lt : Fintype.card (BitString m) < Fintype.card (BitString n) := by
    rw [BitString.card, BitString.card]
    exact Nat.pow_lt_pow_right (by omega) hmn
  have hNotInj : ¬ Function.Injective (BitString.LinearHash.hash rows) := fun hinj =>
    not_lt_of_ge (Fintype.card_le_of_injective _ hinj) hcard_lt
  unfold Function.Injective at hNotInj
  push Not at hNotInj
  rcases hNotInj with ⟨u₁, u₂, hEq, hne⟩
  let δ : BitString n := u₁ - u₂
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hne
  ext x
  simp only [isolatedInSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  push Not
  refine ⟨x + δ, trivial, ?_, ?_⟩
  · intro hx_eq
    have h0 : δ = 0 := by
      have h1 := congrArg (fun v => v - x) hx_eq
      simpa only [add_sub_cancel_left, sub_self] using h1
    exact hδ_ne h0
  · funext i
    have hi : rows i ⬝ᵥ u₁ = rows i ⬝ᵥ u₂ := congrFun hEq i
    change rows i ⬝ᵥ (x + (u₁ - u₂)) = rows i ⬝ᵥ x
    rw [dotProduct_add, dotProduct_sub, hi, sub_self, add_zero]

/-- Linear-kernel sharpness for finite-field affine hashing: over any finite field `F` and `m < n`,
every affine map `x ↦ A *ᵥ x + b` has a nonzero kernel shift `δ`, forcing
`isolatedInSet affineHash seed Finset.univ = ∅`. -/
theorem affineHash_univ_isolated_empty_of_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (hmn : m < n) (seed : Matrix (Fin m) (Fin n) F × (Fin m → F)) :
    isolatedInSet (affineHash (m := Fin m) (n := Fin n) (F := F)) seed Finset.univ = ∅ := by
  have hF_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hcard_lt : Fintype.card (Fin m → F) < Fintype.card (Fin n → F) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_lt_pow_right hF_gt hmn
  have hNotInj : ¬ Function.Injective (affineHash seed) := fun hinj =>
    not_lt_of_ge (Fintype.card_le_of_injective _ hinj) hcard_lt
  unfold Function.Injective at hNotInj
  push Not at hNotInj
  rcases hNotInj with ⟨u₁, u₂, hEq, hne⟩
  let δ : Fin n → F := u₁ - u₂
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hne
  have hAδ : seed.1.mulVec δ = 0 := by
    have hlin : seed.1.mulVec u₁ = seed.1.mulVec u₂ := add_right_cancel hEq
    rw [show δ = u₁ - u₂ from rfl, Matrix.mulVec_sub, hlin, sub_self]
  ext x
  simp only [isolatedInSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  push Not
  refine ⟨x + δ, trivial, ?_, ?_⟩
  · intro hx_eq
    have h0 : δ = 0 := by
      have h1 := congrArg (fun v => v - x) hx_eq
      simpa only [add_sub_cancel_left, sub_self] using h1
    exact hδ_ne h0
  · simp only [affineHash, Matrix.mulVec_add, hAδ, add_zero]

/-! ## §5. Bounded-Arithmetic Counting Toolbox: Disjoint Sums, Fiberwise Averaging,
Hybrid Discrepancy & Truncated Inclusion–Exclusion -/

/-- Tagged disjoint union `{(i, x) | x ∈ X i}` of a finite family of finsets `X : Fin m → Finset α`.
-/
@[expose] def disjointSumFinset {m : ℕ} {α : Type*} [DecidableEq α] (X : Fin m → Finset α) :
    Finset (Fin m × α) :=
  Finset.univ.biUnion fun i => (X i).map ⟨fun x => (i, x), fun _ _ h => (Prod.mk.inj h).2⟩

/-- Exact cardinality of `disjointSumFinset X`. -/
theorem card_disjointSumFinset {m : ℕ} {α : Type*} [DecidableEq α] (X : Fin m → Finset α) :
    (disjointSumFinset X).card = ∑ i : Fin m, (X i).card := by
  unfold disjointSumFinset
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ => Finset.card_map _
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq⟩
    exact hij (Prod.mk.inj heq).1.symm

/-- Disjoint sum comparison for `CopySurjLe`: if each `X i` satisfies
`CopySurjLe (X i) (Fin (s i)) e`, then `disjointSumFinset X` satisfies
`CopySurjLe ... (Fin (∑ i, s i)) (m * e)`. -/
theorem copySurjLe_disjointSum {m : ℕ} {α : Type*} [DecidableEq α]
    (X : Fin m → Finset α) (s : Fin m → ℕ) (e : ℕ)
    (hEach : ∀ i : Fin m, CopySurjLe (X i) (Finset.univ : Finset (Fin (s i))) e) :
    CopySurjLe (disjointSumFinset X) (Finset.univ : Finset (Fin (∑ i : Fin m, s i))) (m * e) := by
  apply copySurjLe_of_card_le
  rw [card_disjointSumFinset, Finset.card_univ, Fintype.card_fin]
  calc
    ∑ i : Fin m, (X i).card ≤ ∑ i : Fin m, (s i + e) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [Finset.card_univ, Fintype.card_fin] using copySurjLe_card_le (hEach i)
    _ = (∑ i : Fin m, s i) + m * e := by
      rw [Finset.sum_add_distrib]
      simp

/-- Fiber slice `{x | (x, y) ∈ X}` of a finite relation `X ⊆ α × β` above `y : β`. -/
@[expose] def fiberSlice {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset (α × β)) (y : β) : Finset α :=
  (X.filter fun p => p.2 = y).image Prod.fst

private theorem card_filter_snd_mem_le_sum_fiberSlice {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset (α × β)) (Y : Finset β) :
    (X.filter fun p => p.2 ∈ Y).card ≤ ∑ y ∈ Y, (fiberSlice X y).card := by
  have hSubProd :
      X.filter (fun p => p.2 ∈ Y) ⊆ Y.biUnion (fun y => (fiberSlice X y) ×ˢ {y}) := by
    intro ⟨x, y⟩ hp
    have hxX : (x, y) ∈ X := (Finset.mem_filter.mp hp).1
    have hyY : y ∈ Y := (Finset.mem_filter.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨y, hyY, Finset.mem_product.mpr ⟨?_, Finset.mem_singleton_self y⟩⟩
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hxX, rfl⟩, rfl⟩
  calc
    (X.filter fun p => p.2 ∈ Y).card
      ≤ (Y.biUnion fun y => (fiberSlice X y) ×ˢ {y}).card := Finset.card_le_card hSubProd
    _ ≤ ∑ y ∈ Y, ((fiberSlice X y) ×ˢ ({y} : Finset β)).card := Finset.card_biUnion_le
    _ = ∑ y ∈ Y, (fiberSlice X y).card := by simp

/-- Uniform fiberwise averaging for `CopySurjLe`: if `Y ≼_{eY} t` and every fiber `y ∈ Y` satisfies
`fiberSlice X y ≼_{eX} s`, then `{(x, y) ∈ X | y ∈ Y} ≼_{eX * t + s * eY + eX * eY} s * t`. -/
theorem copySurjLe_fiberwise_averaging {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset (α × β)) (Y : Finset β) {s t eX eY : ℕ}
    (hY : CopySurjLe Y (Finset.univ : Finset (Fin t)) eY)
    (hFib : ∀ y ∈ Y, CopySurjLe (fiberSlice X y) (Finset.univ : Finset (Fin s)) eX) :
    CopySurjLe (X.filter fun p => p.2 ∈ Y)
      (Finset.univ : Finset (Fin (s * t))) (eX * t + s * eY + eX * eY) := by
  apply copySurjLe_of_card_le
  rw [Finset.card_univ, Fintype.card_fin]
  have hcY : Y.card ≤ t + eY := by
    simpa only [Finset.card_univ, Fintype.card_fin] using copySurjLe_card_le hY
  calc
    (X.filter fun p => p.2 ∈ Y).card
      ≤ ∑ y ∈ Y, (fiberSlice X y).card := card_filter_snd_mem_le_sum_fiberSlice X Y
    _ ≤ ∑ _y ∈ Y, (s + eX) := Finset.sum_le_sum fun y hy => by
        simpa only [Finset.card_univ, Fintype.card_fin] using copySurjLe_card_le (hFib y hy)
    _ = Y.card * (s + eX) := by simp
    _ ≤ (t + eY) * (s + eX) := Nat.mul_le_mul_right _ hcY
    _ = s * t + (eX * t + s * eY + eX * eY) := by ring

/-- Contrapositive fiberwise pigeonhole principle: if `Y.card ≤ t` and
`s * t < (X.filter fun p => p.2 ∈ Y).card`, then some fiber `y ∈ Y` satisfies
`s < (fiberSlice X y).card`. -/
theorem exists_fiberSlice_card_gt {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset (α × β)) (Y : Finset β) {s t : ℕ}
    (hYt : Y.card ≤ t) (hGt : s * t < (X.filter fun p => p.2 ∈ Y).card) :
    ∃ y ∈ Y, s < (fiberSlice X y).card := by
  by_contra hAllLe
  push Not at hAllLe
  have hBound : (X.filter fun p => p.2 ∈ Y).card ≤ s * t := by
    calc
      (X.filter fun p => p.2 ∈ Y).card
        ≤ ∑ y ∈ Y, (fiberSlice X y).card := card_filter_snd_mem_le_sum_fiberSlice X Y
      _ ≤ ∑ _y ∈ Y, s := Finset.sum_le_sum fun y hy => hAllLe y hy
      _ = Y.card * s := by simp
      _ ≤ t * s := Nat.mul_le_mul_right s hYt
      _ = s * t := Nat.mul_comm t s
  omega

/-! ### Average-case Boolean circuit hardness and hybrid discrepancy -/

/-- Average-case hardness against De Morgan Boolean circuits of size at most `s`: no single-output
circuit `c` of size `≤ s` agrees with `f : BooleanFunction k` on a number of inputs deviating from
`2 ^ k / 2` by more than `adv * 2 ^ k`. -/
@[expose] def IsAvgCaseHard {k : ℕ} (f : BooleanFunction k) (s : ℕ) (adv : ℝ) : Prop :=
  ∀ c : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature k 1, c.size ≤ s →
    |(((Finset.univ.filter fun u : BitString k =>
        c.eval Cslib.Circuits.Boolean.interpretation u 0 = f u).card : ℝ) -
      (2 ^ k : ℝ) / 2)| ≤ adv * (2 ^ k : ℝ)

/-- Average-case hardness with advantage `adv < 1 / 2` implies worst-case hardness against
`Cslib.Circuits.Boolean.computableFunctions k s`. -/
theorem isAvgCaseHard_imp_not_mem_computableFunctions {k s : ℕ} {f : BooleanFunction k} {adv : ℝ}
    (hadv : adv < (1 : ℝ) / 2) (hAvg : IsAvgCaseHard f s adv) :
    f ∉ Cslib.Circuits.Boolean.computableFunctions k s := by
  intro hmem
  rw [Cslib.Circuits.Boolean.mem_computableFunctions] at hmem
  rcases hmem with ⟨c, hcComp, hcSize⟩
  have h := hAvg c hcSize
  have hAll : ∀ u : BitString k, c.eval Cslib.Circuits.Boolean.interpretation u 0 = f u := by
    intro u
    exact congrFun (hcComp u) 0
  have hcard : (Finset.univ.filter fun u : BitString k =>
      c.eval Cslib.Circuits.Boolean.interpretation u 0 = f u).card = 2 ^ k := by
    simp only [hAll, Finset.filter_true, Finset.card_univ, BitString.card]
  rw [hcard] at h
  push_cast at h
  have hpos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have h1 : (2 ^ k : ℝ) - (2 ^ k : ℝ) / 2 = (1 / 2 : ℝ) * (2 ^ k : ℝ) := by ring
  rw [h1, abs_of_pos (by positivity)] at h
  nlinarith

/-- Pre-step hybrid set `{(r, u) ∈ Bool × BitString ℓ | A_r(u) = true}` used in hardness-based
approximate counting. -/
@[expose] def nwHybridU {ℓ : ℕ} (A₀ A₁ : BooleanFunction ℓ) : Finset (Bool × BitString ℓ) :=
  Finset.univ.filter fun p => (if p.1 then A₁ p.2 else A₀ p.2) = true

/-- Post-step hybrid set `{(r, u) ∈ Bool × BitString ℓ | A_{f(u)}(u) = true}`. -/
@[expose] def nwHybridV {ℓ : ℕ} (f A₀ A₁ : BooleanFunction ℓ) : Finset (Bool × BitString ℓ) :=
  Finset.univ.filter fun p => (if f p.2 then A₁ p.2 else A₀ p.2) = true

/-- Exact integer hybrid discrepancy identity:
`|(nwHybridV f A₀ A₁)| - |(nwHybridU A₀ A₁)| = #{u | f u = A₁ u} - #{u | f u = A₀ u}`. -/
theorem nwHybrid_card_diff {ℓ : ℕ} (f A₀ A₁ : BooleanFunction ℓ) :
    ((nwHybridV f A₀ A₁).card : ℤ) - ((nwHybridU A₀ A₁).card : ℤ) =
      ((Finset.univ.filter fun u : BitString ℓ => f u = A₁ u).card : ℤ) -
        ((Finset.univ.filter fun u : BitString ℓ => f u = A₀ u).card : ℤ) := by
  simp only [nwHybridV, nwHybridU, Finset.card_filter, Nat.cast_sum]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases f u <;> cases A₀ u <;> cases A₁ u <;> norm_num

/-- Quantitative `2a`-padded approximate equicardinality between `nwHybridV` and `nwHybridU` when
`f` has correlation discrepancy at most `a` against both `A₀` and `A₁`. -/
theorem nwHybrid_copySurjEq {ℓ : ℕ} (f A₀ A₁ : BooleanFunction ℓ) {a : ℝ} {pad : ℕ}
    (hA₀ : |(((Finset.univ.filter fun u : BitString ℓ => A₀ u = f u).card : ℝ) -
      (2 ^ ℓ : ℝ) / 2)| ≤ a)
    (hA₁ : |(((Finset.univ.filter fun u : BitString ℓ => A₁ u = f u).card : ℝ) -
      (2 ^ ℓ : ℝ) / 2)| ≤ a)
    (hpad : 2 * a ≤ (pad : ℝ)) :
    CopySurjEq (nwHybridV f A₀ A₁) (nwHybridU A₀ A₁) pad := by
  have hid_z := nwHybrid_card_diff f A₀ A₁
  have hid_r : ((nwHybridV f A₀ A₁).card : ℝ) - ((nwHybridU A₀ A₁).card : ℝ) =
      ((Finset.univ.filter fun u : BitString ℓ => A₁ u = f u).card : ℝ) -
        ((Finset.univ.filter fun u : BitString ℓ => A₀ u = f u).card : ℝ) := by
    have h1 : (Finset.univ.filter fun u : BitString ℓ => f u = A₁ u) =
        Finset.univ.filter fun u : BitString ℓ => A₁ u = f u := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_comm
    have h0 : (Finset.univ.filter fun u : BitString ℓ => f u = A₀ u) =
        Finset.univ.filter fun u : BitString ℓ => A₀ u = f u := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_comm
    rw [h1, h0] at hid_z
    exact_mod_cast hid_z
  have habs : |((nwHybridV f A₀ A₁).card : ℝ) - ((nwHybridU A₀ A₁).card : ℝ)| ≤ (pad : ℝ) := by
    rw [hid_r]
    have hsplit : ((Finset.univ.filter fun u : BitString ℓ => A₁ u = f u).card : ℝ) -
        ((Finset.univ.filter fun u : BitString ℓ => A₀ u = f u).card : ℝ) =
      (((Finset.univ.filter fun u : BitString ℓ => A₁ u = f u).card : ℝ) - (2 ^ ℓ : ℝ) / 2) -
        (((Finset.univ.filter fun u : BitString ℓ => A₀ u = f u).card : ℝ) - (2 ^ ℓ : ℝ) / 2) := by
      ring
    rw [hsplit]
    exact le_trans (abs_sub _ _) (by linarith)
  have hbds := abs_le.mp habs
  have hle1 : (nwHybridV f A₀ A₁).card ≤ (nwHybridU A₀ A₁).card + pad := by
    have hr : ((nwHybridV f A₀ A₁).card : ℝ) ≤ ((nwHybridU A₀ A₁).card + pad : ℕ) := by
      push_cast
      linarith
    exact_mod_cast hr
  have hle2 : (nwHybridU A₀ A₁).card ≤ (nwHybridV f A₀ A₁).card + pad := by
    have hr : ((nwHybridU A₀ A₁).card : ℝ) ≤ ((nwHybridV f A₀ A₁).card + pad : ℕ) := by
      push_cast
      linarith
    exact_mod_cast hr
  exact ⟨copySurjLe_of_card_le hle1, copySurjLe_of_card_le hle2⟩

/-! ### Truncated inclusion–exclusion (Bonferroni inequalities) -/

/-- Alternating binomial sum `∑_{1 ≤ j ≤ k} (-1)^(j + 1) * Nat.choose r j`. -/
@[expose] def bonferroniBinomSum (r k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (j + 1) * (Nat.choose r j : ℤ)

/-- Pascal telescoping identity for alternating binomial prefix sums:
`∑_{j = 0}^k (-1)^j * C(r' + 1, j) = (-1)^k * C(r', k)`. -/
theorem pascal_alternating_prefix_sum (r' k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * (Nat.choose (r' + 1) j : ℤ)) =
      (-1 : ℤ) ^ k * (Nat.choose r' k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]
    ring

/-- Closed form `bonferroniBinomSum (r' + 1) k = 1 - (-1)^k * C(r', k)`. -/
theorem bonferroniBinomSum_eq_one_sub (r' k : ℕ) :
    bonferroniBinomSum (r' + 1) k = 1 - (-1 : ℤ) ^ k * (Nat.choose r' k : ℤ) := by
  have hIco : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
    ext j
    simp
  have hsplit : (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * (Nat.choose (r' + 1) j : ℤ)) =
      1 - bonferroniBinomSum (r' + 1) k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ k), hIco]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, bonferroniBinomSum]
    have hneg : ∀ j : ℕ, (-1 : ℤ) ^ j * (Nat.choose (r' + 1) j : ℤ) =
        -((-1 : ℤ) ^ (j + 1) * (Nat.choose (r' + 1) j : ℤ)) := fun j => by
      rw [pow_succ]
      ring
    simp_rw [hneg, Finset.sum_neg_distrib]
    ring
  have hp := pascal_alternating_prefix_sum r' k
  linarith

/-- Truncated inclusion–exclusion estimator `∑_{0 < |I| ≤ k} (-1)^(|I| + 1) * |⋂_{i ∈ I} X i|`
inside an ambient finset `U`. -/
@[expose] def inclExclTrunc {m : ℕ} {α : Type*} [DecidableEq α] (U : Finset α)
    (X : Fin m → Finset α) (k : ℕ) : ℤ :=
  ∑ I ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun I => 0 < I.card ∧ I.card ≤ k),
    (-1 : ℤ) ^ (I.card + 1) * ((U.filter fun x => ∀ i ∈ I, x ∈ X i).card : ℤ)

private theorem inclExclTrunc_eq_sum_bonferroniBinomSum {m : ℕ} {α : Type*} [DecidableEq α]
    (U : Finset α) (X : Fin m → Finset α) (hSubU : ∀ i : Fin m, X i ⊆ U) (k : ℕ) :
    inclExclTrunc U X k =
      ∑ x ∈ Finset.univ.biUnion X,
        bonferroniBinomSum (Finset.univ.filter fun i : Fin m => x ∈ X i).card k := by
  let Pset := (Finset.univ : Finset (Fin m)).powerset.filter (fun I => 0 < I.card ∧ I.card ≤ k)
  let S_of : α → Finset (Fin m) := fun x => Finset.univ.filter fun i => x ∈ X i
  unfold inclExclTrunc
  change (∑ I ∈ Pset, (-1 : ℤ) ^ (I.card + 1) *
      ((U.filter fun x => ∀ i ∈ I, x ∈ X i).card : ℤ)) =
    ∑ x ∈ Finset.univ.biUnion X, bonferroniBinomSum (S_of x).card k
  have hRewrite : ∀ I ∈ Pset,
      ((U.filter fun x => ∀ i ∈ I, x ∈ X i).card : ℤ) =
        ∑ x ∈ Finset.univ.biUnion X, (if I ⊆ S_of x then (1 : ℤ) else 0) := by
    intro I hI
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hI).2.1
    have hFiltEq : U.filter (fun x => ∀ i ∈ I, x ∈ X i) =
        (Finset.univ.biUnion X).filter (fun x => I ⊆ S_of x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.subset_iff, S_of]
      constructor
      · rintro ⟨_, hall⟩
        exact ⟨⟨i₀, hall i₀ hi₀⟩, hall⟩
      · rintro ⟨⟨i₁, hxi₁⟩, hall⟩
        exact ⟨hSubU i₁ hxi₁, hall⟩
    rw [hFiltEq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hsub : I ⊆ S_of x <;> simp [hsub]
  calc
    ∑ I ∈ Pset, (-1 : ℤ) ^ (I.card + 1) * ((U.filter fun x => ∀ i ∈ I, x ∈ X i).card : ℤ)
      = ∑ I ∈ Pset, ∑ x ∈ Finset.univ.biUnion X,
          (if I ⊆ S_of x then (-1 : ℤ) ^ (I.card + 1) else 0) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [hRewrite I hI, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
    _ = ∑ x ∈ Finset.univ.biUnion X, ∑ I ∈ Pset,
          (if I ⊆ S_of x then (-1 : ℤ) ^ (I.card + 1) else 0) := Finset.sum_comm
    _ = ∑ x ∈ Finset.univ.biUnion X, bonferroniBinomSum (S_of x).card k := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hPowEq : Pset.filter (fun I => I ⊆ S_of x) =
            Finset.biUnion (Finset.Icc 1 k) (fun j => (S_of x).powersetCard j) := by
          ext I
          simp only [Pset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hpos, hle⟩, hsub⟩
            exact ⟨I.card, ⟨hpos, hle⟩, hsub, rfl⟩
          · rintro ⟨j, ⟨hj1, hjk⟩, hsub, rfl⟩
            exact ⟨⟨hj1, hjk⟩, hsub⟩
        rw [← Finset.sum_filter, hPowEq, Finset.sum_biUnion]
        · unfold bonferroniBinomSum
          refine Finset.sum_congr rfl fun j _ => ?_
          have hconst : ∑ I ∈ (S_of x).powersetCard j, (-1 : ℤ) ^ (I.card + 1) =
              ∑ _I ∈ (S_of x).powersetCard j, (-1 : ℤ) ^ (j + 1) :=
            Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_powersetCard.mp hI).2]
          rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
        · intro j₁ _ j₂ _ hjne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro I hI₁ hI₂
          exact hjne ((Finset.mem_powersetCard.mp hI₁).2.symm.trans
            (Finset.mem_powersetCard.mp hI₂).2)

/-- Odd-order Bonferroni upper bound: when `Odd k`, the truncated inclusion–exclusion estimator
upper-bounds the union cardinality. -/
theorem card_biUnion_le_inclExclTrunc_of_odd {m : ℕ} {α : Type*} [DecidableEq α]
    (U : Finset α) (X : Fin m → Finset α) (hSubU : ∀ i : Fin m, X i ⊆ U) {k : ℕ} (hk : Odd k) :
    ((Finset.univ.biUnion X).card : ℤ) ≤ inclExclTrunc U X k := by
  rw [inclExclTrunc_eq_sum_bonferroniBinomSum U X hSubU k]
  rcases hk with ⟨t, rfl⟩
  have hodd_pow : (-1 : ℤ) ^ (2 * t + 1) = -1 := by
    rw [pow_add, pow_mul, pow_one]
    norm_num
  calc
    ((Finset.univ.biUnion X).card : ℤ) = ∑ _x ∈ Finset.univ.biUnion X, (1 : ℤ) := by simp
    _ ≤ ∑ x ∈ Finset.univ.biUnion X,
        bonferroniBinomSum (Finset.univ.filter fun i : Fin m => x ∈ X i).card (2 * t + 1) := by
      refine Finset.sum_le_sum fun x hx => ?_
      rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
      have hc : 1 ≤ (Finset.univ.filter fun i : Fin m => x ∈ X i).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩
      set r := (Finset.univ.filter fun i : Fin m => x ∈ X i).card
      have hr : r = (r - 1) + 1 := (Nat.sub_add_cancel hc).symm
      rw [hr, bonferroniBinomSum_eq_one_sub, hodd_pow]
      have hnn : (0 : ℤ) ≤ (Nat.choose (r - 1) (2 * t + 1) : ℤ) := Nat.cast_nonneg _
      linarith

/-- Even-order Bonferroni lower bound: when `Even k`, the truncated inclusion–exclusion estimator
lower-bounds the union cardinality. -/
theorem inclExclTrunc_le_card_biUnion_of_even {m : ℕ} {α : Type*} [DecidableEq α]
    (U : Finset α) (X : Fin m → Finset α) (hSubU : ∀ i : Fin m, X i ⊆ U) {k : ℕ} (hk : Even k) :
    inclExclTrunc U X k ≤ ((Finset.univ.biUnion X).card : ℤ) := by
  rw [inclExclTrunc_eq_sum_bonferroniBinomSum U X hSubU k]
  rcases hk with ⟨t, rfl⟩
  have heven_pow : (-1 : ℤ) ^ (t + t) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  calc
    ∑ x ∈ Finset.univ.biUnion X,
        bonferroniBinomSum (Finset.univ.filter fun i : Fin m => x ∈ X i).card (t + t)
      ≤ ∑ _x ∈ Finset.univ.biUnion X, (1 : ℤ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
        have hc : 1 ≤ (Finset.univ.filter fun i : Fin m => x ∈ X i).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩
        set r := (Finset.univ.filter fun i : Fin m => x ∈ X i).card
        have hr : r = (r - 1) + 1 := (Nat.sub_add_cancel hc).symm
        rw [hr, bonferroniBinomSum_eq_one_sub, heven_pow]
        have hnn : (0 : ℤ) ≤ (Nat.choose (r - 1) (t + t) : ℤ) := Nat.cast_nonneg _
        linarith
    _ = ((Finset.univ.biUnion X).card : ℤ) := by simp

/-- Full inclusion–exclusion equality when `m ≤ k`. -/
theorem inclExclTrunc_eq_card_biUnion_of_le {m : ℕ} {α : Type*} [DecidableEq α]
    (U : Finset α) (X : Fin m → Finset α) (hSubU : ∀ i : Fin m, X i ⊆ U) {k : ℕ} (hmk : m ≤ k) :
    inclExclTrunc U X k = ((Finset.univ.biUnion X).card : ℤ) := by
  rw [inclExclTrunc_eq_sum_bonferroniBinomSum U X hSubU k]
  calc
    ∑ x ∈ Finset.univ.biUnion X,
        bonferroniBinomSum (Finset.univ.filter fun i : Fin m => x ∈ X i).card k
      = ∑ _x ∈ Finset.univ.biUnion X, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
        set Sx := Finset.univ.filter fun j : Fin m => x ∈ X j
        have hc : 1 ≤ Sx.card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩
        have hle_m : Sx.card ≤ m := by
          simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ Sx
        have hlt_k : Sx.card - 1 < k := by omega
        have hr : Sx.card = (Sx.card - 1) + 1 := (Nat.sub_add_cancel hc).symm
        rw [hr, bonferroniBinomSum_eq_one_sub, Nat.choose_eq_zero_of_lt hlt_k]
        simp
    _ = ((Finset.univ.biUnion X).card : ℤ) := by simp

/-- Three-singleton parity-flip sharpness witness for truncated inclusion–exclusion:
on `X₀ = X₁ = X₂ = {false}`, `inclExclTrunc` equals `3 > 1` at `k = 1`, `0 < 1` at `k = 2`,
and `1` at `k = 3`. -/
theorem bonferroni_three_singletons_sharpness :
    let U : Finset Bool := {false, true}
    let X : Fin 3 → Finset Bool := fun _ => {false}
    inclExclTrunc U X 1 = 3 ∧
    inclExclTrunc U X 2 = 0 ∧
    inclExclTrunc U X 3 = 1 ∧
    (Finset.univ.biUnion X).card = 1 := by
  decide

/-! ## §6. Odd-Sample Medians & Clamped Cauchy Stabilization -/

section MedianAndCauchy

open scoped Classical in
/-- Exact sample median of `2 * t + 1` real numbers: the least sample value `v` such that at least
`t + 1` coordinates satisfy `xs i ≤ v`. -/
noncomputable def oddSampleMedian {t : ℕ} (xs : Fin (2 * t + 1) → ℝ) : ℝ :=
  let S := (Finset.univ : Finset (Fin (2 * t + 1))).image xs
  have hS : S.Nonempty := ⟨xs 0, Finset.mem_image_of_mem xs (Finset.mem_univ 0)⟩
  let Good := S.filter fun v =>
    t + 1 ≤ (Finset.univ.filter fun i : Fin (2 * t + 1) => xs i ≤ v).card
  have hGood : Good.Nonempty := by
    refine ⟨S.max' hS, Finset.mem_filter.mpr ⟨Finset.max'_mem S hS, ?_⟩⟩
    have hAll :
        (Finset.univ.filter fun i : Fin (2 * t + 1) => xs i ≤ S.max' hS) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_max' S (xs i) (Finset.mem_image_of_mem xs (Finset.mem_univ i))
    rw [hAll, Finset.card_univ, Fintype.card_fin]
    omega
  Good.min' hGood

/-- Both `#{i | xs i ≤ oddSampleMedian xs}` and `#{i | oddSampleMedian xs ≤ xs i}` are at least
`t + 1`. -/
theorem oddSampleMedian_halfspace_cards {t : ℕ} (xs : Fin (2 * t + 1) → ℝ) :
    open Classical in
    t + 1 ≤ (Finset.univ.filter fun i : Fin (2 * t + 1) => xs i ≤ oddSampleMedian xs).card ∧
    t + 1 ≤ (Finset.univ.filter fun i : Fin (2 * t + 1) => oddSampleMedian xs ≤ xs i).card := by
  classical
  let S := (Finset.univ : Finset (Fin (2 * t + 1))).image xs
  have hS : S.Nonempty := ⟨xs 0, Finset.mem_image_of_mem xs (Finset.mem_univ 0)⟩
  let Good := S.filter fun v =>
    t + 1 ≤ (Finset.univ.filter fun i : Fin (2 * t + 1) => xs i ≤ v).card
  have hGood : Good.Nonempty := by
    refine ⟨S.max' hS, Finset.mem_filter.mpr ⟨Finset.max'_mem S hS, ?_⟩⟩
    have hAll :
        (Finset.univ.filter fun i : Fin (2 * t + 1) => xs i ≤ S.max' hS) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_max' S (xs i) (Finset.mem_image_of_mem xs (Finset.mem_univ i))
    rw [hAll, Finset.card_univ, Fintype.card_fin]
    omega
  have hMem : oddSampleMedian xs ∈ Good := Finset.min'_mem Good hGood
  have hLower :
      t + 1 ≤ (Finset.univ.filter fun i : Fin (2 * t + 1) => xs i ≤ oddSampleMedian xs).card :=
    (Finset.mem_filter.mp hMem).2
  refine ⟨hLower, ?_⟩
  by_contra hLt
  push Not at hLt
  let Below := Finset.univ.filter fun i : Fin (2 * t + 1) => xs i < oddSampleMedian xs
  have hPart : Below.card +
      (Finset.univ.filter fun i : Fin (2 * t + 1) => oddSampleMedian xs ≤ xs i).card =
        2 * t + 1 := by
    have hp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * t + 1))))
      (p := fun i : Fin (2 * t + 1) => oddSampleMedian xs ≤ xs i)
    have heq : (Finset.univ.filter fun i : Fin (2 * t + 1) => ¬ oddSampleMedian xs ≤ xs i) =
        Below := by
      ext i
      simp [Below]
    rw [heq, add_comm] at hp
    simpa only [Finset.card_univ, Fintype.card_fin] using hp
  have hBelowGe : t + 1 ≤ Below.card := by omega
  have hBelowNE : (Below.image xs).Nonempty := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < Below.card)
    exact ⟨xs i₀, Finset.mem_image_of_mem xs hi₀⟩
  let v' := (Below.image xs).max' hBelowNE
  have hv'MemB : v' ∈ Below.image xs := Finset.max'_mem _ hBelowNE
  rcases Finset.mem_image.mp hv'MemB with ⟨i_star, hi_star, hxs_star⟩
  have hv'_lt : v' < oddSampleMedian xs := by
    rw [← hxs_star]
    exact (Finset.mem_filter.mp hi_star).2
  have hv'Good : v' ∈ Good := by
    refine Finset.mem_filter.mpr
      ⟨hxs_star ▸ Finset.mem_image_of_mem xs (Finset.mem_univ i_star), ?_⟩
    refine le_trans hBelowGe (Finset.card_le_card fun i hi => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.le_max' (Below.image xs) (xs i) (Finset.mem_image_of_mem xs hi)
  have hMinLe : oddSampleMedian xs ≤ v' := Finset.min'_le Good v' hv'Good
  linarith

/-- Majority interval containment for `oddSampleMedian`: if at least `t + 1` of the `2 * t + 1`
samples lie in `[lo, hi]`, then `oddSampleMedian xs ∈ [lo, hi]`. -/
theorem oddSampleMedian_mem_Icc_of_majority {t : ℕ} {xs : Fin (2 * t + 1) → ℝ} {lo hi : ℝ}
    (hMaj : open Classical in
      t + 1 ≤ (Finset.univ.filter fun i : Fin (2 * t + 1) => lo ≤ xs i ∧ xs i ≤ hi).card) :
    lo ≤ oddSampleMedian xs ∧ oddSampleMedian xs ≤ hi := by
  classical
  obtain ⟨hLeMed, hGeMed⟩ := oddSampleMedian_halfspace_cards xs
  let InInt := Finset.univ.filter fun i : Fin (2 * t + 1) => lo ≤ xs i ∧ xs i ≤ hi
  refine ⟨?_, ?_⟩
  · by_contra hLtLo
    push Not at hLtLo
    let LeMed := Finset.univ.filter fun i : Fin (2 * t + 1) => xs i ≤ oddSampleMedian xs
    have hDisj : Disjoint LeMed InInt := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hx1 := (Finset.mem_filter.mp h1).2
      have hx2 := (Finset.mem_filter.mp h2).2.1
      linarith
    have hUnionLe : (LeMed ∪ InInt).card ≤ 2 * t + 1 := by
      calc
        (LeMed ∪ InInt).card ≤ (Finset.univ : Finset (Fin (2 * t + 1))).card :=
          Finset.card_le_univ _
        _ = 2 * t + 1 := by simp
    rw [Finset.card_union_of_disjoint hDisj] at hUnionLe
    change t + 1 ≤ InInt.card at hMaj
    change t + 1 ≤ LeMed.card at hLeMed
    omega
  · by_contra hGtHi
    push Not at hGtHi
    let GeMed := Finset.univ.filter fun i : Fin (2 * t + 1) => oddSampleMedian xs ≤ xs i
    have hDisj : Disjoint GeMed InInt := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hx1 := (Finset.mem_filter.mp h1).2
      have hx2 := (Finset.mem_filter.mp h2).2.2
      linarith
    have hUnionLe : (GeMed ∪ InInt).card ≤ 2 * t + 1 := by
      calc
        (GeMed ∪ InInt).card ≤ (Finset.univ : Finset (Fin (2 * t + 1))).card :=
          Finset.card_le_univ _
        _ = 2 * t + 1 := by simp
    rw [Finset.card_union_of_disjoint hDisj] at hUnionLe
    change t + 1 ≤ InInt.card at hMaj
    change t + 1 ≤ GeMed.card at hGeMed
    omega

/-- Sharpness witness for the majority threshold `t + 1` in `oddSampleMedian_mem_Icc_of_majority`:
for `xs = ![0, 1, 1]` (`t = 1`), only `1` coordinate lies in `[-1/4, 1/4]`, and
`1 / 4 < oddSampleMedian xs`. -/
theorem oddSampleMedian_majority_threshold_sharp :
    open Classical in
    let xs : Fin 3 → ℝ := ![0, 1, 1]
    (Finset.univ.filter fun i : Fin 3 => -(1 / 4 : ℝ) ≤ xs i ∧ xs i ≤ (1 / 4 : ℝ)).card = 1 ∧
    (1 / 4 : ℝ) < oddSampleMedian (t := 1) xs := by
  classical
  intro xs
  have hcard :
      (Finset.univ.filter fun i : Fin 3 => -(1 / 4 : ℝ) ≤ xs i ∧ xs i ≤ (1 / 4 : ℝ)).card = 1 := by
    have hfilt :
        (Finset.univ.filter fun i : Fin 3 => -(1 / 4 : ℝ) ≤ xs i ∧ xs i ≤ (1 / 4 : ℝ)) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i <;> norm_num [xs]
    rw [hfilt]
    simp
  refine ⟨hcard, ?_⟩
  have hMaj1 :
      1 + 1 ≤ (Finset.univ.filter fun i : Fin 3 => (1 : ℝ) ≤ xs i ∧ xs i ≤ 1).card := by
    have hfilt1 : (Finset.univ.filter fun i : Fin 3 => (1 : ℝ) ≤ xs i ∧ xs i ≤ 1) = {1, 2} := by
      ext i
      fin_cases i <;> simp [xs]
    rw [hfilt1]
    decide
  have hMed1 := (oddSampleMedian_mem_Icc_of_majority (t := 1) hMaj1).1
  linarith

/-- Clamping cut-off `max p (min q x)` onto `[p, q]`. -/
@[expose] def cutOff (p q x : ℝ) : ℝ :=
  max p (min q x)

/-- Whenever `p ≤ q`, `cutOff p q x` lies in `[p, q]`. -/
theorem cutOff_mem_Icc {p q : ℝ} (hpq : p ≤ q) (x : ℝ) :
    p ≤ cutOff p q x ∧ cutOff p q x ≤ q := by
  unfold cutOff
  exact ⟨le_max_left _ _, max_le hpq (min_le_left q x)⟩

/-- `cutOff p q` acts as the identity on `[p, q]`. -/
theorem cutOff_eq_self {p q x : ℝ} (hp : p ≤ x) (hq : x ≤ q) :
    cutOff p q x = x := by
  unfold cutOff
  rw [min_eq_right hq, max_eq_right hp]

/-- Symmetric clamping satisfies `|cutOff (-r) r x| ≤ r` for `0 ≤ r`. -/
theorem abs_cutOff_symm_le {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    |cutOff (-r) r x| ≤ r := by
  obtain ⟨h1, h2⟩ := cutOff_mem_Icc (by linarith : -r ≤ r) x
  exact abs_le.mpr ⟨h1, h2⟩

/-- `cutOff p q` is `1`-Lipschitz: `|cutOff p q x - cutOff p q y| ≤ |x - y|`. -/
theorem abs_cutOff_sub_le (p q x y : ℝ) :
    |cutOff p q x - cutOff p q y| ≤ |x - y| := by
  have hmin : |min q x - min q y| ≤ |x - y| := by
    rcases le_total q x with hqx | hxq <;> rcases le_total q y with hqy | hyq
    · simp [min_eq_left hqx, min_eq_left hqy]
    · rw [min_eq_left hqx, min_eq_right hyq]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (x - y), neg_abs_le (x - y)],
        by linarith [abs_nonneg (x - y), le_abs_self (x - y)]⟩
    · rw [min_eq_right hxq, min_eq_left hqy]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (x - y), neg_abs_le (x - y)],
        by linarith [abs_nonneg (x - y), le_abs_self (x - y)]⟩
    · rw [min_eq_right hxq, min_eq_right hyq]
  unfold cutOff
  set u := min q x
  set v := min q y
  refine le_trans ?_ hmin
  rcases le_total p u with hpu | hup <;> rcases le_total p v with hpv | hvp
  · rw [max_eq_right hpu, max_eq_right hpv]
  · rw [max_eq_right hpu, max_eq_left hvp]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (u - v), neg_abs_le (u - v)],
      by linarith [abs_nonneg (u - v), le_abs_self (u - v)]⟩
  · rw [max_eq_left hup, max_eq_right hpv]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (u - v), neg_abs_le (u - v)],
      by linarith [abs_nonneg (u - v), le_abs_self (u - v)]⟩
  · simp [max_eq_left hup, max_eq_left hvp]

/-- Unclamped telescoping sum of step-clamped increments:
`a 1 + ∑_{i = 2}^k cutOff (-1 / (2 i²)) (1 / (2 i²)) (a i - a (i - 1))`. -/
@[expose] noncomputable def cauchyCutRaw (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  a 1 + ∑ i ∈ Finset.Icc 2 k,
    cutOff (-(1 / (2 * (i : ℝ) ^ 2))) (1 / (2 * (i : ℝ) ^ 2)) (a i - a (i - 1))

/-- Unit-interval clamped Cauchy stabilization `cutOff 0 1 (cauchyCutRaw a k)` of a real sequence
`a : ℕ → ℝ`. -/
@[expose] noncomputable def cauchyCutSeq (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  cutOff 0 1 (cauchyCutRaw a k)

/-- Telescoping bound `∑_{i = k + 1}^ℓ 1 / (2 i²) ≤ (1 / 2) * (1 / k - 1 / ℓ)` for `1 ≤ k ≤ ℓ`. -/
theorem sum_inv_two_sq_Icc_le {k ℓ : ℕ} (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) :
    (∑ i ∈ Finset.Icc (k + 1) ℓ, (1 : ℝ) / (2 * (i : ℝ) ^ 2)) ≤
      (1 / 2 : ℝ) * (1 / (k : ℝ) - 1 / (ℓ : ℝ)) := by
  induction ℓ, hkℓ using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty]
    simp
  | succ m hkm ih =>
    have hm1 : k + 1 ≤ m + 1 := Nat.add_le_add_right hkm 1
    rw [Finset.sum_Icc_succ_top hm1]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans hk hkm))
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
      have hdiff : (1 / 2 : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
          (1 : ℝ) / (2 * (m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm1_pos
        field_simp [hm_ne, hm1_ne]
        push_cast
        ring
      rw [hdiff]
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      nlinarith
    linarith

/-- Every term `cauchyCutSeq a k` lies in `[0, 1]`. -/
theorem cauchyCutSeq_mem_Icc (a : ℕ → ℝ) (k : ℕ) :
    0 ≤ cauchyCutSeq a k ∧ cauchyCutSeq a k ≤ 1 :=
  cutOff_mem_Icc (by norm_num : (0 : ℝ) ≤ 1) (cauchyCutRaw a k)

/-- Unconditional Cauchy tail bound for `cauchyCutSeq`: for every sequence `a : ℕ → ℝ` and
`1 ≤ k ≤ ℓ`, `|cauchyCutSeq a ℓ - cauchyCutSeq a k| ≤ (1 / 2) * (1 / k - 1 / ℓ)`. -/
theorem cauchyCutSeq_tail_le (a : ℕ → ℝ) {k ℓ : ℕ} (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) :
    |cauchyCutSeq a ℓ - cauchyCutSeq a k| ≤ (1 / 2 : ℝ) * (1 / (k : ℝ) - 1 / (ℓ : ℝ)) := by
  have hSplitIcc : Finset.Icc 2 ℓ = Finset.Icc 2 k ∪ Finset.Icc (k + 1) ℓ := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hDisjIcc : Disjoint (Finset.Icc 2 k) (Finset.Icc (k + 1) ℓ) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have hRawDiff : cauchyCutRaw a ℓ - cauchyCutRaw a k =
      ∑ i ∈ Finset.Icc (k + 1) ℓ,
        cutOff (-(1 / (2 * (i : ℝ) ^ 2))) (1 / (2 * (i : ℝ) ^ 2)) (a i - a (i - 1)) := by
    unfold cauchyCutRaw
    rw [hSplitIcc, Finset.sum_union hDisjIcc]
    ring
  calc
    |cauchyCutSeq a ℓ - cauchyCutSeq a k|
      ≤ |cauchyCutRaw a ℓ - cauchyCutRaw a k| := abs_cutOff_sub_le 0 1 _ _
    _ = |∑ i ∈ Finset.Icc (k + 1) ℓ,
          cutOff (-(1 / (2 * (i : ℝ) ^ 2))) (1 / (2 * (i : ℝ) ^ 2)) (a i - a (i - 1))| := by
        rw [hRawDiff]
    _ ≤ ∑ i ∈ Finset.Icc (k + 1) ℓ,
          |cutOff (-(1 / (2 * (i : ℝ) ^ 2))) (1 / (2 * (i : ℝ) ^ 2)) (a i - a (i - 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc (k + 1) ℓ, (1 : ℝ) / (2 * (i : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact abs_cutOff_symm_le (by positivity) (a i - a (i - 1))
    _ ≤ (1 / 2 : ℝ) * (1 / (k : ℝ) - 1 / (ℓ : ℝ)) := sum_inv_two_sq_Icc_le hk hkℓ

/-- Sampling stability of `cauchyCutSeq`: if `|c i - a i| ≤ ε` for all `i ∈ Finset.Icc 1 k`
(`1 ≤ k`), then `|cauchyCutSeq c k - cauchyCutSeq a k| ≤ (2 * k - 1) * ε`. -/
theorem cauchyCutSeq_sampling_stability {k : ℕ} (hk : 1 ≤ k) (a c : ℕ → ℝ) {ε : ℝ}
    (hc : ∀ i ∈ Finset.Icc 1 k, |c i - a i| ≤ ε) :
    |cauchyCutSeq c k - cauchyCutSeq a k| ≤ (2 * (k : ℝ) - 1) * ε := by
  have hRaw : |cauchyCutRaw c k - cauchyCutRaw a k| ≤ (2 * (k : ℝ) - 1) * ε := by
    unfold cauchyCutRaw
    have hre : (c 1 + ∑ i ∈ Finset.Icc 2 k,
          cutOff (-(1 / (2 * (i : ℝ) ^ 2))) (1 / (2 * (i : ℝ) ^ 2)) (c i - c (i - 1))) -
        (a 1 + ∑ i ∈ Finset.Icc 2 k,
          cutOff (-(1 / (2 * (i : ℝ) ^ 2))) (1 / (2 * (i : ℝ) ^ 2)) (a i - a (i - 1))) =
        (c 1 - a 1) + ∑ i ∈ Finset.Icc 2 k,
          (cutOff (-(1 / (2 * (i : ℝ) ^ 2))) (1 / (2 * (i : ℝ) ^ 2)) (c i - c (i - 1)) -
           cutOff (-(1 / (2 * (i : ℝ) ^ 2))) (1 / (2 * (i : ℝ) ^ 2)) (a i - a (i - 1))) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hre]
    have h1 : |c 1 - a 1| ≤ ε := hc 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
    have hEach : ∀ i ∈ Finset.Icc 2 k,
        |cutOff (-(1 / (2 * (i : ℝ) ^ 2))) (1 / (2 * (i : ℝ) ^ 2)) (c i - c (i - 1)) -
         cutOff (-(1 / (2 * (i : ℝ) ^ 2))) (1 / (2 * (i : ℝ) ^ 2)) (a i - a (i - 1))| ≤
          2 * ε := by
      intro i hi
      obtain ⟨hi2, hik⟩ := Finset.mem_Icc.mp hi
      have hlip := abs_cutOff_sub_le (-(1 / (2 * (i : ℝ) ^ 2))) (1 / (2 * (i : ℝ) ^ 2))
        (c i - c (i - 1)) (a i - a (i - 1))
      have hdiff_eq : (c i - c (i - 1)) - (a i - a (i - 1)) =
          (c i - a i) - (c (i - 1) - a (i - 1)) := by ring
      rw [hdiff_eq] at hlip
      have hci := hc i (Finset.mem_Icc.mpr ⟨by omega, hik⟩)
      have hci1 := hc (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact le_trans hlip (le_trans (abs_sub _ _) (by linarith))
    have hSumLe : (∑ i ∈ Finset.Icc 2 k,
        |cutOff (-(1 / (2 * (i : ℝ) ^ 2))) (1 / (2 * (i : ℝ) ^ 2)) (c i - c (i - 1)) -
         cutOff (-(1 / (2 * (i : ℝ) ^ 2))) (1 / (2 * (i : ℝ) ^ 2)) (a i - a (i - 1))|) ≤
        ((k - 1 : ℕ) : ℝ) * (2 * ε) := by
      calc
        _ ≤ ∑ _i ∈ Finset.Icc 2 k, (2 * ε) := Finset.sum_le_sum hEach
        _ = ((Finset.Icc 2 k).card : ℝ) * (2 * ε) := by simp
        _ = ((k - 1 : ℕ) : ℝ) * (2 * ε) := by
          have hcard : (Finset.Icc 2 k).card = k - 1 := by
            rw [Nat.card_Icc]
            omega
          rw [hcard]
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]
      norm_cast
    rw [hk_sub] at hSumLe
    exact le_trans (abs_add_le _ _) (le_trans (add_le_add h1 (Finset.abs_sum_le_sum_abs _ _))
      (by linarith))
  exact le_trans (abs_cutOff_sub_le 0 1 _ _) hRaw

/-- Two-scale consistency for `cauchyCutSeq`: with per-index sampling tolerances `1 / (4 * k²)`
and `1 / (4 * ℓ²)` (`1 ≤ k ≤ ℓ`), `a_star := cauchyCutSeq a ℓ ∈ [0, 1]` simultaneously approximates
`cauchyCutSeq c_k k` within `< 1 / k` and `cauchyCutSeq c_ℓ ℓ` within `< 1 / ℓ`. -/
theorem cauchyCutSeq_two_scale_consistency (a : ℕ → ℝ) {k ℓ : ℕ} (hk : 1 ≤ k) (hkℓ : k ≤ ℓ)
    (c_k c_ℓ : ℕ → ℝ)
    (hc_k : ∀ i ∈ Finset.Icc 1 k, |c_k i - a i| ≤ 1 / (4 * (k : ℝ) ^ 2))
    (hc_ℓ : ∀ i ∈ Finset.Icc 1 ℓ, |c_ℓ i - a i| ≤ 1 / (4 * (ℓ : ℝ) ^ 2)) :
    let a_star := cauchyCutSeq a ℓ
    0 ≤ a_star ∧ a_star ≤ 1 ∧
    |cauchyCutSeq c_k k - a_star| < 1 / (k : ℝ) ∧
    |cauchyCutSeq c_ℓ ℓ - a_star| < 1 / (ℓ : ℝ) := by
  intro a_star
  have hℓ : 1 ≤ ℓ := le_trans hk hkℓ
  have hRangeℓ := cauchyCutSeq_mem_Icc a ℓ
  have hTail := cauchyCutSeq_tail_le a hk hkℓ
  have hck := cauchyCutSeq_sampling_stability hk a c_k hc_k
  have hcℓ := cauchyCutSeq_sampling_stability hℓ a c_ℓ hc_ℓ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hck_lt : (2 * (k : ℝ) - 1) * (1 / (4 * (k : ℝ) ^ 2)) < 1 / (2 * (k : ℝ)) := by
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hdiff : 1 / (2 * (k : ℝ)) - (2 * (k : ℝ) - 1) * (1 / (4 * (k : ℝ) ^ 2)) =
        1 / (4 * (k : ℝ) ^ 2) := by
      field_simp [hk_ne]
      ring
    have hpos_sq : (0 : ℝ) < 1 / (4 * (k : ℝ) ^ 2) := by positivity
    linarith
  have hcℓ_lt : (2 * (ℓ : ℝ) - 1) * (1 / (4 * (ℓ : ℝ) ^ 2)) < 1 / (2 * (ℓ : ℝ)) := by
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓ_pos
    have hdiff : 1 / (2 * (ℓ : ℝ)) - (2 * (ℓ : ℝ) - 1) * (1 / (4 * (ℓ : ℝ) ^ 2)) =
        1 / (4 * (ℓ : ℝ) ^ 2) := by
      field_simp [hℓ_ne]
      ring
    have hpos_sq : (0 : ℝ) < 1 / (4 * (ℓ : ℝ) ^ 2) := by positivity
    linarith
  have hTriK : |cauchyCutSeq c_k k - a_star| ≤
      |cauchyCutSeq c_k k - cauchyCutSeq a k| + |cauchyCutSeq a k - a_star| := by
    have heq : cauchyCutSeq c_k k - a_star =
        (cauchyCutSeq c_k k - cauchyCutSeq a k) + (cauchyCutSeq a k - a_star) := by ring
    rw [heq]
    exact abs_add_le _ _
  rw [abs_sub_comm (cauchyCutSeq a k) a_star] at hTriK
  have hHalfℓ_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 / (ℓ : ℝ)) := by positivity
  have h1k_eq : 1 / (2 * (k : ℝ)) + (1 / 2 : ℝ) * (1 / (k : ℝ)) = 1 / (k : ℝ) := by
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    field_simp [hk_ne]
    ring
  have h1ℓ_lt : 1 / (2 * (ℓ : ℝ)) < 1 / (ℓ : ℝ) := by
    apply one_div_lt_one_div_of_lt hℓ_pos
    linarith
  exact ⟨hRangeℓ.1, hRangeℓ.2, by linarith, by linarith⟩

/-- Exact telescoping recovery: if `f_val ∈ [0, 1]` and `|a i - f_val| ≤ 1 / (4 * (i + 1)²)` for
all `i ≥ 1`, then every inner cut-off is inactive (`cauchyCutRaw a k = a k`) and
`|cauchyCutSeq a k - f_val| ≤ 1 / (4 * (k + 1)²)`. -/
theorem cauchyCutSeq_exact_recovery (a : ℕ → ℝ) {f_val : ℝ}
    (hf0 : 0 ≤ f_val) (hf1 : f_val ≤ 1)
    (hApprox : ∀ i : ℕ, 1 ≤ i → |a i - f_val| ≤ 1 / (4 * ((i : ℝ) + 1) ^ 2))
    {k : ℕ} (hk : 1 ≤ k) :
    cauchyCutRaw a k = a k ∧
    |cauchyCutSeq a k - f_val| ≤ 1 / (4 * ((k : ℝ) + 1) ^ 2) := by
  have hRawEq : ∀ m : ℕ, 1 ≤ m → cauchyCutRaw a m = a m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      unfold cauchyCutRaw
      have hempty : Finset.Icc 2 1 = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty]
      simp
    | succ r hr ih =>
      unfold cauchyCutRaw at ih ⊢
      have hr2 : 2 ≤ r + 1 := by omega
      rw [Finset.sum_Icc_succ_top hr2, ← add_assoc, ih]
      have hStep1 := hApprox (r + 1) (by omega)
      have hStep0 := hApprox r hr
      have hTri : |a (r + 1) - a r| ≤
          1 / (4 * (((r + 1 : ℕ) : ℝ) + 1) ^ 2) + 1 / (4 * ((r : ℝ) + 1) ^ 2) := by
        have heq : a (r + 1) - a r = (a (r + 1) - f_val) - (a r - f_val) := by ring
        rw [heq]
        exact le_trans (abs_sub _ _) (add_le_add hStep1 hStep0)
      have hLe1 : 1 / (4 * (((r + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
          1 / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hr_nn : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      have hEq0 : 1 / (4 * ((r : ℝ) + 1) ^ 2) = 1 / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) := by
        push_cast
        rfl
      have hAbsLe : |a (r + 1) - a r| ≤ 1 / (2 * ((r + 1 : ℕ) : ℝ) ^ 2) := by
        have hsum : 1 / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) + 1 / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) =
            1 / (2 * ((r + 1 : ℕ) : ℝ) ^ 2) := by ring
        linarith
      obtain ⟨hL, hR⟩ := abs_le.mp hAbsLe
      rw [Nat.add_sub_cancel, cutOff_eq_self hL hR]
      ring
  refine ⟨hRawEq k hk, ?_⟩
  unfold cauchyCutSeq
  rw [hRawEq k hk]
  have hf_cut : f_val = cutOff 0 1 f_val := (cutOff_eq_self hf0 hf1).symm
  conv_lhs => rw [hf_cut]
  exact le_trans (abs_cutOff_sub_le 0 1 (a k) f_val) (hApprox k hk)

/-- Sharpness witness showing the necessity of inner clamping: the oscillating sequence
`oscSeq i = i % 2` jumps by `1` at every step, whereas `cauchyCutSeq oscSeq` satisfies the Cauchy
step bound `|b_{k + 1} - b_k| ≤ 1 / (2 * k)`. -/
theorem unclamped_oscillating_not_cauchy {k : ℕ} (hk : 1 ≤ k) :
    let oscSeq : ℕ → ℝ := fun i => if i % 2 = 0 then 0 else 1
    |oscSeq (k + 1) - oscSeq k| = 1 ∧
    |cauchyCutSeq oscSeq (k + 1) - cauchyCutSeq oscSeq k| ≤ 1 / (2 * (k : ℝ)) := by
  intro oscSeq
  have hTail := cauchyCutSeq_tail_le oscSeq hk (Nat.le_succ k)
  have hHalfK : (1 / 2 : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤ 1 / (2 * (k : ℝ)) := by
    have hk1_nn : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    have heq : (1 / 2 : ℝ) * (1 / (k : ℝ)) = 1 / (2 * (k : ℝ)) := by ring
    linarith
  refine ⟨?_, le_trans hTail hHalfK⟩
  by_cases hev : k % 2 = 0
  · have hodd : (k + 1) % 2 ≠ 0 := by omega
    simp [oscSeq, hev, hodd]
  · have hev1 : (k + 1) % 2 = 0 := by omega
    simp [oscSeq, hev, hev1]

end MedianAndCauchy

end Cslib.Logic.BoundedArithmetic
