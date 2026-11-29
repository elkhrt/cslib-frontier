/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.GrassmannAgreement.GrassmannGraph
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Finite-field linearity soundness, subspace sampling, and arc-transitive Poincaré bounds

This module develops three analytic-combinatorial engines for agreement testing over finite-field
vector spaces:

1. **Finite-field BLR linearity testing and plurality self-correction**
   (`exists_linearMap_of_linearTest_defect`): for any finite field `F` and finite-dimensional
   `F`-vector space `V`, if a function `f : V → F` satisfies the linear combination equation
   `f (c • u + v) = c * f u + f v` with failure probability at most `δ < 1 / 6` for every scalar
   `c : F`, then its plurality self-correction `selfCorrect f` is an exact `F`-linear functional
   `V →ₗ[F] F` disagreeing with `f` on at most a `δ / (1 - 2 * δ)` fraction of `V`.
2. **Subspace containment counts and pair orbit dominance**
   (`card_grassmannVertex_containing_one_mul`, `card_grassmannVertex_containing_two_mul`,
   `expect_prod_le_of_subspace_expect`): sampling a uniformly random `k`-subspace `L` (`2 ≤ k ≤ n`)
   and two independent uniform vectors `(u, v) ∈ L × L` dominates the uniform distribution on
   `V × V` up to the explicit independent-pair density ratio
   `indepPairDensity q k / indepPairDensity q n ≥ 3 / 8`.
3. **Arc-transitive graph Poincaré / plurality-disagreement inequality**
   (`expect_disagree_plurality_le_diam_mul_edgeDisagree`): on any finite graph of diameter at most
   `D` admitting a finite group of automorphisms transitive on directed edges, the fraction of
   vertices disagreeing with the plurality color is at most `D` times the fraction of bichromatic
   directed edges.

## Main definitions

* `Cslib.PCP.voteFrac`, `Cslib.PCP.plurality`: frequency and plurality value of a map on a finite
  domain.
* `Cslib.PCP.linearTestDefect`, `Cslib.PCP.selfCorrect`: finite-field linearity defect and
  majority-vote self-correction.
* `Cslib.PCP.indepPairDensity`: density `(q^m - 1)(q^m - q) / q^(2m)` of linearly independent
  pairs in `F_q^m`.

## Main results

* `Cslib.PCP.expect_ne_plurality_le_expect_ne`: plurality disagreement is bounded by pairwise
  disagreement.
* `Cslib.PCP.exists_linearMap_of_linearTest_defect`: finite-field BLR linearity soundness.
* `Cslib.PCP.card_grassmannVertex_containing_one_mul`,
  `Cslib.PCP.card_grassmannVertex_containing_two_mul`: exact containment identities for `1`- and
  `2`-dimensional subspaces.
* `Cslib.PCP.expect_prod_le_of_subspace_expect`,
  `Cslib.PCP.expect_subspace_le_expect_of_zero`: subspace-to-ambient distribution comparison
  bounds.
* `Cslib.PCP.expect_disagree_plurality_le_diam_mul_edgeDisagree`: diameter-weighted Poincaré bound
  for arc-transitive graphs.
-/

public section

namespace Cslib.PCP

open Finset Module SimpleGraph
open scoped BigOperators

/-! ### Plurality voting on finite domains -/

section Plurality

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- The proportion of inputs `i : ι` where `h i = a`. -/
@[expose] noncomputable def voteFrac (h : ι → α) (a : α) : ℝ :=
  𝔼 i : ι, if h i = a then (1 : ℝ) else 0

/-- A plurality (most frequent) output value of `h : ι → α`. -/
noncomputable def plurality [Fintype α] [Nonempty α] (h : ι → α) : α :=
  Classical.choose (Finset.exists_max_image Finset.univ (voteFrac h) Finset.univ_nonempty)

theorem voteFrac_le_plurality [Fintype α] [Nonempty α] (h : ι → α) (a : α) :
    voteFrac h a ≤ voteFrac h (plurality h) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (voteFrac h) Finset.univ_nonempty)).2 a (Finset.mem_univ a)

theorem voteFrac_nonneg (h : ι → α) (a : α) : 0 ≤ voteFrac h a := by
  unfold voteFrac
  refine Finset.expect_nonneg fun i _ => ?_
  split_ifs <;> norm_num

theorem sum_voteFrac [Nonempty ι] [Fintype α] (h : ι → α) : ∑ a : α, voteFrac h a = 1 := by
  simp only [voteFrac, Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hinner (i : ι) : ∑ a : α, (if h i = a then (1 : ℝ) else 0) = 1 := by
    simp
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

/-- The collision probability `Pr_{i, j}[h i = h j]` equals `∑ a, (voteFrac h a)^2`. -/
theorem expect_eq_eq_sum_sq_voteFrac [Fintype α] (h : ι → α) :
    𝔼 i : ι, 𝔼 j : ι, (if h i = h j then (1 : ℝ) else 0) = ∑ a : α, voteFrac h a ^ 2 := by
  have hpoint (i j : ι) :
      (if h i = h j then (1 : ℝ) else 0) =
        ∑ a : α, (if h i = a then (1 : ℝ) else 0) * (if h j = a then (1 : ℝ) else 0) := by
    by_cases hij : h i = h j
    · simp only [hij, ↓reduceIte]
      rw [Finset.sum_eq_single (h j)]
      · simp
      · intro a _ ha
        simp [Ne.symm ha]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [hij, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hi : h i = a
      · have hj : h j ≠ a := fun hja => hij (hi.trans hja.symm)
        simp [hi, hj]
      · simp [hi]
  simp_rw [hpoint, Finset.expect_sum_comm, sq]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [voteFrac, Fintype.expect_eq_sum_div_card, ← Finset.sum_div, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- The collision probability is bounded above by the plurality frequency. -/
theorem expect_eq_le_voteFrac_plurality [Nonempty ι] [Fintype α] [Nonempty α] (h : ι → α) :
    𝔼 i : ι, 𝔼 j : ι, (if h i = h j then (1 : ℝ) else 0) ≤ voteFrac h (plurality h) := by
  rw [expect_eq_eq_sum_sq_voteFrac]
  calc ∑ a : α, voteFrac h a ^ 2
      ≤ ∑ a : α, voteFrac h (plurality h) * voteFrac h a := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (voteFrac_le_plurality h a) (voteFrac_nonneg h a)
    _ = voteFrac h (plurality h) * ∑ a : α, voteFrac h a := (Finset.mul_sum ..).symm
    _ = voteFrac h (plurality h) := by rw [sum_voteFrac, mul_one]

/-- Disagreement with the plurality value is at most pairwise disagreement. -/
theorem expect_ne_plurality_le_expect_ne [Nonempty ι] [Fintype α] [Nonempty α] (h : ι → α) :
    𝔼 i : ι, (if h i = plurality h then (0 : ℝ) else 1) ≤
      𝔼 i : ι, 𝔼 j : ι, (if h i = h j then (0 : ℝ) else 1) := by
  have h1 :
      𝔼 i : ι, (if h i = plurality h then (0 : ℝ) else 1) = 1 - voteFrac h (plurality h) := by
    have hpt (i : ι) :
        (if h i = plurality h then (0 : ℝ) else (1 : ℝ)) =
          1 - (if h i = plurality h then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    simp_rw [hpt, Finset.expect_sub_distrib, Fintype.expect_const]
    rfl
  have h2 :
      𝔼 i : ι, 𝔼 j : ι, (if h i = h j then (0 : ℝ) else 1) =
        1 - 𝔼 i : ι, 𝔼 j : ι, (if h i = h j then (1 : ℝ) else 0) := by
    have hpt (i j : ι) :
        (if h i = h j then (0 : ℝ) else (1 : ℝ)) =
          1 - (if h i = h j then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    simp_rw [hpt, Finset.expect_sub_distrib, Fintype.expect_const]
  rw [h1, h2]
  linarith [expect_eq_le_voteFrac_plurality h]

end Plurality

/-! ### Finite-field BLR linearity testing and self-correction -/

section FiniteFieldBLR

variable {F V : Type*} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V] [Fintype V]

/-- The failure probability of the linear-combination test `f (c • u + v) = c * f u + f v` over
uniformly random `(u, v) ∈ V × V`. -/
@[expose] noncomputable def linearTestDefect (f : V → F) (c : F) : ℝ :=
  𝔼 u : V, 𝔼 v : V, if f (c • u + v) = c * f u + f v then (0 : ℝ) else 1

/-- The majority-vote (plurality) self-correction of `f : V → F`. -/
noncomputable def selfCorrect [Fintype F] (f : V → F) (x : V) : F :=
  plurality (fun y : V => f (x + y) - f y)

theorem linearTestDefect_nonneg (f : V → F) (c : F) : 0 ≤ linearTestDefect f c := by
  unfold linearTestDefect
  refine Finset.expect_nonneg fun u _ => Finset.expect_nonneg fun v _ => ?_
  split_ifs <;> norm_num

private theorem expect_add_left_shift {β : Type*} [AddCommGroup β] [Fintype β]
    (a : β) (g : β → ℝ) : 𝔼 y : β, g (a + y) = 𝔼 y : β, g y := by
  simp only [Fintype.expect_eq_sum_div_card]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)

/-- For every `x ∈ V`, the plurality vote `f (x + y) - f y` disagrees with `selfCorrect f x` with
probability at most `2 * linearTestDefect f 1`. -/
theorem expect_ne_selfCorrect_le [Fintype F] (f : V → F) (x : V) :
    𝔼 y : V, (if f (x + y) - f y = selfCorrect f x then (0 : ℝ) else 1) ≤
      2 * linearTestDefect f 1 := by
  calc 𝔼 y : V, (if f (x + y) - f y = selfCorrect f x then (0 : ℝ) else 1)
      ≤ 𝔼 y : V, 𝔼 z : V, (if f (x + y) - f y = f (x + z) - f z then (0 : ℝ) else 1) :=
        expect_ne_plurality_le_expect_ne (fun y : V => f (x + y) - f y)
    _ ≤ 𝔼 y : V, 𝔼 z : V,
          ((if f ((x + y) + z) = f (x + y) + f z then (0 : ℝ) else 1) +
           (if f ((x + z) + y) = f (x + z) + f y then (0 : ℝ) else 1)) := by
        refine Finset.expect_le_expect fun y _ => Finset.expect_le_expect fun z _ => ?_
        by_cases h1 : f ((x + y) + z) = f (x + y) + f z
        · by_cases h2 : f ((x + z) + y) = f (x + z) + f y
          · have hxyz : (x + y) + z = (x + z) + y := by abel
            have heq : f (x + y) + f z = f (x + z) + f y := by rw [← h1, ← h2, hxyz]
            have hsub : f (x + y) - f y = f (x + z) - f z := by linear_combination heq
            simp [h1, h2, hsub]
          · simp only [h1, h2, ↓reduceIte, zero_add]
            split_ifs <;> norm_num
        · simp only [h1, ↓reduceIte]
          split_ifs <;> norm_num
    _ = 2 * linearTestDefect f 1 := by
        simp_rw [Finset.expect_add_distrib]
        have h1 :
            𝔼 y : V, 𝔼 z : V, (if f ((x + y) + z) = f (x + y) + f z then (0 : ℝ) else 1) =
              linearTestDefect f 1 := by
          rw [expect_add_left_shift x
            (fun u => 𝔼 z : V, (if f (u + z) = f u + f z then (0 : ℝ) else 1))]
          simp only [linearTestDefect, one_smul, one_mul]
        have h2 :
            𝔼 y : V, 𝔼 z : V, (if f ((x + z) + y) = f (x + z) + f y then (0 : ℝ) else 1) =
              linearTestDefect f 1 := by
          rw [Finset.expect_comm]
          rw [expect_add_left_shift x
            (fun u => 𝔼 y : V, (if f (u + y) = f u + f y then (0 : ℝ) else 1))]
          simp only [linearTestDefect, one_smul, one_mul]
        rw [h1, h2]
        ring

/-- When `6 * linearTestDefect f 1 < 1`, the self-corrected function `selfCorrect f` is everywhere
additive. -/
theorem selfCorrect_add [Fintype F] (f : V → F) (hδ : 6 * linearTestDefect f 1 < 1) (x₁ x₂ : V) :
    selfCorrect f (x₁ + x₂) = selfCorrect f x₁ + selfCorrect f x₂ := by
  let err (y : V) : ℝ :=
    (if f (x₁ + y) - f y = selfCorrect f x₁ then (0 : ℝ) else 1) +
    (if f (x₂ + (x₁ + y)) - f (x₁ + y) = selfCorrect f x₂ then (0 : ℝ) else 1) +
    (if f ((x₁ + x₂) + y) - f y = selfCorrect f (x₁ + x₂) then (0 : ℝ) else 1)
  have hexp : 𝔼 y : V, err y < 1 := by
    simp only [err, Finset.expect_add_distrib]
    have h1 := expect_ne_selfCorrect_le f x₁
    have h2 :
        𝔼 y : V, (if f (x₂ + (x₁ + y)) - f (x₁ + y) = selfCorrect f x₂ then (0 : ℝ) else 1) ≤
          2 * linearTestDefect f 1 := by
      rw [expect_add_left_shift x₁
        (fun u => if f (x₂ + u) - f u = selfCorrect f x₂ then (0 : ℝ) else 1)]
      exact expect_ne_selfCorrect_le f x₂
    have h3 := expect_ne_selfCorrect_le f (x₁ + x₂)
    linarith
  have hex : ∃ y : V, err y < 1 := by
    by_contra hall
    push Not at hall
    have hge : (1 : ℝ) ≤ 𝔼 y : V, err y := by
      calc (1 : ℝ) = 𝔼 _y : V, (1 : ℝ) := by simp
        _ ≤ 𝔼 y : V, err y := Finset.expect_le_expect fun y _ => hall y
    linarith
  obtain ⟨y, hy⟩ := hex
  have h1 : f (x₁ + y) - f y = selfCorrect f x₁ := by
    by_contra hne
    have hge : (1 : ℝ) ≤ err y := by
      simp only [err, hne, ↓reduceIte]
      split_ifs <;> norm_num
    linarith
  have h2 : f (x₂ + (x₁ + y)) - f (x₁ + y) = selfCorrect f x₂ := by
    by_contra hne
    have hge : (1 : ℝ) ≤ err y := by
      simp only [err, hne, ↓reduceIte]
      split_ifs <;> norm_num
    linarith
  have h3 : f ((x₁ + x₂) + y) - f y = selfCorrect f (x₁ + x₂) := by
    by_contra hne
    have hge : (1 : ℝ) ≤ err y := by
      simp only [err, hne, ↓reduceIte]
      split_ifs; norm_num
    linarith
  have hsum : x₂ + (x₁ + y) = (x₁ + x₂) + y := by abel
  rw [← h3, ← h1, ← h2, hsum]
  ring

/-- When `4 * linearTestDefect f 1 + 2 * linearTestDefect f c < 1`, `selfCorrect f` preserves
multiplication by `c`. -/
theorem selfCorrect_smul [Fintype F] (f : V → F) (c : F)
    (hδ : 4 * linearTestDefect f 1 + 2 * linearTestDefect f c < 1) (x : V) :
    selfCorrect f (c • x) = c * selfCorrect f x := by
  let err (y z : V) : ℝ :=
    (if f (x + y) - f y = selfCorrect f x then (0 : ℝ) else 1) +
    (if f (c • x + z) - f z = selfCorrect f (c • x) then (0 : ℝ) else 1) +
    (if f (c • (x + y) + z) = c * f (x + y) + f z then (0 : ℝ) else 1) +
    (if f (c • y + (c • x + z)) = c * f y + f (c • x + z) then (0 : ℝ) else 1)
  have hexp : 𝔼 y : V, 𝔼 z : V, err y z < 1 := by
    simp only [err, Finset.expect_add_distrib]
    have h1 :
        𝔼 y : V, 𝔼 _z : V, (if f (x + y) - f y = selfCorrect f x then (0 : ℝ) else 1) ≤
          2 * linearTestDefect f 1 := by
      simp only [Fintype.expect_const]
      exact expect_ne_selfCorrect_le f x
    have h2 :
        𝔼 _y : V, 𝔼 z : V, (if f (c • x + z) - f z = selfCorrect f (c • x) then (0 : ℝ) else 1) ≤
          2 * linearTestDefect f 1 := by
      simp only [Fintype.expect_const]
      exact expect_ne_selfCorrect_le f (c • x)
    have h3 :
        𝔼 y : V, 𝔼 z : V, (if f (c • (x + y) + z) = c * f (x + y) + f z then (0 : ℝ) else 1) =
          linearTestDefect f c := by
      rw [expect_add_left_shift x
        (fun u => 𝔼 z : V, (if f (c • u + z) = c * f u + f z then (0 : ℝ) else 1))]
      rfl
    have h4 :
        𝔼 y : V, 𝔼 z : V,
          (if f (c • y + (c • x + z)) = c * f y + f (c • x + z) then (0 : ℝ) else 1) =
          linearTestDefect f c := by
      have hinner (y : V) :
          𝔼 z : V, (if f (c • y + (c • x + z)) = c * f y + f (c • x + z) then (0 : ℝ) else 1) =
            𝔼 w : V, (if f (c • y + w) = c * f y + f w then (0 : ℝ) else 1) :=
        expect_add_left_shift (c • x) (fun w => if f (c • y + w) = c * f y + f w then 0 else 1)
      simp_rw [hinner]
      rfl
    linarith
  have hex : ∃ y : V, ∃ z : V, err y z < 1 := by
    by_contra hall
    push Not at hall
    have hge : (1 : ℝ) ≤ 𝔼 y : V, 𝔼 z : V, err y z := by
      calc (1 : ℝ) = 𝔼 _y : V, 𝔼 _z : V, (1 : ℝ) := by simp
        _ ≤ 𝔼 y : V, 𝔼 z : V, err y z :=
          Finset.expect_le_expect fun y _ => Finset.expect_le_expect fun z _ => hall y z
    linarith
  obtain ⟨y, z, hyz⟩ := hex
  have h1 : f (x + y) - f y = selfCorrect f x := by
    by_contra hne
    have hge : (1 : ℝ) ≤ err y z := by
      simp only [err, hne, ↓reduceIte]
      split_ifs <;> norm_num
    linarith
  have h2 : f (c • x + z) - f z = selfCorrect f (c • x) := by
    by_contra hne
    have hge : (1 : ℝ) ≤ err y z := by
      simp only [err, hne, ↓reduceIte]
      split_ifs <;> norm_num
    linarith
  have h3 : f (c • (x + y) + z) = c * f (x + y) + f z := by
    by_contra hne
    have hge : (1 : ℝ) ≤ err y z := by
      simp only [err, hne, ↓reduceIte]
      split_ifs <;> norm_num
    linarith
  have h4 : f (c • y + (c • x + z)) = c * f y + f (c • x + z) := by
    by_contra hne
    have hge : (1 : ℝ) ≤ err y z := by
      simp only [err, hne, ↓reduceIte]
      split_ifs; norm_num
    linarith
  have hvec : c • (x + y) + z = c • y + (c • x + z) := by
    rw [smul_add]
    abel
  have hcomb : c * f (x + y) + f z = c * f y + f (c • x + z) := by
    rw [← h3, ← h4, hvec]
  rw [← h1, ← h2]
  linear_combination -hcomb

/-- Quantitative agreement bound between `f` and its plurality self-correction `selfCorrect f`. -/
theorem mul_disagree_selfCorrect_le [Fintype F] (f : V → F) :
    (1 - 2 * linearTestDefect f 1) *
        (𝔼 x : V, if f x = selfCorrect f x then (0 : ℝ) else 1) ≤
      linearTestDefect f 1 := by
  have hpoint (x : V) :
      (1 - 2 * linearTestDefect f 1) * (if f x = selfCorrect f x then (0 : ℝ) else 1) ≤
        𝔼 y : V, (if f (x + y) = f x + f y then (0 : ℝ) else 1) := by
    by_cases hfx : f x = selfCorrect f x
    · simp only [hfx, ↓reduceIte, mul_zero]
      refine Finset.expect_nonneg fun y _ => ?_
      split_ifs <;> norm_num
    · simp only [hfx, ↓reduceIte, mul_one]
      have hsc := expect_ne_selfCorrect_le f x
      have hdisj (y : V) :
          (1 : ℝ) ≤ (if f (x + y) - f y = selfCorrect f x then (0 : ℝ) else 1) +
            (if f (x + y) = f x + f y then (0 : ℝ) else 1) := by
        by_cases h1 : f (x + y) - f y = selfCorrect f x
        · by_cases h2 : f (x + y) = f x + f y
          · exfalso
            apply hfx
            rw [← h1, h2, add_sub_cancel_right]
          · simp [h1, h2]
        · simp only [h1, ↓reduceIte]
          split_ifs <;> norm_num
      have hsum :
          (1 : ℝ) ≤ 𝔼 y : V, (if f (x + y) - f y = selfCorrect f x then (0 : ℝ) else 1) +
            𝔼 y : V, (if f (x + y) = f x + f y then (0 : ℝ) else 1) := by
        calc (1 : ℝ) = 𝔼 _y : V, (1 : ℝ) := by simp
          _ ≤ 𝔼 y : V, ((if f (x + y) - f y = selfCorrect f x then (0 : ℝ) else 1) +
                (if f (x + y) = f x + f y then (0 : ℝ) else 1)) :=
              Finset.expect_le_expect fun y _ => hdisj y
          _ = _ := Finset.expect_add_distrib ..
      linarith
  calc (1 - 2 * linearTestDefect f 1) *
          (𝔼 x : V, if f x = selfCorrect f x then (0 : ℝ) else 1)
      = 𝔼 x : V, ((1 - 2 * linearTestDefect f 1) *
          (if f x = selfCorrect f x then (0 : ℝ) else 1)) := by
        rw [Finset.mul_expect]
    _ ≤ 𝔼 x : V, 𝔼 y : V, (if f (x + y) = f x + f y then (0 : ℝ) else 1) :=
        Finset.expect_le_expect fun x _ => hpoint x
    _ = linearTestDefect f 1 := by
        simp only [linearTestDefect, one_smul, one_mul]

/-- **Finite-field BLR linearity soundness**: if `f : V → F` fails the linear-combination test
`f (c • u + v) = c * f u + f v` with probability at most `δ < 1 / 6` for every `c : F`, then
there exists an exact `F`-linear functional `g : V →ₗ[F] F` disagreeing with `f` on at most a
`δ / (1 - 2 * δ)` fraction of `V`. -/
theorem exists_linearMap_of_linearTest_defect [Finite F] (f : V → F) {δ : ℝ}
    (hδ : ∀ c : F, linearTestDefect f c ≤ δ) (hδlt : δ < 1 / 6) :
    ∃ g : V →ₗ[F] F,
      𝔼 x : V, (if f x = g x then (0 : ℝ) else 1) ≤ δ / (1 - 2 * δ) := by
  have : Fintype F := Fintype.ofFinite _
  have h1 : linearTestDefect f 1 ≤ δ := hδ 1
  have hpos : 0 < 1 - 2 * δ := by linarith
  let g : V →ₗ[F] F :=
    { toFun := selfCorrect f
      map_add' := selfCorrect_add f (by linarith)
      map_smul' := fun c x => selfCorrect_smul f c (by linarith [hδ c]) x }
  refine ⟨g, ?_⟩
  have hmul := mul_disagree_selfCorrect_le f
  have hnonneg : 0 ≤ 𝔼 x : V, (if f x = g x then (0 : ℝ) else 1) := by
    refine Finset.expect_nonneg fun x _ => ?_
    split_ifs <;> norm_num
  have hstep : (1 - 2 * δ) * (𝔼 x : V, if f x = g x then (0 : ℝ) else 1) ≤ δ := by
    calc (1 - 2 * δ) * (𝔼 x : V, if f x = g x then (0 : ℝ) else 1)
        ≤ (1 - 2 * linearTestDefect f 1) *
            (𝔼 x : V, if f x = selfCorrect f x then (0 : ℝ) else 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hnonneg
      _ ≤ linearTestDefect f 1 := hmul
      _ ≤ δ := h1
  exact (le_div_iff₀ hpos).mpr (by linarith)

end FiniteFieldBLR

/-! ### Subspace containment identities and pair orbit dominance -/

section SubspaceSampling

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Density of linearly independent pairs `(u, v) ∈ F_q^m × F_q^m`. -/
@[expose] noncomputable def indepPairDensity (q m : ℕ) : ℝ :=
  (((q ^ m : ℝ) - 1) * ((q ^ m : ℝ) - q)) / ((q ^ m : ℝ) ^ 2)

theorem indepPairDensity_pos {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    0 < indepPairDensity q m := by
  unfold indepPairDensity
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqm1 : (q : ℝ) < (q : ℝ) ^ m := by
    have : q ^ 1 < q ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    simpa using (Nat.cast_lt (α := ℝ)).mpr this
  have h1 : (1 : ℝ) < (q : ℝ) ^ m := by linarith
  have hnum : 0 < ((q : ℝ) ^ m - 1) * ((q : ℝ) ^ m - q) :=
    mul_pos (by linarith) (by linarith)
  have hden : 0 < ((q : ℝ) ^ m) ^ 2 := by positivity
  exact div_pos hnum hden

theorem indepPairDensity_le_one {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    indepPairDensity q m ≤ 1 := by
  unfold indepPairDensity
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqm : (q : ℝ) ≤ (q : ℝ) ^ m := by
    have : q ^ 1 ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using (Nat.cast_le (α := ℝ)).mpr this
  have hden : 0 < ((q : ℝ) ^ m) ^ 2 := by positivity
  rw [div_le_one hden]
  nlinarith

/-- Universally for `q ≥ 2` and `m ≥ 2`, at least `3 / 8` of pairs in `F_q^m × F_q^m` are linearly
independent. -/
theorem three_eighths_le_indepPairDensity {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    (3 : ℝ) / 8 ≤ indepPairDensity q m := by
  unfold indepPairDensity
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ m := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) hm
  have hqm1 : (2 : ℝ) * q ≤ (q : ℝ) ^ m := by nlinarith
  have hqm4 : (4 : ℝ) ≤ (q : ℝ) ^ m := by nlinarith
  have hden : 0 < ((q : ℝ) ^ m) ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num) hden]
  have h1 : (3 : ℝ) / 4 * (q : ℝ) ^ m ≤ (q : ℝ) ^ m - 1 := by linarith
  have h2 : (1 : ℝ) / 2 * (q : ℝ) ^ m ≤ (q : ℝ) ^ m - q := by linarith
  nlinarith

/-- Exact containment identity for `1`-dimensional subspaces: if `finrank F U = 1` and
`1 ≤ k ≤ finrank F V`, then the number `c₁` of `k`-subspaces containing `U` satisfies
`c₁ * (q^n - 1) = N_k * (q^k - 1)`. -/
theorem card_grassmannVertex_containing_one_mul [Fintype F] [Finite V] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank F V)
    (U : Submodule F V) (hU : Module.finrank F U = 1) :
    Nat.card {L : GrassmannVertex F V k // U ≤ L.subspace} *
        ((Fintype.card F) ^ Module.finrank F V - 1) =
      Fintype.card (GrassmannVertex F V k) * ((Fintype.card F) ^ k - 1) := by
  have : FiniteDimensional F V := Module.Finite.of_finite
  have : Finite (V ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
  set q := Fintype.card F
  set n := Module.finrank F V with hn_def
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqdim : Module.finrank F (V ⧸ U) = n - 1 := by
    have h := Submodule.finrank_quotient_add_finrank U
    rw [hU] at h
    omega
  rw [card_grassmannVertex_containing U hU hk1, Nat.card_eq_fintype_card]
  have hmulQ := card_grassmannVertex_mul (F := F) (V := V ⧸ U) (k := k - 1) (by omega)
  rw [hqdim] at hmulQ
  have hmulV := card_grassmannVertex_mul (F := F) (V := V) (k := k) hkn
  rw [← hn_def] at hmulV
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hmulQ ⊢
  have hprod_shift (a : ℕ) :
      ∏ i : Fin (r + 1), (q ^ (a + 1) - q ^ i.val) =
        (q ^ (a + 1) - 1) * (q ^ r * ∏ i : Fin r, (q ^ a - q ^ i.val)) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    congr 1
    have hterm (i : Fin r) : q ^ (a + 1) - q ^ (i.val + 1) = q * (q ^ a - q ^ i.val) := by
      rw [pow_succ' q a, pow_succ' q i.val, ← Nat.mul_sub_left_distrib]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < q ^ r * ∏ i : Fin r, (q ^ r - q ^ i.val) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (prod_pow_sub_pow_pos hq2 r)
  have hpos' : 0 < q ^ (r + 1) - 1 := by
    have : 1 < q ^ (r + 1) := one_lt_pow₀ (by omega) (Nat.succ_ne_zero r)
    omega
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpos' hpos)
  rw [hm] at hmulQ hmulV ⊢
  simp only [Nat.add_sub_cancel] at hmulQ
  change Fintype.card (GrassmannVertex F (V ⧸ U) r) * ∏ i : Fin r, (q ^ r - q ^ i.val) =
      ∏ i : Fin r, (q ^ m - q ^ i.val) at hmulQ
  change Fintype.card (GrassmannVertex F V (r + 1)) * ∏ i : Fin (r + 1), (q ^ (r + 1) - q ^ i.val) =
      ∏ i : Fin (r + 1), (q ^ (m + 1) - q ^ i.val) at hmulV
  have h1 := hprod_shift r
  have h2 := hprod_shift m
  calc Fintype.card (GrassmannVertex F (V ⧸ U) r) * (q ^ (m + 1) - 1) *
          ((q ^ (r + 1) - 1) * (q ^ r * ∏ i : Fin r, (q ^ r - q ^ i.val)))
      = (Fintype.card (GrassmannVertex F (V ⧸ U) r) * ∏ i : Fin r, (q ^ r - q ^ i.val)) *
          ((q ^ (m + 1) - 1) * (q ^ r * (q ^ (r + 1) - 1))) := by ring
    _ = (∏ i : Fin r, (q ^ m - q ^ i.val)) *
          ((q ^ (m + 1) - 1) * (q ^ r * (q ^ (r + 1) - 1))) := by rw [hmulQ]
    _ = ((q ^ (m + 1) - 1) * (q ^ r * ∏ i : Fin r, (q ^ m - q ^ i.val))) *
          (q ^ (r + 1) - 1) := by ring
    _ = (∏ i : Fin (r + 1), (q ^ (m + 1) - q ^ i.val)) * (q ^ (r + 1) - 1) := by rw [← h2]
    _ = (Fintype.card (GrassmannVertex F V (r + 1)) *
          ∏ i : Fin (r + 1), (q ^ (r + 1) - q ^ i.val)) * (q ^ (r + 1) - 1) := by rw [← hmulV]
    _ = Fintype.card (GrassmannVertex F V (r + 1)) * (q ^ (r + 1) - 1) *
          ((q ^ (r + 1) - 1) * (q ^ r * ∏ i : Fin r, (q ^ r - q ^ i.val))) := by
        rw [h1]; ring

/-- Exact containment identity for `2`-dimensional subspaces: if `finrank F U = 2` and
`2 ≤ k ≤ finrank F V`, then the number `c₂` of `k`-subspaces containing `U` satisfies
`c₂ * ((q^n - 1) * (q^n - q)) = N_k * ((q^k - 1) * (q^k - q))`. -/
theorem card_grassmannVertex_containing_two_mul [Fintype F] [Finite V] {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Module.finrank F V)
    (U : Submodule F V) (hU : Module.finrank F U = 2) :
    Nat.card {L : GrassmannVertex F V k // U ≤ L.subspace} *
        (((Fintype.card F) ^ Module.finrank F V - 1) *
          ((Fintype.card F) ^ Module.finrank F V - Fintype.card F)) =
      Fintype.card (GrassmannVertex F V k) *
        (((Fintype.card F) ^ k - 1) * ((Fintype.card F) ^ k - Fintype.card F)) := by
  have : FiniteDimensional F V := Module.Finite.of_finite
  set q := Fintype.card F
  set n := Module.finrank F V
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨W₁⟩ := nonempty_grassmannVertex_of_le (F := F) (V := U) (k := 1) (by omega)
  let U₁ : Submodule F V := W₁.subspace.map U.subtype
  have hU₁dim : Module.finrank F U₁ = 1 := by
    rw [Submodule.finrank_map_subtype_eq, W₁.finrank_eq]
  have hU₁le : U₁ ≤ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have : Finite (V ⧸ U₁) := Finite.of_surjective _ U₁.mkQ_surjective
  have hq1dim : Module.finrank F (V ⧸ U₁) = n - 1 := by
    have h := Submodule.finrank_quotient_add_finrank U₁
    rw [hU₁dim] at h
    omega
  let U₂ : Submodule F (V ⧸ U₁) := U.map U₁.mkQ
  have hU₂dim : Module.finrank F U₂ = 1 := by
    let f : U →ₗ[F] V ⧸ U₁ := U₁.mkQ.domRestrict U
    have hrange : LinearMap.range f = U₂ := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, f, U₂, LinearMap.domRestrict_apply,
        Subtype.exists]
      exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩⟩
    have hker_map : (LinearMap.ker f).map U.subtype = U₁ := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.domRestrict_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨y, _, hyU, hyx⟩ => hyx ▸ hyU, fun hxU => ⟨x, hU₁le hxU, hxU, rfl⟩⟩
    have hker : Module.finrank F (LinearMap.ker f) = 1 := by
      have hsub := Submodule.finrank_map_subtype_eq U (LinearMap.ker f)
      rw [hker_map, hU₁dim] at hsub
      exact hsub.symm
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hker, hU] at hrn
    omega
  let iso := grassmannLinkIso U₁ hU₁dim (by omega : 1 ≤ k)
  let eLink : {L : GrassmannVertex F V k // U ≤ L.subspace} ≃
      {W : GrassmannVertex F (V ⧸ U₁) (k - 1) // U₂ ≤ W.subspace} :=
    { toFun := fun ⟨L, hUL⟩ =>
        ⟨iso ⟨L, hU₁le.trans hUL⟩, by
          rw [grassmannLinkIso_subspace]
          exact Submodule.map_mono hUL⟩
      invFun := fun ⟨W, hU₂W⟩ =>
        ⟨(iso.symm W).1, by
          intro x hx
          rw [grassmannLinkIso_symm_subspace]
          exact hU₂W ⟨x, hx, rfl⟩⟩
      left_inv := fun ⟨L, hUL⟩ => by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (iso.symm_apply_apply ⟨L, hU₁le.trans hUL⟩)
      right_inv := fun ⟨W, hU₂W⟩ => by
        dsimp only
        exact Subtype.ext (iso.apply_symm_apply W) }
  have hcard1 := card_grassmannVertex_containing_one_mul (F := F) (V := V) (k := k)
    (by omega) hkn U₁ hU₁dim
  rw [card_grassmannVertex_containing U₁ hU₁dim (by omega), Nat.card_eq_fintype_card] at hcard1
  have hcard2 := card_grassmannVertex_containing_one_mul (F := F) (V := V ⧸ U₁) (k := k - 1)
    (by omega) (by omega) U₂ hU₂dim
  rw [hq1dim] at hcard2
  rw [Nat.card_congr eLink]
  have hsubQ (a : ℕ) (ha : 1 ≤ a) : q ^ a - q = q * (q ^ (a - 1) - 1) := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ', Nat.mul_sub_left_distrib, mul_one]
  rw [hsubQ n (by omega), hsubQ k (by omega)]
  calc Nat.card {W : GrassmannVertex F (V ⧸ U₁) (k - 1) // U₂ ≤ W.subspace} *
          ((q ^ n - 1) * (q * (q ^ (n - 1) - 1)))
      = (Nat.card {W : GrassmannVertex F (V ⧸ U₁) (k - 1) // U₂ ≤ W.subspace} *
          (q ^ (n - 1) - 1)) * (q * (q ^ n - 1)) := by ring
    _ = (Fintype.card (GrassmannVertex F (V ⧸ U₁) (k - 1)) * (q ^ (k - 1) - 1)) *
          (q * (q ^ n - 1)) := by rw [hcard2]
    _ = (Fintype.card (GrassmannVertex F (V ⧸ U₁) (k - 1)) * (q ^ n - 1)) *
          (q * (q ^ (k - 1) - 1)) := by ring
    _ = (Fintype.card (GrassmannVertex F V k) * (q ^ k - 1)) *
          (q * (q ^ (k - 1) - 1)) := by rw [hcard1]
    _ = Fintype.card (GrassmannVertex F V k) *
          ((q ^ k - 1) * (q * (q ^ (k - 1) - 1))) := by ring

/-- **Single-vector marginal bound**: for `1 ≤ k ≤ n` and any nonnegative function `ψ : V → ℝ`
vanishing at `0`, sampling a random `k`-subspace `L` and a uniform vector `v ∈ L` has expectation
at most the ambient uniform expectation on `V`. -/
theorem expect_subspace_le_expect_of_zero [Finite F] [Fintype V] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank F V) (ψ : V → ℝ)
    (h0 : ψ 0 = 0) (hnonneg : ∀ v, 0 ≤ ψ v) :
    𝔼 L : GrassmannVertex F V k,
        (letI : Fintype L.subspace := Fintype.ofFinite _; 𝔼 v : L.subspace, ψ v.1) ≤
      𝔼 v : V, ψ v := by
  classical
  have : Fintype F := Fintype.ofFinite _
  have : FiniteDimensional F V := Module.Finite.of_finite
  set q := Fintype.card F
  set n := Module.finrank F V
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hNk_pos : 0 < Fintype.card (GrassmannVertex F V k) :=
    Fintype.card_pos_iff.mpr (nonempty_grassmannVertex_of_le hkn)
  have hcardV : Fintype.card V = q ^ n := Module.card_eq_pow_finrank (K := F) (V := V)
  have hsumL :
      ∑ L : GrassmannVertex F V k,
        (letI : Fintype L.subspace := Fintype.ofFinite _; 𝔼 v : L.subspace, ψ v.1) =
        (∑ v : V, (Nat.card {L : GrassmannVertex F V k // v ∈ L.subspace} : ℝ) * ψ v) /
          (q ^ k : ℝ) := by
    have hinner (L : GrassmannVertex F V k) :
        (letI : Fintype L.subspace := Fintype.ofFinite _; 𝔼 v : L.subspace, ψ v.1) =
          (∑ v : V, if v ∈ L.subspace then ψ v else 0) / (q ^ k : ℝ) := by
      let _ : Fintype L.subspace := Fintype.ofFinite _
      rw [Fintype.expect_eq_sum_div_card]
      have hcardL : (Fintype.card L.subspace : ℝ) = (q ^ k : ℝ) := by
        rw [← Nat.card_eq_fintype_card, L.card_subspace]
        push_cast
        rfl
      rw [hcardL]
      congr 1
      have hsub :
          ∑ v : L.subspace, ψ v.1 =
            ∑ v ∈ Finset.univ.filter (fun v : V => v ∈ L.subspace), ψ v :=
        Finset.sum_bij (fun v _ => v.1) (fun v _ => by simp [v.2])
          (fun _ _ _ _ h => Subtype.ext h)
          (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsub, Finset.sum_filter]
    simp_rw [hinner, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Fintype.expect_eq_sum_div_card, hsumL, div_div, Fintype.expect_eq_sum_div_card, hcardV]
  push_cast
  have hden1 : (0 : ℝ) < (q ^ k : ℝ) * Fintype.card (GrassmannVertex F V k) := by positivity
  have hden2 : (0 : ℝ) < (q ^ n : ℝ) := by positivity
  rw [div_le_div_iff₀ hden1 hden2, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hv : v = 0
  · simp [hv, h0]
  · have hspan : Module.finrank F (Submodule.span F {v}) = 1 := finrank_span_singleton hv
    have heqSub : {L : GrassmannVertex F V k // v ∈ L.subspace} ≃
        {L : GrassmannVertex F V k // Submodule.span F {v} ≤ L.subspace} :=
      Equiv.subtypeEquivRight fun L => (Submodule.span_le.trans Set.singleton_subset_iff).symm
    have hmulNat := card_grassmannVertex_containing_one_mul hk1 hkn (Submodule.span F {v}) hspan
    rw [← Nat.card_congr heqSub] at hmulNat
    have hmulR :
        (Nat.card {L : GrassmannVertex F V k // v ∈ L.subspace} : ℝ) * ((q ^ n : ℝ) - 1) =
          (Fintype.card (GrassmannVertex F V k) : ℝ) * ((q ^ k : ℝ) - 1) := by
      have h1 : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
      have h2 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
      have hcast := congrArg (Nat.cast (R := ℝ)) hmulNat
      change ((Nat.card {L : GrassmannVertex F V k // v ∈ L.subspace} * (q ^ n - 1) : ℕ) : ℝ) =
        ((Fintype.card (GrassmannVertex F V k) * (q ^ k - 1) : ℕ) : ℝ) at hcast
      push_cast [h1, h2] at hcast
      exact hcast
    have hqn1 : (0 : ℝ) < (q ^ n : ℝ) - 1 := by
      have : 1 < q ^ n := one_lt_pow₀ (by omega) (by omega)
      have : (1 : ℝ) < (q ^ n : ℝ) := by exact_mod_cast this
      linarith
    have hcoeff :
        (Nat.card {L : GrassmannVertex F V k // v ∈ L.subspace} : ℝ) * (q ^ n : ℝ) ≤
          (q ^ k : ℝ) * (Fintype.card (GrassmannVertex F V k) : ℝ) := by
      have hqkn : (q ^ k : ℝ) ≤ (q ^ n : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) hkn
      nlinarith
    calc (Nat.card {L : GrassmannVertex F V k // v ∈ L.subspace} : ℝ) * ψ v * (q ^ n : ℝ)
        = ((Nat.card {L : GrassmannVertex F V k // v ∈ L.subspace} : ℝ) * (q ^ n : ℝ)) * ψ v := by
          ring
      _ ≤ ((q ^ k : ℝ) * (Fintype.card (GrassmannVertex F V k) : ℝ)) * ψ v :=
          mul_le_mul_of_nonneg_right hcoeff (hnonneg v)
      _ = ψ v * ((q ^ k : ℝ) * (Fintype.card (GrassmannVertex F V k) : ℝ)) := by ring

/-- **Pair orbit dominance**: for `2 ≤ k ≤ n` and any nonnegative function `φ : V × V → ℝ`,
sampling `(u, v)` uniformly inside a uniformly random `k`-subspace `L` dominates the uniform
expectation on `V × V` up to the explicit independent-pair density ratio
`indepPairDensity q k / indepPairDensity q n`. -/
theorem expect_prod_le_of_subspace_expect [Fintype F] [Fintype V] {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Module.finrank F V) (φ : V × V → ℝ)
    (hnonneg : ∀ p, 0 ≤ φ p) :
    (indepPairDensity (Fintype.card F) k / indepPairDensity (Fintype.card F) (Module.finrank F V)) *
        (𝔼 p : V × V, φ p) ≤
      𝔼 L : GrassmannVertex F V k,
        (letI : Fintype L.subspace := Fintype.ofFinite _;
         𝔼 u : L.subspace, 𝔼 v : L.subspace, φ (u.1, v.1)) := by
  classical
  have : FiniteDimensional F V := Module.Finite.of_finite
  set q := Fintype.card F
  set n := Module.finrank F V
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hNk_pos : 0 < Fintype.card (GrassmannVertex F V k) :=
    Fintype.card_pos_iff.mpr (nonempty_grassmannVertex_of_le hkn)
  have hcardV : Fintype.card V = q ^ n := Module.card_eq_pow_finrank (K := F) (V := V)
  have hsumL :
      ∑ L : GrassmannVertex F V k,
        (letI : Fintype L.subspace := Fintype.ofFinite _;
         𝔼 u : L.subspace, 𝔼 v : L.subspace, φ (u.1, v.1)) =
        (∑ p : V × V,
          (Nat.card {L : GrassmannVertex F V k // p.1 ∈ L.subspace ∧ p.2 ∈ L.subspace} : ℝ) *
            φ p) / ((q ^ k : ℝ) ^ 2) := by
    have hinner (L : GrassmannVertex F V k) :
        (letI : Fintype L.subspace := Fintype.ofFinite _;
          𝔼 u : L.subspace, 𝔼 v : L.subspace, φ (u.1, v.1)) =
          (∑ p : V × V, if p.1 ∈ L.subspace ∧ p.2 ∈ L.subspace then φ p else 0) /
            ((q ^ k : ℝ) ^ 2) := by
      let _ : Fintype L.subspace := Fintype.ofFinite _
      have hcardL : (Fintype.card L.subspace : ℝ) = (q ^ k : ℝ) := by
        rw [← Nat.card_eq_fintype_card, L.card_subspace]
        push_cast
        rfl
      simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div, hcardL, ← sq]
      congr 1
      rw [← Fintype.sum_prod_type (f := fun p : L.subspace × L.subspace => φ (p.1.1, p.2.1))]
      have hsub :
          ∑ p : L.subspace × L.subspace, φ (p.1.1, p.2.1) =
            ∑ p ∈ Finset.univ.filter (fun p : V × V => p.1 ∈ L.subspace ∧ p.2 ∈ L.subspace),
              φ p := by
        refine Finset.sum_bij (fun p _ => (p.1.1, p.2.1)) (fun p _ => by simp [p.1.2, p.2.2])
          (fun p₁ _ p₂ _ h => by
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            exact Prod.ext (Subtype.ext h1) (Subtype.ext h2))
          (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩), Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsub, Finset.sum_filter]
    simp_rw [hinner, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have horbit (p : V × V) :
      (((q ^ k : ℝ) - 1) * ((q ^ k : ℝ) - q)) * (Fintype.card (GrassmannVertex F V k) : ℝ) ≤
        (((q ^ n : ℝ) - 1) * ((q ^ n : ℝ) - q)) *
          (Nat.card {L : GrassmannVertex F V k // p.1 ∈ L.subspace ∧ p.2 ∈ L.subspace} : ℝ) := by
    let U : Submodule F V := Submodule.span F {p.1} ⊔ Submodule.span F {p.2}
    have heqSub : {L : GrassmannVertex F V k // p.1 ∈ L.subspace ∧ p.2 ∈ L.subspace} ≃
        {L : GrassmannVertex F V k // U ≤ L.subspace} :=
      Equiv.subtypeEquivRight fun L => by
        simp only [U, sup_le_iff, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    rw [Nat.card_congr heqSub]
    have hUle : Module.finrank F U ≤ 2 := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span F {p.1}) (Submodule.span F {p.2})
      have h1 : Module.finrank F (Submodule.span F {p.1}) ≤ 1 := by
        by_cases h : p.1 = 0
        · rw [h, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
        · rw [finrank_span_singleton h]
      have h2 : Module.finrank F (Submodule.span F {p.2}) ≤ 1 := by
        by_cases h : p.2 = 0
        · rw [h, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
        · rw [finrank_span_singleton h]
      change Module.finrank F ↥(Submodule.span F {p.1} ⊔ Submodule.span F {p.2}) ≤ 2
      omega
    have hqkn : (q ^ k : ℝ) ≤ (q ^ n : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) hkn
    have hqkq : (q : ℝ) < (q ^ k : ℝ) := by
      have : q ^ 1 < q ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
      simpa using (Nat.cast_lt (α := ℝ)).mpr this
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    have hNk_nn : (0 : ℝ) ≤ Fintype.card (GrassmannVertex F V k) := Nat.cast_nonneg _
    rcases Nat.le_iff_lt_or_eq.mp hUle with hlt2 | hdim2
    · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt2) with hlt1 | hdim1
      · have hUbot : U = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        have hcard0 : Nat.card {L : GrassmannVertex F V k // U ≤ L.subspace} =
            Fintype.card (GrassmannVertex F V k) := by
          rw [hUbot, Nat.card_eq_fintype_card]
          exact Fintype.card_congr
            { toFun := Subtype.val
              invFun := fun L => ⟨L, bot_le⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hcard0]
        have hprod_le : ((q ^ k : ℝ) - 1) * ((q ^ k : ℝ) - q) ≤
            ((q ^ n : ℝ) - 1) * ((q ^ n : ℝ) - q) := by nlinarith
        exact mul_le_mul_of_nonneg_right hprod_le hNk_nn
      · have hmul1 := card_grassmannVertex_containing_one_mul (by omega) hkn U hdim1
        have hmul1R :
            (Nat.card {L : GrassmannVertex F V k // U ≤ L.subspace} : ℝ) * ((q ^ n : ℝ) - 1) =
              (Fintype.card (GrassmannVertex F V k) : ℝ) * ((q ^ k : ℝ) - 1) := by
          have h1 : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
          have h2 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
          have hcast := congrArg (Nat.cast (R := ℝ)) hmul1
          change ((Nat.card {L : GrassmannVertex F V k // U ≤ L.subspace} * (q ^ n - 1) : ℕ) : ℝ) =
            ((Fintype.card (GrassmannVertex F V k) * (q ^ k - 1) : ℕ) : ℝ) at hcast
          push_cast [h1, h2] at hcast
          exact hcast
        have hstep : ((q ^ k : ℝ) - 1) * (Fintype.card (GrassmannVertex F V k) : ℝ) =
            ((q ^ n : ℝ) - 1) * (Nat.card {L : GrassmannVertex F V k // U ≤ L.subspace} : ℝ) := by
          linarith
        have hnonneg1 :
            0 ≤ ((q ^ n : ℝ) - 1) *
              (Nat.card {L : GrassmannVertex F V k // U ≤ L.subspace} : ℝ) := by
          have h1 : (0 : ℝ) ≤ (q ^ n : ℝ) - 1 := by linarith
          exact mul_nonneg h1 (Nat.cast_nonneg _)
        calc (((q ^ k : ℝ) - 1) * ((q ^ k : ℝ) - q)) * (Fintype.card (GrassmannVertex F V k) : ℝ)
            = (((q ^ k : ℝ) - 1) * (Fintype.card (GrassmannVertex F V k) : ℝ)) *
                ((q ^ k : ℝ) - q) := by ring
          _ = (((q ^ n : ℝ) - 1) *
                (Nat.card {L : GrassmannVertex F V k // U ≤ L.subspace} : ℝ)) *
                ((q ^ k : ℝ) - q) := by rw [hstep]
          _ ≤ (((q ^ n : ℝ) - 1) *
                (Nat.card {L : GrassmannVertex F V k // U ≤ L.subspace} : ℝ)) *
                ((q ^ n : ℝ) - q) :=
              mul_le_mul_of_nonneg_left (by linarith) hnonneg1
          _ = (((q ^ n : ℝ) - 1) * ((q ^ n : ℝ) - q)) *
                (Nat.card {L : GrassmannVertex F V k // U ≤ L.subspace} : ℝ) := by ring
    · have hmul2 := card_grassmannVertex_containing_two_mul hk2 hkn U hdim2
      have hmul2R :
          (Nat.card {L : GrassmannVertex F V k // U ≤ L.subspace} : ℝ) *
              (((q ^ n : ℝ) - 1) * ((q ^ n : ℝ) - q)) =
            (Fintype.card (GrassmannVertex F V k) : ℝ) *
              (((q ^ k : ℝ) - 1) * ((q ^ k : ℝ) - q)) := by
        have h1 : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
        have h2 : q ≤ q ^ n := by
          simpa using Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 1 ≤ n)
        have h3 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
        have h4 : q ≤ q ^ k := by
          simpa using Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 1 ≤ k)
        have hcast := congrArg (Nat.cast (R := ℝ)) hmul2
        change ((Nat.card {L : GrassmannVertex F V k // U ≤ L.subspace} *
            ((q ^ n - 1) * (q ^ n - q)) : ℕ) : ℝ) =
          ((Fintype.card (GrassmannVertex F V k) *
            ((q ^ k - 1) * (q ^ k - q)) : ℕ) : ℝ) at hcast
        push_cast [h1, h2, h3, h4] at hcast
        exact hcast
      linarith
  rw [Fintype.expect_eq_sum_div_card (f := φ),
    Fintype.expect_eq_sum_div_card (f := fun L : GrassmannVertex F V k =>
      letI : Fintype L.subspace := Fintype.ofFinite _;
      𝔼 u : L.subspace, 𝔼 v : L.subspace, φ (u.1, v.1)),
    hsumL, div_div, Fintype.card_prod, hcardV]
  push_cast
  rw [← sq]
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hqn1 : (0 : ℝ) < (q ^ n : ℝ) - 1 := by
    have : 1 < q ^ n := one_lt_pow₀ (by omega) (by omega)
    have : (1 : ℝ) < (q ^ n : ℝ) := by exact_mod_cast this
    linarith
  have hqnq : (0 : ℝ) < (q ^ n : ℝ) - q := by
    have : q ^ 1 < q ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
    have : (q : ℝ) < (q ^ n : ℝ) := by simpa using (Nat.cast_lt (α := ℝ)).mpr this
    linarith
  have hnum_den :
      indepPairDensity q k / indepPairDensity q n / ((q ^ n : ℝ) ^ 2) =
        (((q ^ k : ℝ) - 1) * ((q ^ k : ℝ) - q)) /
          ((((q ^ n : ℝ) - 1) * ((q ^ n : ℝ) - q)) * ((q ^ k : ℝ) ^ 2)) := by
    unfold indepPairDensity
    have h1 : ((q ^ k : ℝ) ^ 2) ≠ 0 := by positivity
    have h2 : ((q ^ n : ℝ) ^ 2) ≠ 0 := by positivity
    have h3 : ((q ^ n : ℝ) - 1) * ((q ^ n : ℝ) - q) ≠ 0 := ne_of_gt (mul_pos hqn1 hqnq)
    field_simp
  have hlhs :
      indepPairDensity q k / indepPairDensity q n * ((∑ p : V × V, φ p) / ((q ^ n : ℝ) ^ 2)) =
        ((((q ^ k : ℝ) - 1) * ((q ^ k : ℝ) - q)) * ∑ p : V × V, φ p) /
          ((((q ^ n : ℝ) - 1) * ((q ^ n : ℝ) - q)) * ((q ^ k : ℝ) ^ 2)) := by
    rw [mul_div_assoc', mul_comm (indepPairDensity q k / indepPairDensity q n),
      mul_div_assoc, hnum_den]
    ring
  rw [hlhs]
  have hdenA : (0 : ℝ) < (((q ^ n : ℝ) - 1) * ((q ^ n : ℝ) - q)) * ((q ^ k : ℝ) ^ 2) := by
    positivity
  have hdenB : (0 : ℝ) < ((q ^ k : ℝ) ^ 2) * (Fintype.card (GrassmannVertex F V k) : ℝ) := by
    positivity
  rw [div_le_div_iff₀ hdenA hdenB]
  have hsum_le :
      (((q ^ k : ℝ) - 1) * ((q ^ k : ℝ) - q)) * (Fintype.card (GrassmannVertex F V k) : ℝ) *
          ∑ p : V × V, φ p ≤
        (((q ^ n : ℝ) - 1) * ((q ^ n : ℝ) - q)) *
          ∑ p : V × V,
            (Nat.card {L : GrassmannVertex F V k // p.1 ∈ L.subspace ∧ p.2 ∈ L.subspace} : ℝ) *
              φ p := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have h := mul_le_mul_of_nonneg_right (horbit p) (hnonneg p)
    linarith
  have hqk2 : (0 : ℝ) ≤ (q ^ k : ℝ) ^ 2 := by positivity
  nlinarith

end SubspaceSampling

/-! ### Arc-transitive graph Poincaré / plurality-disagreement bound -/

section ArcTransitivePoincare

/-- If a finite group `H` acts transitively on a finite type `E`, then the group average of any
function along any orbit equals the uniform average over `E`. -/
theorem expect_orbit_eq_expect {H E : Type*} [Group H] [Fintype H] [Fintype E] [Nonempty E]
    (act : H → E → E)
    (hmul : ∀ g₁ g₂ e, act (g₁ * g₂) e = act g₁ (act g₂ e))
    (hone : ∀ e, act 1 e = e)
    (htrans : ∀ e₁ e₂ : E, ∃ g : H, act g e₁ = e₂)
    (e₀ : E) (f : E → ℝ) :
    𝔼 g : H, f (act g e₀) = 𝔼 e : E, f e := by
  classical
  have hfib_eq (e : E) :
      #{g : H | act g e₀ = e} = #{g : H | act g e₀ = e₀} := by
    obtain ⟨h, hh⟩ := htrans e₀ e
    refine Finset.card_bij (fun g _ => h⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [hmul, hg, ← hh, ← hmul, inv_mul_cancel, hone]
    · intro g₁ _ g₂ _ heq
      exact mul_left_cancel heq
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨h * g, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hmul, hg, hh]
  have hsum_card : Fintype.card H = Fintype.card E * #{g : H | act g e₀ = e₀} := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun g : H => act g e₀)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at h
    rw [h]
    simp_rw [hfib_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsum_f :
      ∑ g : H, f (act g e₀) = (#{g : H | act g e₀ = e₀} : ℝ) * ∑ e : E, f e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : H => act g e₀)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hinner (e : E) :
        ∑ g ∈ Finset.univ.filter (fun g : H => act g e₀ = e), f (act g e₀) =
          (#{g : H | act g e₀ = e₀} : ℝ) * f e := by
      have hcongr :
          ∑ g ∈ Finset.univ.filter (fun g : H => act g e₀ = e), f (act g e₀) =
            ∑ _g ∈ Finset.univ.filter (fun g : H => act g e₀ = e), f e :=
        Finset.sum_congr rfl fun g hg => by
          rw [(Finset.mem_filter.mp hg).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfib_eq]
    simp_rw [hinner, ← Finset.mul_sum]
  have hstab_ne : (#{g : H | act g e₀ = e₀} : ℝ) ≠ 0 := by
    have hpos : 0 < #{g : H | act g e₀ = e₀} :=
      Finset.card_pos.mpr ⟨1, by simp [hone]⟩
    exact_mod_cast hpos.ne'
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum_f, hsum_card]
  push_cast
  rw [mul_comm (Fintype.card E : ℝ), mul_div_mul_left _ _ hstab_ne]

/-- **Arc-transitive graph Poincaré / plurality-disagreement inequality**: if a finite graph `G`
of diameter at most `D` admits a finite group `H` of automorphisms acting transitively on directed
edges, then for any coloring `c`, the fraction of vertices disagreeing with the plurality color is
at most `D` times the fraction of bichromatic directed edges. -/
theorem expect_disagree_plurality_le_diam_mul_edgeDisagree
    {α β H : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [DecidableEq β]
    [Group H] [Finite H]
    (G : SimpleGraph α) [Fintype {e : α × α // G.Adj e.1 e.2}]
    [Nonempty {e : α × α // G.Adj e.1 e.2}]
    (act : H → (G ≃g G))
    (hmul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x))
    (hone : ∀ x, act 1 x = x)
    (harc : ∀ ⦃u₁ v₁ u₂ v₂ : α⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
      ∃ g : H, act g u₁ = u₂ ∧ act g v₁ = v₂)
    {D : ℕ} (hdiam : ∀ x y : α, ∃ p : G.Walk x y, p.length ≤ D)
    (c : α → β) :
    𝔼 x : α, (if c x = plurality c then (0 : ℝ) else 1) ≤
      (D : ℝ) *
        𝔼 e : {e : α × α // G.Adj e.1 e.2}, (if c e.val.1 = c e.val.2 then (0 : ℝ) else 1) := by
  have : Fintype H := Fintype.ofFinite _
  let E := {e : α × α // G.Adj e.1 e.2}
  let η : ℝ := 𝔼 e : E, (if c e.1.1 = c e.1.2 then (0 : ℝ) else 1)
  have hη_nonneg : 0 ≤ η := by
    refine Finset.expect_nonneg fun e _ => ?_
    split_ifs <;> norm_num
  let actE : H → E → E := fun g e => ⟨(act g e.1.1, act g e.1.2), (act g).map_rel_iff.mpr e.2⟩
  have hactE_mul (g₁ g₂ : H) (e : E) : actE (g₁ * g₂) e = actE g₁ (actE g₂ e) := by
    ext <;> simp [actE, hmul]
  have hactE_one (e : E) : actE 1 e = e := by
    ext <;> simp [actE, hone]
  have hactE_trans (e₁ e₂ : E) : ∃ g : H, actE g e₁ = e₂ := by
    obtain ⟨g, h1, h2⟩ := harc e₁.2 e₂.2
    exact ⟨g, Subtype.ext (Prod.ext h1 h2)⟩
  have hedge_avg (a b : α) (hab : G.Adj a b) :
      𝔼 g : H, (if c (act g a) = c (act g b) then (0 : ℝ) else 1) = η :=
    expect_orbit_eq_expect actE hactE_mul hactE_one hactE_trans ⟨(a, b), hab⟩
      (fun e : E => if c e.1.1 = c e.1.2 then (0 : ℝ) else 1)
  have hwalk : ∀ {x y : α} (p : G.Walk x y),
      𝔼 g : H, (if c (act g x) = c (act g y) then (0 : ℝ) else 1) ≤ (p.length : ℝ) * η := by
    intro x y p
    induction p with
    | nil =>
      simp
    | cons hab p' ih =>
      rename_i a b z
      have htri (g : H) :
          (if c (act g a) = c (act g z) then (0 : ℝ) else (1 : ℝ)) ≤
            (if c (act g a) = c (act g b) then (0 : ℝ) else 1) +
              (if c (act g b) = c (act g z) then (0 : ℝ) else 1) := by
        by_cases h1 : c (act g a) = c (act g b)
        · by_cases h2 : c (act g b) = c (act g z)
          · simp [h1, h2]
          · have h3 : c (act g a) ≠ c (act g z) := fun h => h2 (h1.symm.trans h)
            simp [h1, h2]
        · simp only [h1, ↓reduceIte]
          split_ifs <;> norm_num
      calc 𝔼 g : H, (if c (act g a) = c (act g z) then (0 : ℝ) else 1)
          ≤ 𝔼 g : H, ((if c (act g a) = c (act g b) then (0 : ℝ) else 1) +
                (if c (act g b) = c (act g z) then (0 : ℝ) else 1)) :=
            Finset.expect_le_expect fun g _ => htri g
        _ = (𝔼 g : H, (if c (act g a) = c (act g b) then (0 : ℝ) else 1)) +
              (𝔼 g : H, (if c (act g b) = c (act g z) then (0 : ℝ) else 1)) :=
            Finset.expect_add_distrib ..
        _ ≤ η + (p'.length : ℝ) * η := by
            rw [hedge_avg a b hab]
            linarith
        _ = ((SimpleGraph.Walk.cons hab p').length : ℝ) * η := by
            simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
            ring
  have hpair_eq :
      𝔼 x : α, 𝔼 y : α, (if c x = c y then (0 : ℝ) else 1) =
        𝔼 x : α, 𝔼 y : α, 𝔼 g : H, (if c (act g x) = c (act g y) then (0 : ℝ) else 1) := by
    have hconst (g : H) :
        𝔼 x : α, 𝔼 y : α, (if c (act g x) = c (act g y) then (0 : ℝ) else 1) =
          𝔼 x : α, 𝔼 y : α, (if c x = c y then (0 : ℝ) else 1) := by
      simp only [Fintype.expect_eq_sum_div_card]
      congr 1
      refine Fintype.sum_equiv (act g).toEquiv _ _ fun x => ?_
      congr 1
      exact Fintype.sum_equiv (act g).toEquiv _ _ fun y => rfl
    calc 𝔼 x : α, 𝔼 y : α, (if c x = c y then (0 : ℝ) else 1)
        = 𝔼 _g : H, 𝔼 x : α, 𝔼 y : α, (if c x = c y then (0 : ℝ) else 1) := by simp
      _ = 𝔼 g : H, 𝔼 x : α, 𝔼 y : α, (if c (act g x) = c (act g y) then (0 : ℝ) else 1) := by
          simp_rw [hconst]
      _ = 𝔼 x : α, 𝔼 g : H, 𝔼 y : α, (if c (act g x) = c (act g y) then (0 : ℝ) else 1) := by
          rw [Finset.expect_comm]
      _ = 𝔼 x : α, 𝔼 y : α, 𝔼 g : H, (if c (act g x) = c (act g y) then (0 : ℝ) else 1) := by
          refine Finset.expect_congr rfl fun x _ => ?_
          rw [Finset.expect_comm]
  calc 𝔼 x : α, (if c x = plurality c then (0 : ℝ) else 1)
      ≤ 𝔼 x : α, 𝔼 y : α, (if c x = c y then (0 : ℝ) else 1) :=
        expect_ne_plurality_le_expect_ne c
    _ = 𝔼 x : α, 𝔼 y : α, 𝔼 g : H, (if c (act g x) = c (act g y) then (0 : ℝ) else 1) := hpair_eq
    _ ≤ 𝔼 _x : α, 𝔼 _y : α, ((D : ℝ) * η) := by
        refine Finset.expect_le_expect fun x _ => Finset.expect_le_expect fun y _ => ?_
        obtain ⟨p, hp⟩ := hdiam x y
        exact (hwalk p).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hη_nonneg)
    _ = (D : ℝ) * η := by simp
    _ = (D : ℝ) *
          𝔼 e : {e : α × α // G.Adj e.1 e.2}, (if c e.1.1 = c e.1.2 then (0 : ℝ) else 1) := rfl

end ArcTransitivePoincare

end Cslib.PCP
