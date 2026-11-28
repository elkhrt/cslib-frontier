/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
import CslibFrontier.Foundations.BooleanAnalysis.Tribes
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Level-`k` Fourier `L₁` norms, Fourier growth, and disjoint-XOR refinement

This module defines the level-`k` Fourier `L₁` norm `L_{1,k}(f) = ∑_{|S| = k} |f̂(S)|`, the
Fourier-growth predicate `L₁(a, b)`, the minimum acceptance/rejection probability
`minProb f = min(Pr[f = 1], Pr[f = 0])`, and disjoint `t`-fold XOR copies `f^{⊕ t}` on the
Boolean cube.

It establishes basic algebraic properties of `fourierL1` and `minProb` together with a general
acceptance-probability refinement theorem: if a family of Boolean functions across arities is
closed under taking the XOR of disjoint copies and satisfies a uniform level-`k` bound
`L_{1,k}(f) ≤ B`, then every function `f` in the family satisfies the refined bound
`L_{1,k}((-1)^f) ≤ 2 e * minProb f * B` for all `k ≥ 1`.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.fourierL1`: level-`k` Fourier `L₁` norm
  `∑_{|S| = k} |f̂(S)|`.
* `CslibFrontier.Foundations.BooleanAnalysis.HasFourierGrowth`: Fourier growth `L₁(a, b)` for a
  class of real functions on the Boolean cube.
* `CslibFrontier.Foundations.BooleanAnalysis.minProb`: minimum acceptance/rejection probability
  `(1 - |𝔼 (-1)^f|) / 2`.
* `CslibFrontier.Foundations.BooleanAnalysis.xorCopies`: disjoint `t`-fold XOR `f^{⊕ t}`.
* `CslibFrontier.Foundations.BooleanAnalysis.IsClosedUnderDisjointXor`: closure under disjoint XOR
  copies across arities.
* `CslibFrontier.Foundations.BooleanAnalysis.blockSlice`: slice of a subset `S ⊆ Fin (t * n)` in
  block `i`.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.fourierL1_bitVal_eq_half_signVal`: for `k ≥ 1`, the
  `{0, 1}` reading of a Boolean function has half the level-`k` Fourier `L₁` norm of its `{±1}`
  sign reading.
* `CslibFrontier.Foundations.BooleanAnalysis.minProb_eq_min`: `minProb f` equals
  `min (Pr[f = 1]) (Pr[f = 0])`.
* `CslibFrontier.Foundations.BooleanAnalysis.fourierCoeff_signVal_xorCopies`: Fourier coefficients
  of `(-1)^{f^{⊕ t}}` factor as the product of the block Fourier coefficients of `(-1)^f`.
* `CslibFrontier.Foundations.BooleanAnalysis.mul_pow_mul_fourierL1_le_xorCopies`: lower bound
  `t * |𝔼 (-1)^f| ^ (t - 1) * L_{1,k}(f) ≤ L_{1,k}(f^{⊕ t})` for `k ≥ 1`.
* `CslibFrontier.Foundations.BooleanAnalysis.fourierL1_le_of_xor_closed`: acceptance-probability
  refinement `L_{1,k}((-1)^f) ≤ 2 e * minProb f * B` for families closed under disjoint XOR copies.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset Cslib Cslib.BitString
open scoped BigOperators

section FourierL1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The level-`k` Fourier `L₁` norm of a real-valued function on the Boolean cube:
`L_{1,k}(f) = ∑_{|S| = k} |f̂(S)|`. -/
noncomputable def fourierL1 (k : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S : Finset ι with #S = k, |fourierCoeff f S|

/-- A function class `ℱ` has Fourier growth `L₁(a, b)` if `L_{1,k}(f) ≤ a * b ^ k` for every
`f ∈ ℱ` and every `k`. -/
def HasFourierGrowth (ℱ : Set ((ι → Bool) → ℝ)) (a b : ℝ) : Prop :=
  ∀ k : ℕ, ∀ f ∈ ℱ, fourierL1 k f ≤ a * b ^ k

/-- The level-`k` Fourier `L₁` norm is the sum of `|f̂(S)|` over all subsets of size `k`. -/
theorem fourierL1_eq_sum (k : ℕ) (f : (ι → Bool) → ℝ) :
    fourierL1 k f = ∑ S : Finset ι with #S = k, |fourierCoeff f S| := by
  rfl

/-- The level-`k` Fourier `L₁` norm is nonnegative. -/
theorem fourierL1_nonneg (k : ℕ) (f : (ι → Bool) → ℝ) : 0 ≤ fourierL1 k f :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

/-- If every level-`k` Fourier coefficient of `f` vanishes, then `fourierL1 k f = 0`. -/
theorem fourierL1_eq_zero_of_forall {k : ℕ} {f : (ι → Bool) → ℝ}
    (h : ∀ S : Finset ι, #S = k → fourierCoeff f S = 0) : fourierL1 k f = 0 := by
  rw [fourierL1_eq_sum]
  exact sum_eq_zero fun S hS ↦ by rw [h S (mem_filter.mp hS).2, abs_zero]

/-- Any partial sum of `|f̂(S)|` over subsets of size `k` is at most `fourierL1 k f`. -/
theorem sum_abs_fourierCoeff_le_fourierL1 {k : ℕ} {s : Finset (Finset ι)}
    (hs : ∀ S ∈ s, #S = k) (f : (ι → Bool) → ℝ) :
    ∑ S ∈ s, |fourierCoeff f S| ≤ fourierL1 k f := by
  rw [fourierL1_eq_sum]
  refine sum_le_sum_of_subset_of_nonneg (fun S hS ↦ mem_filter.mpr ⟨mem_univ S, hs S hS⟩) ?_
  intro _ _ _
  exact abs_nonneg _

/-- At level `0`, `L_{1,0}(f) = |𝔼 f|`. -/
@[simp]
theorem fourierL1_zero (f : (ι → Bool) → ℝ) : fourierL1 0 f = |𝔼 x, f x| := by
  unfold fourierL1
  have hfilt : (univ.filter fun S : Finset ι ↦ #S = 0) = {∅} := by
    ext S
    simp [card_eq_zero]
  rw [hfilt, sum_singleton, fourierCoeff_empty]

/-- A constant function has zero level-`k` Fourier `L₁` norm for `k ≥ 1`. -/
theorem fourierL1_const {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    fourierL1 k (fun _ : ι → Bool ↦ c) = 0 := by
  unfold fourierL1
  refine sum_eq_zero fun S hS ↦ ?_
  have hne : S ≠ ∅ := by
    intro h
    have := (mem_filter.mp hS).2
    simp [h] at this
    omega
  simp [fourierCoeff_const, hne]

/-- Negating a function leaves its level-`k` Fourier `L₁` norm unchanged. -/
theorem fourierL1_neg (k : ℕ) (f : (ι → Bool) → ℝ) :
    fourierL1 k (fun x ↦ -f x) = fourierL1 k f := by
  unfold fourierL1
  refine sum_congr rfl fun S _ ↦ ?_
  have h : (fun x ↦ -f x) = fun x ↦ (-1 : ℝ) * f x := funext fun _ ↦ by ring
  rw [h, fourierCoeff_const_mul, abs_mul, abs_neg, abs_one, one_mul]

/-- Scaling a function scales its level-`k` Fourier `L₁` norm by `|c|`. -/
theorem fourierL1_const_mul (k : ℕ) (c : ℝ) (f : (ι → Bool) → ℝ) :
    fourierL1 k (fun x ↦ c * f x) = |c| * fourierL1 k f := by
  unfold fourierL1
  rw [mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_const_mul, abs_mul]

/-- Triangle inequality for `fourierL1`. -/
theorem fourierL1_add_le (k : ℕ) (f g : (ι → Bool) → ℝ) :
    fourierL1 k (fun x ↦ f x + g x) ≤ fourierL1 k f + fourierL1 k g := by
  unfold fourierL1
  rw [← sum_add_distrib]
  refine sum_le_sum fun S _ ↦ ?_
  rw [fourierCoeff_add]
  exact abs_add_le _ _

/-- For `k ≥ 1`, the `{0, 1}` reading of a Boolean function has half the level-`k` Fourier `L₁`
norm of its `{±1}` sign reading. -/
theorem fourierL1_bitVal_eq_half_signVal {k : ℕ} (hk : 1 ≤ k) (f : (ι → Bool) → Bool) :
    fourierL1 k (fun x ↦ bitVal ℝ (f x)) =
      fourierL1 k (fun x ↦ signVal (f x)) / 2 := by
  unfold fourierL1
  rw [sum_div]
  refine sum_congr rfl fun S hS ↦ ?_
  have hne : S.Nonempty := card_pos.mp (by have := (mem_filter.mp hS).2; omega)
  rw [fourierCoeff_bitVal_of_nonempty f hne, abs_div, abs_neg,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]

/-- Complementing a Boolean function preserves `fourierL1` of its `{±1}` sign reading. -/
theorem fourierL1_signVal_not {k : ℕ} (f : (ι → Bool) → Bool) :
    fourierL1 k (fun x ↦ signVal (!f x)) = fourierL1 k (fun x ↦ signVal (f x)) := by
  simpa only [signVal_not] using fourierL1_neg k (fun x ↦ signVal (f x))

/-- For `k ≥ 1`, complementing a Boolean function preserves `fourierL1` of its `{0, 1}` reading. -/
theorem fourierL1_bitVal_not {k : ℕ} (hk : 1 ≤ k) (f : (ι → Bool) → Bool) :
    fourierL1 k (fun x ↦ bitVal ℝ (!f x)) = fourierL1 k (fun x ↦ bitVal ℝ (f x)) := by
  rw [fourierL1_bitVal_eq_half_signVal hk, fourierL1_bitVal_eq_half_signVal hk,
    fourierL1_signVal_not]

/-- Minimum acceptance/rejection probability `min {Pr[f = 1], Pr[f = 0]} = (1 - |𝔼 (-1)^f|) / 2`. -/
noncomputable def minProb (f : (ι → Bool) → Bool) : ℝ :=
  (1 - |𝔼 x, signVal (f x)|) / 2

/-- `𝔼 bitVal f = (1 - 𝔼 signVal f) / 2`. -/
theorem expect_bitVal_eq_sub_expect_signVal (f : (ι → Bool) → Bool) :
    𝔼 x, bitVal ℝ (f x) = (1 - 𝔼 x, signVal (f x)) / 2 := by
  have h : (fun x ↦ bitVal ℝ (f x)) = fun x ↦ (1 - signVal (f x)) / 2 := by
    funext x
    rw [signVal_eq_one_sub_two_mul_bitVal]
    ring
  rw [h, div_eq_inv_mul]
  simp_rw [div_eq_inv_mul, ← mul_expect, expect_sub_distrib, expect_const univ_nonempty]

/-- `𝔼 bitVal (!f) = (1 + 𝔼 signVal f) / 2`. -/
theorem expect_bitVal_not_eq_add_expect_signVal (f : (ι → Bool) → Bool) :
    𝔼 x, bitVal ℝ (!f x) = (1 + 𝔼 x, signVal (f x)) / 2 := by
  rw [expect_bitVal_eq_sub_expect_signVal]
  have hneg : 𝔼 x, signVal (!f x) = -(𝔼 x, signVal (f x)) := by
    calc 𝔼 x, signVal (!f x)
        = 𝔼 x, (-1 : ℝ) * signVal (f x) :=
          expect_congr rfl fun x _ ↦ by rw [signVal_not]; ring
      _ = (-1 : ℝ) * 𝔼 x, signVal (f x) := (mul_expect ..).symm
      _ = -(𝔼 x, signVal (f x)) := by ring
  rw [hneg]
  ring

/-- `minProb f` equals `min (Pr[f = 1]) (Pr[f = 0])`. -/
theorem minProb_eq_min (f : (ι → Bool) → Bool) :
    minProb f = min (𝔼 x, bitVal ℝ (f x)) (𝔼 x, bitVal ℝ (!f x)) := by
  rw [minProb, expect_bitVal_eq_sub_expect_signVal, expect_bitVal_not_eq_add_expect_signVal]
  rcases le_total 0 (𝔼 x, signVal (f x)) with h | h
  · rw [abs_of_nonneg h, min_eq_left (by linarith)]
  · rw [abs_of_nonpos h, min_eq_right (by linarith)]
    ring

/-- `|𝔼 (-1)^f| = 1 - 2 * minProb f`. -/
theorem abs_expect_signVal_eq_one_sub_two_mul_minProb (f : (ι → Bool) → Bool) :
    |𝔼 x, signVal (f x)| = 1 - 2 * minProb f := by
  rw [minProb]
  ring

/-- `minProb f` is nonnegative. -/
theorem minProb_nonneg (f : (ι → Bool) → Bool) : 0 ≤ minProb f := by
  rw [minProb_eq_min]
  refine le_min ?_ ?_ <;>
    exact expect_nonneg fun x _ ↦ by cases f x <;> norm_num [bitVal]

/-- `minProb f ≤ 1 / 2`. -/
theorem minProb_le_half (f : (ι → Bool) → Bool) : minProb f ≤ 1 / 2 := by
  rw [minProb]
  have h : 0 ≤ |𝔼 x, signVal (f x)| := abs_nonneg _
  linarith

/-- If `minProb f = 0`, then `f` is constant and `fourierL1 k (signVal ∘ f) = 0` for `k ≥ 1`. -/
theorem fourierL1_signVal_eq_zero_of_minProb_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {f : (ι → Bool) → Bool} (h0 : minProb f = 0) :
    fourierL1 k (fun x ↦ signVal (f x)) = 0 := by
  have habs1 : |𝔼 x, signVal (f x)| = 1 := by
    have := abs_expect_signVal_eq_one_sub_two_mul_minProb f
    linarith
  have hsq1 : fourierCoeff (fun x ↦ signVal (f x)) ∅ ^ 2 = 1 := by
    rw [fourierCoeff_empty, ← sq_abs, habs1, one_pow]
  have hparseval := sum_fourierCoeff_sq_signVal f
  have hrest0 : ∑ S ∈ univ.erase ∅, fourierCoeff (fun x ↦ signVal (f x)) S ^ 2 = 0 := by
    have h := add_sum_erase univ (fun S ↦ fourierCoeff (fun x ↦ signVal (f x)) S ^ 2)
      (mem_univ ∅)
    linarith
  refine fourierL1_eq_zero_of_forall fun S hSk ↦ ?_
  have hSne : S ≠ ∅ := by
    intro h
    simp [h] at hSk
    omega
  have hmem : S ∈ univ.erase ∅ := mem_erase.mpr ⟨hSne, mem_univ S⟩
  exact sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hrest0 S hmem)

end FourierL1

section DisjointXor

/-- The disjoint `t`-fold XOR `f^{⊕ t}` on `BitString (t * n)`. -/
def xorCopies {n : ℕ} (t : ℕ) (f : BitString n → Bool) : BitString (t * n) → Bool :=
  fun x ↦ parity t fun i ↦ f fun j ↦ x (finProdFinEquiv (i, j))

/-- A family of Boolean functions across arities is closed under disjoint XOR copies if `f ∈ ℱ n`
implies `xorCopies t f ∈ ℱ (t * n)` for all `t ≥ 1`. -/
structure IsClosedUnderDisjointXor (ℱ : ∀ n : ℕ, Set (BitString n → Bool)) : Prop where
  /-- Closure under `t`-fold disjoint XOR for every `t ≥ 1`. -/
  xorCopies_mem : ∀ {n : ℕ} {f : BitString n → Bool}, f ∈ ℱ n → ∀ {t : ℕ}, 1 ≤ t →
    xorCopies t f ∈ ℱ (t * n)

/-- The slice of a subset `S ⊆ Fin (t * n)` in block `i : Fin t`. -/
def blockSlice {t n : ℕ} (S : Finset (Fin (t * n))) (i : Fin t) : Finset (Fin n) :=
  univ.filter fun j ↦ finProdFinEquiv (i, j) ∈ S

private def blockEmb {t n : ℕ} (i : Fin t) : Fin n ↪ Fin (t * n) :=
  ⟨fun j ↦ finProdFinEquiv (i, j),
    fun _ _ h ↦ by simpa using congrArg Prod.snd (finProdFinEquiv.injective h)⟩

private theorem signVal_xorCopies {n t : ℕ} (f : BitString n → Bool) (x : BitString (t * n)) :
    signVal (xorCopies t f x) =
      ∏ i : Fin t, signVal (f fun j ↦ x (finProdFinEquiv (i, j))) := by
  unfold xorCopies
  change signVal (parityOn univ fun i ↦ f fun j ↦ x (finProdFinEquiv (i, j))) = _
  rw [← chi_eq_signVal_parityOn, chi_eq_prod_signVal]

private theorem chi_eq_prod_blockSlice {t n : ℕ} (S : Finset (Fin (t * n)))
    (x : BitString (t * n)) :
    chi ℝ S x = ∏ i : Fin t, chi ℝ (blockSlice S i) (fun j ↦ x (finProdFinEquiv (i, j))) := by
  simp only [chi_eq_prod_signVal]
  have hpart : S = (univ : Finset (Fin t)).biUnion fun i ↦ (blockSlice S i).map (blockEmb i) := by
    ext p
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    simp only [mem_biUnion, mem_univ, mem_map, blockSlice, blockEmb, mem_filter, true_and]
    constructor
    · intro hp
      exact ⟨i, j, hp, rfl⟩
    · rintro ⟨i', j', hj', heq⟩
      have hpair := finProdFinEquiv.injective heq
      cases hpair
      exact hj'
  have hdisj : Set.PairwiseDisjoint ((univ : Finset (Fin t)) : Set (Fin t))
      fun i ↦ (blockSlice S i).map (blockEmb i) := by
    intro i _ i' _ hii'
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [mem_map] at hp hp'
    obtain ⟨j, _, rfl⟩ := hp
    obtain ⟨j', _, heq⟩ := hp'
    exact hii' (congrArg Prod.fst (finProdFinEquiv.injective heq)).symm
  conv_lhs => rw [hpart]
  rw [prod_biUnion hdisj]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [prod_map]
  rfl

/-- The Fourier coefficient of `signVal ∘ xorCopies t f` on `S` equals the product over blocks of
the Fourier coefficients of `signVal ∘ f` on each block slice. -/
theorem fourierCoeff_signVal_xorCopies {n t : ℕ} (f : BitString n → Bool)
    (S : Finset (Fin (t * n))) :
    fourierCoeff (fun x ↦ signVal (xorCopies t f x)) S =
      ∏ i : Fin t, fourierCoeff (fun y ↦ signVal (f y)) (blockSlice S i) := by
  have hpt (x : BitString (t * n)) :
      signVal (xorCopies t f x) * chi ℝ S x =
        ∏ i : Fin t, signVal (f fun j ↦ x (finProdFinEquiv (i, j))) *
          chi ℝ (blockSlice S i) (fun j ↦ x (finProdFinEquiv (i, j))) := by
    rw [signVal_xorCopies, chi_eq_prod_blockSlice, prod_mul_distrib]
  simp only [fourierCoeff, hpt]
  exact expect_prod_tribe fun i y ↦ signVal (f y) * chi ℝ (blockSlice S i) y

/-- Lower bound `t * |𝔼 (-1)^f| ^ (t - 1) * L_{1,k}(f) ≤ L_{1,k}(f^{⊕ t})` for `k ≥ 1`. -/
theorem mul_pow_mul_fourierL1_le_xorCopies {n t k : ℕ} (hk : 1 ≤ k)
    (f : BitString n → Bool) :
    (t : ℝ) * |𝔼 y, signVal (f y)| ^ (t - 1) * fourierL1 k (fun y ↦ signVal (f y)) ≤
      fourierL1 k (fun x ↦ signVal (xorCopies t f x)) := by
  let embed : Fin t × Finset (Fin n) → Finset (Fin (t * n)) :=
    fun p ↦ p.2.map (blockEmb p.1)
  let dom : Finset (Fin t × Finset (Fin n)) :=
    univ ×ˢ (univ.filter fun T : Finset (Fin n) ↦ #T = k)
  have hinj : Set.InjOn embed dom := by
    intro ⟨i₁, T₁⟩ h₁ ⟨i₂, T₂⟩ h₂ heq
    have hT₁ : #T₁ = k := (mem_filter.mp (mem_product.mp h₁).2).2
    obtain ⟨j₁, hj₁⟩ := card_pos.mp (by omega : 0 < #T₁)
    have hmem : finProdFinEquiv (i₁, j₁) ∈ embed (i₂, T₂) := by
      rw [← heq]
      exact mem_map.mpr ⟨j₁, hj₁, rfl⟩
    rw [mem_map] at hmem
    obtain ⟨j₂, _, hj₂eq⟩ := hmem
    have hi : i₁ = i₂ := (congrArg Prod.fst (finProdFinEquiv.injective hj₂eq)).symm
    subst hi
    congr 1
    ext j
    have hiff : blockEmb i₁ j ∈ embed (i₁, T₁) ↔ blockEmb i₁ j ∈ embed (i₁, T₂) := by
      rw [heq]
    simpa [embed] using hiff
  have hsub : ∀ S ∈ dom.image embed, #S = k := by
    intro S hS
    rw [mem_image] at hS
    obtain ⟨⟨i, T⟩, hmem, rfl⟩ := hS
    have hT : #T = k := (mem_filter.mp (mem_product.mp hmem).2).2
    simp [embed, hT]
  have hslice (i : Fin t) (T : Finset (Fin n)) (i' : Fin t) :
      blockSlice (embed (i, T)) i' = if i' = i then T else ∅ := by
    ext j
    by_cases h : i' = i
    · subst h
      simp only [blockSlice, embed, mem_filter, mem_univ, true_and, ↓reduceIte]
      exact mem_map' (blockEmb i')
    · simp only [blockSlice, embed, mem_filter, mem_univ, true_and, mem_map, h, ↓reduceIte,
        notMem_empty, iff_false, not_exists, not_and]
      intro j' _ heq
      exact h (congrArg Prod.fst (finProdFinEquiv.injective heq)).symm
  have hval (i : Fin t) (T : Finset (Fin n)) :
      |fourierCoeff (fun x ↦ signVal (xorCopies t f x)) (embed (i, T))| =
        |𝔼 y, signVal (f y)| ^ (t - 1) * |fourierCoeff (fun y ↦ signVal (f y)) T| := by
    rw [fourierCoeff_signVal_xorCopies, abs_prod, ← mul_prod_erase univ _ (mem_univ i)]
    simp only [hslice, ↓reduceIte]
    have hrest : ∏ i' ∈ univ.erase i,
        |fourierCoeff (fun y ↦ signVal (f y)) (if i' = i then T else ∅)| =
        |𝔼 y, signVal (f y)| ^ (t - 1) := by
      have hcongr : ∀ i' ∈ univ.erase i,
          |fourierCoeff (fun y ↦ signVal (f y)) (if i' = i then T else ∅)| =
            |𝔼 y, signVal (f y)| := fun i' hi' ↦ by simp [ne_of_mem_erase hi']
      rw [prod_congr rfl hcongr, prod_const, card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin]
    rw [hrest, mul_comm]
  calc (t : ℝ) * |𝔼 y, signVal (f y)| ^ (t - 1) * fourierL1 k (fun y ↦ signVal (f y))
      = ∑ _i : Fin t, ∑ T with #T = k,
          |𝔼 y, signVal (f y)| ^ (t - 1) * |fourierCoeff (fun y ↦ signVal (f y)) T| := by
        rw [fourierL1_eq_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_sum, mul_assoc]
    _ = ∑ p ∈ dom, |fourierCoeff (fun x ↦ signVal (xorCopies t f x)) (embed p)| := by
        rw [sum_product]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun T _ ↦ (hval i T).symm
    _ = ∑ S ∈ dom.image embed, |fourierCoeff (fun x ↦ signVal (xorCopies t f x)) S| :=
        (sum_image (f := fun S ↦ |fourierCoeff (fun x ↦ signVal (xorCopies t f x)) S|)
          fun a ha b hb hab ↦ hinj ha hb hab).symm
    _ ≤ fourierL1 k (fun x ↦ signVal (xorCopies t f x)) :=
        sum_abs_fourierCoeff_le_fourierL1 hsub _

private theorem one_le_ceil_mul_pow_mul_exp {u : ℝ} (hu0 : 0 < u)
    (hue : u < (Real.exp 1)⁻¹) :
    let t : ℕ := ⌈(-Real.log (1 - u))⁻¹⌉₊
    1 ≤ t ∧ 1 ≤ (t : ℝ) * (1 - u) ^ (t - 1) * (Real.exp 1 * u) := by
  intro t
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have he2 : 2 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hu1 : u < 1 := lt_trans hue (inv_lt_one_of_one_lt₀ he1)
  have h1u : 0 < 1 - u := by linarith
  have hlog_neg : Real.log (1 - u) < 0 := Real.log_neg h1u (by linarith)
  have hposL : 0 < -Real.log (1 - u) := by linarith
  have h1u_gt : (Real.exp 1)⁻¹ < 1 - u := by
    have hinv_lt : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [one_div]
      exact inv_strictAnti₀ two_pos he2
    linarith
  have hL_lt_one : -Real.log (1 - u) < 1 := by
    have h1 : Real.log (Real.exp 1)⁻¹ < Real.log (1 - u) :=
      Real.log_lt_log (inv_pos.mpr (Real.exp_pos 1)) h1u_gt
    rw [Real.log_inv, Real.log_exp] at h1
    linarith
  set tStar : ℝ := (-Real.log (1 - u))⁻¹
  have htStar_gt1 : 1 < tStar := (one_lt_inv₀ hposL).mpr hL_lt_one
  have ht_ge1 : 1 ≤ t := by
    have : 1 < (t : ℝ) := lt_of_lt_of_le htStar_gt1 (Nat.le_ceil tStar)
    exact_mod_cast this.le
  have ht_le : (t : ℝ) ≤ tStar + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have ht_ge : tStar ≤ (t : ℝ) := Nat.le_ceil tStar
  have hdec : (tStar + 1) * (1 - u) ^ tStar ≤ (t : ℝ) * (1 - u) ^ (t - 1) := by
    have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub ht_ge1, Nat.cast_one]
    rw [← Real.rpow_natCast, hcast]
    have hlog_step : Real.log ((tStar + 1) * (1 - u) ^ tStar) ≤
        Real.log ((t : ℝ) * (1 - u) ^ ((t : ℝ) - 1)) := by
      have htpos : (0 : ℝ) < t := by exact_mod_cast ht_ge1
      rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos h1u _).ne',
        Real.log_mul htpos.ne' (Real.rpow_pos_of_pos h1u _).ne',
        Real.log_rpow h1u, Real.log_rpow h1u]
      have hdiv : Real.log (tStar + 1) - Real.log (t : ℝ) = Real.log ((tStar + 1) / (t : ℝ)) :=
        (Real.log_div (by linarith) htpos.ne').symm
      have hlog_le : Real.log ((tStar + 1) / (t : ℝ)) ≤ (tStar + 1) / (t : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by linarith) htpos)
      have hfrac : (tStar + 1) / (t : ℝ) - 1 = (tStar + 1 - (t : ℝ)) / (t : ℝ) := by
        field_simp
      have hinv_le : (tStar + 1 - (t : ℝ)) / (t : ℝ) ≤
          (tStar + 1 - (t : ℝ)) * (-Real.log (1 - u)) := by
        rw [div_eq_mul_inv]
        have hnn : 0 ≤ tStar + 1 - (t : ℝ) := by linarith
        refine mul_le_mul_of_nonneg_left ?_ hnn
        rw [inv_le_iff_one_le_mul₀ htpos]
        have h1 : 1 = tStar * (-Real.log (1 - u)) := by
          simp only [tStar]
          exact (inv_mul_cancel₀ hposL.ne').symm
        nlinarith [ht_ge, hposL]
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_step
  have hrpow_tStar : (1 - u) ^ tStar = (Real.exp 1)⁻¹ := by
    rw [Real.rpow_def_of_pos h1u]
    have hmul : Real.log (1 - u) * tStar = -1 := by
      have : -Real.log (1 - u) * tStar = 1 := mul_inv_cancel₀ hposL.ne'
      linarith
    rw [hmul, Real.exp_neg]
  have hkey : 1 ≤ (tStar + 1) * u := by
    have hlog_bound : -Real.log (1 - u) ≤ u / (1 - u) := by
      have h1 : Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
      rw [Real.log_inv] at h1
      have h2 : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
      linarith
    have hts : (1 - u) / u ≤ tStar := by
      rw [div_le_iff₀ hu0]
      have h1 : (1 - u) * (-Real.log (1 - u)) ≤ u := by
        have := mul_le_mul_of_nonneg_left hlog_bound h1u.le
        rwa [mul_div_cancel₀ _ h1u.ne'] at this
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hposL.le)
      have h3 : (1 - u) * (-Real.log (1 - u)) * (-Real.log (1 - u))⁻¹ = 1 - u := by
        rw [mul_assoc, mul_inv_cancel₀ hposL.ne', mul_one]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hts hu0.le
    rw [div_mul_cancel₀ _ hu0.ne'] at hmul
    linarith
  refine ⟨ht_ge1, ?_⟩
  calc (1 : ℝ) ≤ (tStar + 1) * u := hkey
    _ = (tStar + 1) * (Real.exp 1)⁻¹ * (Real.exp 1 * u) := by
          field_simp [(Real.exp_pos 1).ne']
    _ = (tStar + 1) * (1 - u) ^ tStar * (Real.exp 1 * u) := by rw [hrpow_tStar]
    _ ≤ (t : ℝ) * (1 - u) ^ (t - 1) * (Real.exp 1 * u) :=
          mul_le_mul_of_nonneg_right hdec (by positivity)

/-- Acceptance-probability refinement via disjoint XOR copies: if `ℱ` is closed under disjoint XOR
copies and satisfies `L_{1,k}((-1)^f) ≤ B` for every `f ∈ ℱ`, then every `f ∈ ℱ` satisfies
`L_{1,k}((-1)^f) ≤ 2 e * minProb f * B` for all `k ≥ 1`. -/
theorem fourierL1_le_of_xor_closed {ℱ : ∀ n : ℕ, Set (BitString n → Bool)}
    (hclosed : IsClosedUnderDisjointXor ℱ) {k : ℕ} (hk : 1 ≤ k) {B : ℝ}
    (hB : ∀ n, ∀ f ∈ ℱ n, fourierL1 k (fun x ↦ signVal (f x)) ≤ B)
    {n : ℕ} {f : BitString n → Bool} (hf : f ∈ ℱ n) :
    fourierL1 k (fun x ↦ signVal (f x)) ≤ 2 * Real.exp 1 * minProb f * B := by
  by_contra hlt
  push Not at hlt
  have hLf_le_B : fourierL1 k (fun x ↦ signVal (f x)) ≤ B := hB n f hf
  have hBpos : 0 < B := by
    have hLnn := fourierL1_nonneg k (fun x ↦ signVal (f x))
    have hBnn := hLnn.trans hLf_le_B
    rcases hBnn.eq_or_lt with rfl | hpos
    · simp only [mul_zero] at hlt
      linarith
    · exact hpos
  set α := minProb f
  have hα_nn : 0 ≤ α := minProb_nonneg f
  have hα_pos : 0 < α := by
    rcases hα_nn.eq_or_lt with h0 | hpos
    · have hL0 := fourierL1_signVal_eq_zero_of_minProb_eq_zero hk h0.symm
      rw [hL0, ← h0] at hlt
      norm_num at hlt
    · exact hpos
  have h2α_lt : 2 * α < (Real.exp 1)⁻¹ := by
    have hmul : 2 * Real.exp 1 * α * B < 1 * B := by linarith
    have h1 : 2 * Real.exp 1 * α < 1 := lt_of_mul_lt_mul_right hmul hBpos.le
    rw [← one_div, lt_div_iff₀ (Real.exp_pos 1)]
    linarith
  obtain ⟨ht1, hcalc⟩ := one_le_ceil_mul_pow_mul_exp (u := 2 * α) (by linarith) h2α_lt
  set t : ℕ := ⌈(-Real.log (1 - 2 * α))⁻¹⌉₊
  have hft_mem : xorCopies t f ∈ ℱ (t * n) := hclosed.xorCopies_mem hf ht1
  have hft_le : fourierL1 k (fun x ↦ signVal (xorCopies t f x)) ≤ B := hB (t * n) _ hft_mem
  have habs_eq : |𝔼 y, signVal (f y)| = 1 - 2 * α :=
    abs_expect_signVal_eq_one_sub_two_mul_minProb f
  have hlower := mul_pow_mul_fourierL1_le_xorCopies (t := t) hk f
  rw [habs_eq] at hlower
  have hstrict : (t : ℝ) * (1 - 2 * α) ^ (t - 1) * (2 * Real.exp 1 * α * B) <
      (t : ℝ) * (1 - 2 * α) ^ (t - 1) * fourierL1 k (fun x ↦ signVal (f x)) := by
    have h1 : (0 : ℝ) < t := by exact_mod_cast ht1
    have h2 : 0 < 1 - 2 * α := by
      have : (Real.exp 1)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_lt_exp one_ne_zero])
      linarith
    exact mul_lt_mul_of_pos_left hlt (mul_pos h1 (pow_pos h2 _))
  have hB_le : B ≤ (t : ℝ) * (1 - 2 * α) ^ (t - 1) * (2 * Real.exp 1 * α * B) := by
    have heq : (t : ℝ) * (1 - 2 * α) ^ (t - 1) * (2 * Real.exp 1 * α * B) =
        ((t : ℝ) * (1 - 2 * α) ^ (t - 1) * (Real.exp 1 * (2 * α))) * B := by ring
    rw [heq]
    exact le_mul_of_one_le_left hBpos.le hcalc
  linarith

end DisjointXor

end CslibFrontier.Foundations.BooleanAnalysis
