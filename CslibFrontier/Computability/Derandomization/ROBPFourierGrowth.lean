/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CslibFrontier Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
public import CslibFrontier.Foundations.BooleanAnalysis.LevelK
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier `L¹` growth bounds for read-once branching programs via layered operator norms

This module develops the Fourier `L¹` growth theory of read-once branching programs (`ROBP`s)
through their layered transition-matrix representations and operator norms.

## Main definitions

* `Cslib.BitString.fourierL1`: the level-`k` Fourier `L¹` norm
  `L_{1,k}(f) = ∑_{|S| = k} |f̂(S)|` of a real function on the Boolean cube.
* `Cslib.BranchingPrograms.vecL1Norm`, `Cslib.BranchingPrograms.vecLInfNorm`,
  `Cslib.BranchingPrograms.osc`, `Cslib.BranchingPrograms.pairDiffPotential`:
  `ℓ¹`, `ℓ∞`, oscillation, and pairwise-difference potential functionals on finite state vectors.
* `Cslib.BranchingPrograms.rowL1Norm`: the `ℓ∞ → ℓ∞` (equivalently left-action `ℓ₁ → ℓ₁`)
  operator norm `max_u ∑_v |M u v|` on finite real matrices.
* `Cslib.BranchingPrograms.ReadOnceProgram.layerMatrix`,
  `Cslib.BranchingPrograms.ReadOnceProgram.avgMatrix`,
  `Cslib.BranchingPrograms.ReadOnceProgram.diffMatrix`,
  `Cslib.BranchingPrograms.ReadOnceProgram.transitionMatrix`,
  `Cslib.BranchingPrograms.ReadOnceProgram.fourierMatrix`,
  `Cslib.BranchingPrograms.ReadOnceProgram.avgWalkMatrix`:
  the layered transition-matrix and matrix-valued Fourier representations of a standard-order
  read-once branching program over `Bool`.
* `Cslib.BranchingPrograms.ReadOnceProgram.fourierL1Matrix`,
  `Cslib.BranchingPrograms.ReadOnceProgram.opFourierL1`:
  the entrywise level-`k` Fourier `L¹` matrix and level-`k` layered operator-norm sum.
* `Cslib.BranchingPrograms.ReadOnceProgram.IsRegular`,
  `Cslib.BranchingPrograms.ReadOnceProgram.IsPermutation`:
  regular (in-degree `2` at every layer) and permutation read-once branching programs.

## Main results

* `Cslib.BitString.fourierL1_signVal_eq_two_mul_bitVal`,
  `Cslib.BitString.fourierL1_le_sqrt_choose_mul_sqrt_levelWeight`,
  `Cslib.BitString.fourierL1_one_indicator_le`:
  structural, Cauchy–Schwarz, and level-1 inequalities for `fourierL1`.
* `Cslib.BranchingPrograms.rowL1Norm_mul_le`, `Cslib.BranchingPrograms.vecLInfNorm_mulVec_le`,
  `Cslib.BranchingPrograms.vecL1Norm_vecMul_le`:
  submultiplicativity and operator-norm bounds for `rowL1Norm`.
* `Cslib.BranchingPrograms.exists_threshold_decomp`:
  threshold-layer decomposition of a finite real state vector preserving pairwise differences and
  total oscillation.
* `Cslib.BranchingPrograms.ReadOnceProgram.transitionMatrix_eq_sum_fourierMatrix`,
  `Cslib.BranchingPrograms.ReadOnceProgram.fourierCoeff_comp_finalState`:
  exact matrix-valued Fourier expansion of layered ROBP transition products and their readouts.
* `Cslib.BranchingPrograms.ReadOnceProgram.fourierMatrix_combineBlocks`,
  `Cslib.BranchingPrograms.ReadOnceProgram.fourierMatrix_insert_max`,
  `Cslib.BranchingPrograms.ReadOnceProgram.fourierL1Matrix_split_le`,
  `Cslib.BranchingPrograms.ReadOnceProgram.rowL1Norm_fourierL1Matrix_split_le`,
  `Cslib.BranchingPrograms.ReadOnceProgram.opFourierL1_split_le`,
  `Cslib.BranchingPrograms.ReadOnceProgram.fourierL1_split_le`,
  `Cslib.BranchingPrograms.ReadOnceProgram.fourierL1_one_split_le`:
  layer-splitting factorizations, matrix/operator-norm convolution inequalities, and weighted
  scalar layer-splitting bounds at arbitrary cuts.
* `Cslib.BranchingPrograms.ReadOnceProgram.sum_martingale_energy_eq_var`,
  `Cslib.BranchingPrograms.ReadOnceProgram.fourierL1_one_bitVal_le_sqrt_log`:
  exact layered martingale variance identity and general width-`w` level-1 `L¹` bound.
* `Cslib.BranchingPrograms.ReadOnceProgram.sum_vecLInfNorm_fourierMatrix_width_two`,
  `Cslib.BranchingPrograms.ReadOnceProgram.fourierL1_bitVal_le_one_of_card_le_two`,
  `Cslib.BranchingPrograms.ReadOnceProgram.fourierL1_signVal_le_two_of_card_le_two`:
  inductive layer-splitting bounds giving length-independent `L_{1,k} ≤ 1` (`0/1` reading) and
  `L_{1,k} ≤ 2` (`±1` reading) for all width-`≤ 2` ROBPs and all levels `k ≥ 1`.
* `Cslib.BranchingPrograms.ReadOnceProgram.IsRegular.pairDiffPotential_sub_avgMatrix_indicator`,
  `Cslib.BranchingPrograms.ReadOnceProgram.IsRegular.vecL1Norm_diffMatrix_add_pairDiffPotential_le`,
  `Cslib.BranchingPrograms.ReadOnceProgram.IsRegular.sum_vecL1Norm_fourierMatrix_le`,
  `Cslib.BranchingPrograms.ReadOnceProgram.IsRegular.fourierL1_bitVal_le`,
  `Cslib.BranchingPrograms.ReadOnceProgram.IsRegular.fourierL1_signVal_le`,
  `Cslib.BranchingPrograms.ReadOnceProgram.IsPermutation.fourierL1_bitVal_le`:
  exact regular-layer pairwise-difference potential drop and inductive layer-splitting bounds
  giving length-independent `L_{1,k} ≤ (w - 1)^{k - 1} · (w² / 4)` (`0/1` reading) and
  `L_{1,k} ≤ (w - 1)^{k - 1} · (w² / 2)` (`±1` reading) for all regular and permutation ROBPs
  of arbitrary width `w` and length `L`.
* `Cslib.BranchingPrograms.ReadOnceProgram.fourierL1_parityProgram_bitVal`,
  `Cslib.BranchingPrograms.ReadOnceProgram.fourierL1_one_resetOrThreeProgram_bitVal`,
  `Cslib.BranchingPrograms.ReadOnceProgram.fourierL1_one_modThreeProgram_two_bitVal`:
  concrete non-vacuity and sharpness witnesses for parity, non-regular width-2, and regular
  width-3 branching programs.
-/

public section

/-! ### Level-`k` Fourier `L¹` norm on the Boolean cube -/

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **level-`k` Fourier `L¹` norm** `L_{1,k}(f) = ∑_{|S| = k} |f̂(S)|` of a real function
on the Boolean cube `ι → Bool`. -/
@[expose] noncomputable def fourierL1 (k : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S with #S = k, |fourierCoeff f S|

/-- The level-`k` Fourier `L¹` norm is nonnegative. -/
theorem fourierL1_nonneg (k : ℕ) (f : (ι → Bool) → ℝ) : 0 ≤ fourierL1 k f :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- At level zero, the Fourier `L¹` norm is the absolute value of the expectation. -/
theorem fourierL1_zero (f : (ι → Bool) → ℝ) : fourierL1 0 f = |𝔼 x, f x| := by
  have h : (univ.filter fun S : Finset ι => #S = 0) = {∅} := by
    ext S
    simp
  rw [fourierL1, h, sum_singleton, fourierCoeff_empty]

/-- At level one, the Fourier `L¹` norm sums the magnitudes of the singleton coefficients. -/
theorem fourierL1_one (f : (ι → Bool) → ℝ) : fourierL1 1 f = ∑ i, |fourierCoeff f {i}| := by
  have h : (univ.filter fun S : Finset ι => #S = 1) =
      univ.map ⟨fun i => {i}, singleton_injective⟩ := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk, card_eq_one]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  rw [fourierL1, h, sum_map]
  rfl

/-- Above the dimension of the cube, the level-`k` Fourier `L¹` norm vanishes. -/
theorem fourierL1_eq_zero_of_card_lt {k : ℕ} (hk : Fintype.card ι < k) (f : (ι → Bool) → ℝ) :
    fourierL1 k f = 0 := by
  refine sum_eq_zero fun S hS => ?_
  have := card_le_univ S
  have := (mem_filter.1 hS).2
  omega

/-- The level-`k` Fourier `L¹` norm of a constant vanishes for `k ≥ 1`. -/
theorem fourierL1_const {k : ℕ} (hk : 0 < k) (c : ℝ) :
    fourierL1 k (fun _ : ι → Bool => c) = 0 := by
  refine sum_eq_zero fun S hS => ?_
  have hne : S ≠ ∅ := by
    intro h
    have := (mem_filter.1 hS).2
    simp [h] at this
    omega
  simp [fourierCoeff_const, hne]

/-- A character `χ_T` has level-`k` Fourier `L¹` norm `1` at `k = |T|` and `0` elsewhere. -/
theorem fourierL1_chi (k : ℕ) (T : Finset ι) :
    fourierL1 k (chi ℝ T) = if #T = k then 1 else 0 := by
  rw [fourierL1]
  split_ifs with hT
  · rw [sum_eq_single T]
    · simp
    · intro S _ hST
      simp [fourierCoeff_chi, hST.symm]
    · intro h
      exact absurd (mem_filter.2 ⟨mem_univ T, hT⟩) h
  · refine sum_eq_zero fun S hS => ?_
    have hne : T ≠ S := fun h => hT (h ▸ (mem_filter.1 hS).2)
    simp [fourierCoeff_chi, hne]

/-- Triangle inequality for the level-`k` Fourier `L¹` norm. -/
theorem fourierL1_add_le (k : ℕ) (f g : (ι → Bool) → ℝ) :
    fourierL1 k (fun x => f x + g x) ≤ fourierL1 k f + fourierL1 k g := by
  rw [fourierL1, fourierL1, fourierL1, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [fourierCoeff_add]
  exact abs_add_le _ _

/-- Scaling property for the level-`k` Fourier `L¹` norm. -/
theorem fourierL1_const_mul (k : ℕ) (c : ℝ) (f : (ι → Bool) → ℝ) :
    fourierL1 k (fun x => c * f x) = |c| * fourierL1 k f := by
  rw [fourierL1, fourierL1, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_const_mul, abs_mul]

/-- Adding a constant does not change the level-`k` Fourier `L¹` norm for `k ≥ 1`. -/
theorem fourierL1_add_const {k : ℕ} (hk : 0 < k) (c : ℝ) (f : (ι → Bool) → ℝ) :
    fourierL1 k (fun x => c + f x) = fourierL1 k f := by
  refine sum_congr rfl fun S hS => ?_
  have hne : S ≠ ∅ := by
    intro h
    have := (mem_filter.1 hS).2
    simp [h] at this
    omega
  rw [fourierCoeff_add, fourierCoeff_const, ite_eq_right hne, zero_add]

/-- Triangle inequality for a finite linear combination. -/
theorem fourierL1_sum_mul_le {α : Type*} [Fintype α] (k : ℕ) (c : α → ℝ)
    (f : α → (ι → Bool) → ℝ) :
    fourierL1 k (fun x => ∑ a, c a * f a x) ≤ ∑ a, |c a| * fourierL1 k (f a) := by
  rw [fourierL1]
  calc ∑ S with #S = k, |fourierCoeff (fun x => ∑ a, c a * f a x) S|
      = ∑ S with #S = k, |∑ a, c a * fourierCoeff (f a) S| := by
        refine sum_congr rfl fun S _ => ?_
        rw [fourierCoeff_sum_mul]
    _ ≤ ∑ S with #S = k, ∑ a, |c a| * |fourierCoeff (f a) S| :=
        sum_le_sum fun S _ => (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ = ∑ a, |c a| * fourierL1 k (f a) := by
        rw [sum_comm]
        simp only [fourierL1, mul_sum]

/-- For every level `k ≥ 1`, the `±1` reading of a Boolean function has twice the level-`k`
Fourier `L¹` norm of its `0/1` reading. -/
theorem fourierL1_signVal_eq_two_mul_bitVal {k : ℕ} (hk : 0 < k) (F : (ι → Bool) → Bool) :
    fourierL1 k (fun x => signVal (F x)) = 2 * fourierL1 k (fun x => bitVal ℝ (F x)) := by
  rw [fourierL1, fourierL1, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hSpos : S.Nonempty := card_pos.1 (hk.trans_eq (mem_filter.1 hS).2.symm)
  rw [fourierCoeff_bitVal_of_nonempty F hSpos, abs_div, abs_neg, abs_two]
  ring

/-- The total spectral `L¹` norm partitions into the level-`k` Fourier `L¹` norms. -/
theorem sum_fourierL1_eq_sum_abs_fourierCoeff (f : (ι → Bool) → ℝ) :
    ∑ k ∈ range (Fintype.card ι + 1), fourierL1 k f = ∑ S, |fourierCoeff f S| := by
  simp only [fourierL1]
  exact sum_fiberwise_of_maps_to (g := card)
    (fun S _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ S))) _

/-- Coordinate relabelling preserves the level-`k` Fourier `L¹` norm. -/
theorem fourierL1_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (k : ℕ) (g : (κ → Bool) → ℝ) :
    fourierL1 k (fun y : ι → Bool => g fun j => y (e.symm j)) = fourierL1 k g := by
  rw [fourierL1, fourierL1]
  refine sum_nbij (fun S => S.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_univ, true_and, card_map] at hS ⊢
    exact hS
  · intro S₁ _ S₂ _ h
    exact (map_injective e.toEmbedding) h
  · intro T hT
    refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
    · simp only [mem_coe, mem_filter, mem_univ, true_and, card_map] at hT ⊢
      exact hT
    · ext j
      simp only [mem_map, Equiv.coe_toEmbedding, exists_exists_and_eq_and,
        Equiv.apply_symm_apply, exists_eq_right]
  · intro S _
    rw [fourierCoeff_comp_arrowCongr e g S]

/-- **Cauchy–Schwarz at level `k`**: the level-`k` Fourier `L¹` norm is bounded by
`√(C(|ι|, k)) · √(W^k[f])`. -/
theorem fourierL1_le_sqrt_choose_mul_sqrt_levelWeight (k : ℕ) (f : (ι → Bool) → ℝ) :
    fourierL1 k f ≤ √((Fintype.card ι).choose k : ℝ) * √(levelWeight k f) := by
  have hcard : #(univ.filter fun S : Finset ι => #S = k) = (Fintype.card ι).choose k := by
    have hset : (univ.filter fun S : Finset ι => #S = k) = powersetCard k (univ : Finset ι) := by
      ext S
      simp [mem_powersetCard]
    rw [hset, card_powersetCard, card_univ]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ.filter fun S : Finset ι => #S = k)
    (fun _ => (1 : ℝ)) (fun S => |fourierCoeff f S|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs, hcard] at hcs
  exact hcs

/-- **Cauchy–Schwarz at level one**: `L_{1,1}(f) ≤ √|ι| · √(W¹[f])`. -/
theorem fourierL1_one_le_sqrt_card_mul_sqrt_levelWeight (f : (ι → Bool) → ℝ) :
    fourierL1 1 f ≤ √(Fintype.card ι : ℝ) * √(levelWeight 1 f) := by
  simpa only [Nat.choose_one_right] using fourierL1_le_sqrt_choose_mul_sqrt_levelWeight 1 f

/-- **Level-1 `L¹` inequality for indicators**: a set `A` of volume `α = 𝔼[1_A]` satisfies
`L_{1,1}(1_A) ≤ α · √(2 |ι| ln(1 / α))`. -/
theorem fourierL1_one_indicator_le (A : Set (ι → Bool)) :
    fourierL1 1 (A.indicator 1) ≤
      (𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x) *
        √(2 * Fintype.card ι * Real.log (𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x)⁻¹) := by
  set α := 𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x
  have hα0 : 0 ≤ α := expect_nonneg fun x _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hα1 : α ≤ 1 := expect_le univ_nonempty fun x _ => by
    by_cases hx : x ∈ A <;> simp [hx]
  have hlog : 0 ≤ Real.log α⁻¹ := by
    rcases hα0.eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.log_inv]
      linarith [Real.log_nonpos hα0 hα1]
  calc fourierL1 1 (A.indicator 1)
      ≤ √(Fintype.card ι : ℝ) * √(levelWeight 1 (A.indicator 1)) :=
        fourierL1_one_le_sqrt_card_mul_sqrt_levelWeight (A.indicator 1)
    _ ≤ √(Fintype.card ι : ℝ) * √(2 * α ^ 2 * Real.log α⁻¹) := by
        gcongr
        exact levelWeight_one_indicator_le A
    _ = α * √(2 * Fintype.card ι * Real.log α⁻¹) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _),
          show (Fintype.card ι : ℝ) * (2 * α ^ 2 * Real.log α⁻¹) =
            α ^ 2 * (2 * Fintype.card ι * Real.log α⁻¹) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα0]

end Cslib.BitString

/-! ### Vector norms, layered operator norms, and threshold decomposition -/

namespace Cslib.BranchingPrograms

open Finset Matrix
open scoped BigOperators

variable {S : Type*} [Fintype S]

/-- The `ℓ¹` norm `∑ u, |v u|` of a real vector on a finite state space. -/
@[expose] noncomputable def vecL1Norm (v : S → ℝ) : ℝ :=
  ∑ u, |v u|

/-- The `ℓ∞` norm `max_u |v u|` of a real vector on a finite state space (`0` if empty). -/
@[expose] noncomputable def vecLInfNorm (v : S → ℝ) : ℝ :=
  if h : (univ : Finset S).Nonempty then univ.sup' h fun u => |v u| else 0

/-- The oscillation `max_u v u - min_u v u` of a real vector on a finite state space (`0` if
empty). -/
@[expose] noncomputable def osc (v : S → ℝ) : ℝ :=
  if h : (univ : Finset S).Nonempty then univ.sup' h v - univ.inf' h v else 0

/-- The pairwise-difference potential `(1 / 2) ∑ u, ∑ w, |v u - v w|` of a state vector. -/
@[expose] noncomputable def pairDiffPotential (v : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u, ∑ w, |v u - v w|

/-- The `ℓ∞ → ℓ∞` (equivalently left-action `ℓ₁ → ℓ₁`) operator norm `max_u ∑ v, |M u v|` of a
finite real matrix (`0` if the state space is empty). -/
@[expose] noncomputable def rowL1Norm (M : Matrix S S ℝ) : ℝ :=
  if h : (univ : Finset S).Nonempty then univ.sup' h fun u => ∑ v, |M u v| else 0

/-! #### Basic norm properties -/

theorem vecL1Norm_nonneg (v : S → ℝ) : 0 ≤ vecL1Norm v :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_vecL1Norm (v : S → ℝ) (u : S) : |v u| ≤ vecL1Norm v :=
  single_le_sum (f := fun s => |v s|) (fun _ _ => abs_nonneg _) (mem_univ u)

theorem vecL1Norm_add_le (v w : S → ℝ) :
    vecL1Norm (v + w) ≤ vecL1Norm v + vecL1Norm w := by
  rw [vecL1Norm, vecL1Norm, vecL1Norm, ← sum_add_distrib]
  exact sum_le_sum fun u _ => abs_add_le _ _

theorem vecL1Norm_smul (c : ℝ) (v : S → ℝ) :
    vecL1Norm (c • v) = |c| * vecL1Norm v := by
  rw [vecL1Norm, vecL1Norm, mul_sum]
  exact sum_congr rfl fun u _ => abs_mul c (v u)

theorem vecLInfNorm_nonneg (v : S → ℝ) : 0 ≤ vecLInfNorm v := by
  unfold vecLInfNorm
  split_ifs with h
  · obtain ⟨u, hu⟩ := h
    exact (abs_nonneg (v u)).trans (le_sup' (fun s => |v s|) hu)
  · exact le_rfl

theorem abs_le_vecLInfNorm (v : S → ℝ) (u : S) : |v u| ≤ vecLInfNorm v := by
  unfold vecLInfNorm
  have h : (univ : Finset S).Nonempty := ⟨u, mem_univ u⟩
  rw [dite_eq_left h]
  exact le_sup' (fun s => |v s|) (mem_univ u)

theorem vecLInfNorm_le_iff {v : S → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    vecLInfNorm v ≤ C ↔ ∀ u, |v u| ≤ C := by
  unfold vecLInfNorm
  split_ifs with h
  · rw [sup'_le_iff]
    exact ⟨fun hle u => hle u (mem_univ u), fun hle u _ => hle u⟩
  · refine ⟨fun _ u => absurd ⟨u, mem_univ u⟩ h, fun _ => hC⟩

theorem vecLInfNorm_le_vecL1Norm (v : S → ℝ) : vecLInfNorm v ≤ vecL1Norm v :=
  (vecLInfNorm_le_iff (vecL1Norm_nonneg v)).2 (abs_le_vecL1Norm v)

theorem osc_nonneg (v : S → ℝ) : 0 ≤ osc v := by
  unfold osc
  split_ifs with h
  · obtain ⟨u, hu⟩ := h
    linarith [inf'_le v hu, le_sup' v hu]
  · exact le_rfl

theorem abs_sub_le_osc (v : S → ℝ) (u w : S) : |v u - v w| ≤ osc v := by
  unfold osc
  have h : (univ : Finset S).Nonempty := ⟨u, mem_univ u⟩
  rw [dite_eq_left h]
  have hu1 : univ.inf' h v ≤ v u := inf'_le v (mem_univ u)
  have hu2 : v u ≤ univ.sup' h v := le_sup' v (mem_univ u)
  have hw1 : univ.inf' h v ≤ v w := inf'_le v (mem_univ w)
  have hw2 : v w ≤ univ.sup' h v := le_sup' v (mem_univ w)
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem osc_le_two_mul_vecLInfNorm (v : S → ℝ) : osc v ≤ 2 * vecLInfNorm v := by
  unfold osc
  split_ifs with h
  · obtain ⟨u, _, hu⟩ := exists_mem_eq_sup' h v
    obtain ⟨w, _, hw⟩ := exists_mem_eq_inf' h v
    rw [hu, hw]
    have h1 := abs_le_vecLInfNorm v u
    have h2 := abs_le_vecLInfNorm v w
    rw [abs_le] at h1 h2
    linarith
  · linarith [vecLInfNorm_nonneg v]

theorem osc_le_one_of_mem_Icc {v : S → ℝ} (hv : ∀ u, 0 ≤ v u ∧ v u ≤ 1) : osc v ≤ 1 := by
  unfold osc
  split_ifs with h
  · have hsup : univ.sup' h v ≤ 1 := sup'_le h v fun u _ => (hv u).2
    have hinf : 0 ≤ univ.inf' h v := le_inf' h v fun u _ => (hv u).1
    linarith
  · norm_num

theorem osc_fin_two (v : Fin 2 → ℝ) : osc v = |v 0 - v 1| := by
  have hne : (univ : Finset (Fin 2)).Nonempty := ⟨0, mem_univ 0⟩
  have huniv : (univ : Finset (Fin 2)) = {0, 1} := by
    ext i
    fin_cases i <;> simp
  unfold osc
  rw [dite_eq_left hne]
  have hsup : univ.sup' hne v = max (v 0) (v 1) := by
    refine le_antisymm ?_ ?_
    · refine sup'_le hne v fun i _ => ?_
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (le_sup' v (mem_univ 0)) (le_sup' v (mem_univ 1))
  have hinf : univ.inf' hne v = min (v 0) (v 1) := by
    refine le_antisymm ?_ ?_
    · exact le_min (inf'_le v (mem_univ 0)) (inf'_le v (mem_univ 1))
    · refine le_inf' hne v fun i _ => ?_
      fin_cases i
      · exact min_le_left _ _
      · exact min_le_right _ _
  rw [hsup, hinf]
  rcases le_total (v 0) (v 1) with h01 | h10
  · rw [max_eq_right h01, min_eq_left h01, abs_of_nonpos (sub_nonpos.2 h01)]
    ring
  · rw [max_eq_left h10, min_eq_right h10, abs_of_nonneg (sub_nonneg.2 h10)]

theorem pairDiffPotential_nonneg (v : S → ℝ) : 0 ≤ pairDiffPotential v :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem pairDiffPotential_add_le (v w : S → ℝ) :
    pairDiffPotential (v + w) ≤ pairDiffPotential v + pairDiffPotential w := by
  rw [pairDiffPotential, pairDiffPotential, pairDiffPotential, ← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (by norm_num)
  rw [← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have h : (v + w) u - (v + w) s = (v u - v s) + (w u - w s) := by simp; ring
  rw [h]
  exact abs_add_le _ _

theorem pairDiffPotential_smul (c : ℝ) (v : S → ℝ) :
    pairDiffPotential (c • v) = |c| * pairDiffPotential v := by
  rw [pairDiffPotential, pairDiffPotential]
  have h : ∑ u, ∑ w, |c * v u - c * v w| = |c| * ∑ u, ∑ w, |v u - v w| := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sub, abs_mul]
  simpa only [Pi.smul_apply, smul_eq_mul] using by rw [h]; ring

theorem pairDiffPotential_const (c : ℝ) : pairDiffPotential (fun _ : S => c) = 0 := by
  simp [pairDiffPotential]

theorem pairDiffPotential_add_const (c : ℝ) (v : S → ℝ) :
    pairDiffPotential (fun u => c + v u) = pairDiffPotential v := by
  simp [pairDiffPotential]

/-- The pairwise-difference potential is bounded by `(w - 1)` times the `ℓ¹` norm. -/
theorem pairDiffPotential_le_mul_vecL1Norm (v : S → ℝ) :
    pairDiffPotential v ≤ ((Fintype.card S - 1 : ℕ) : ℝ) * vecL1Norm v := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card S) with h0 | hpos
  · have : IsEmpty S := Fintype.card_eq_zero_iff.1 h0
    simp [pairDiffPotential, vecL1Norm]
  · rw [pairDiffPotential, vecL1Norm]
    have hdiag : ∑ u : S, ∑ w : S, |v u - v w| =
        ∑ u : S, ∑ w ∈ univ.erase u, |v u - v w| := by
      refine sum_congr rfl fun u _ => ?_
      rw [← add_sum_erase _ _ (mem_univ u), sub_self, abs_zero, zero_add]
    rw [hdiag]
    have hle : ∑ u : S, ∑ w ∈ univ.erase u, |v u - v w| ≤
        ∑ u : S, ∑ w ∈ univ.erase u, (|v u| + |v w|) :=
      sum_le_sum fun u _ => sum_le_sum fun w _ => abs_sub _ _
    have heval : ∑ u : S, ∑ w ∈ univ.erase u, (|v u| + |v w|) =
        2 * ((Fintype.card S - 1 : ℕ) : ℝ) * ∑ u : S, |v u| := by
      have h1 : ∀ u : S, ∑ w ∈ univ.erase u, |v u| = ((Fintype.card S - 1 : ℕ) : ℝ) * |v u| := by
        intro u
        rw [sum_const, card_erase_of_mem (mem_univ u), card_univ, nsmul_eq_mul]
      have h2 : ∑ u : S, ∑ w ∈ univ.erase u, |v w| =
          ((Fintype.card S - 1 : ℕ) : ℝ) * ∑ w : S, |v w| := by
        have hrew : ∀ u : S, ∑ w ∈ univ.erase u, |v w| =
            ∑ w : S, if w ≠ u then |v w| else 0 := fun u => by
          rw [← sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext w
          simp [mem_erase]
        simp_rw [hrew]
        rw [sum_comm]
        have hcol : ∀ w : S, (∑ u : S, if w ≠ u then |v w| else 0) =
            ((Fintype.card S - 1 : ℕ) : ℝ) * |v w| := fun w => by
          rw [← sum_filter]
          have hf : (univ.filter fun u : S => w ≠ u) = univ.erase w := by
            ext u
            simp [mem_erase, ne_comm]
          rw [hf, sum_const, card_erase_of_mem (mem_univ w), card_univ, nsmul_eq_mul]
        simp_rw [hcol]
        rw [← mul_sum]
      simp_rw [sum_add_distrib, h1]
      rw [h2, ← mul_sum]
      ring
    linarith

/-- For a `{0, 1}`-valued indicator of `E : Finset S`, the pairwise-difference potential equals
`#E * (w - #E)`. -/
theorem pairDiffPotential_indicator [DecidableEq S] (E : Finset S) :
    pairDiffPotential (fun u : S => if u ∈ E then (1 : ℝ) else 0) =
      (#E : ℝ) * ((Fintype.card S - #E : ℕ) : ℝ) := by
  rw [pairDiffPotential]
  have hinner : ∀ u : S,
      ∑ w : S, |(if u ∈ E then (1 : ℝ) else 0) - (if w ∈ E then (1 : ℝ) else 0)| =
        if u ∈ E then ((Fintype.card S - #E : ℕ) : ℝ) else (#E : ℝ) := by
    intro u
    by_cases hu : u ∈ E
    · simp only [ite_eq_left hu]
      have hrew : ∀ w : S, |(1 : ℝ) - (if w ∈ E then 1 else 0)| = if w ∉ E then 1 else 0 := by
        intro w
        by_cases hw : w ∈ E <;> simp [hw]
      simp_rw [hrew, ← sum_filter]
      rw [sum_const, nsmul_eq_mul, mul_one]
      have hc : #(univ.filter fun w : S => w ∉ E) = Fintype.card S - #E := by
        have h := card_filter_add_card_filter_not (s := (univ : Finset S)) (p := (· ∈ E))
        have heq : (univ.filter fun w : S => w ∈ E) = E := by ext w; simp
        rw [heq, card_univ] at h
        omega
      rw [hc]
    · simp only [ite_eq_right hu]
      have hrew : ∀ w : S, |(0 : ℝ) - (if w ∈ E then 1 else 0)| = if w ∈ E then 1 else 0 := by
        intro w
        by_cases hw : w ∈ E <;> simp [hw]
      simp_rw [hrew, ← sum_filter]
      have heq : (univ.filter fun w : S => w ∈ E) = E := by ext w; simp
      rw [heq, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hinner]
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset S) (· ∈ E)
    (fun u => if u ∈ E then ((Fintype.card S - #E : ℕ) : ℝ) else (#E : ℝ))
  have hE : (univ.filter fun u : S => u ∈ E) = E := by ext u; simp
  have hEc : #(univ.filter fun u : S => u ∉ E) = Fintype.card S - #E := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset S)) (p := (· ∈ E))
    rw [hE, card_univ] at h
    omega
  rw [← hsplit]
  have s1 : ∑ u ∈ univ.filter (· ∈ E),
      (if u ∈ E then ((Fintype.card S - #E : ℕ) : ℝ) else (#E : ℝ)) =
      (#E : ℝ) * ((Fintype.card S - #E : ℕ) : ℝ) := by
    rw [hE, sum_congr rfl (fun u hu => ite_eq_left hu), sum_const, nsmul_eq_mul]
  have s2 : ∑ u ∈ univ.filter (· ∉ E),
      (if u ∈ E then ((Fintype.card S - #E : ℕ) : ℝ) else (#E : ℝ)) =
      ((Fintype.card S - #E : ℕ) : ℝ) * (#E : ℝ) := by
    rw [sum_congr rfl (fun u hu => ite_eq_right (mem_filter.1 hu).2), sum_const, hEc, nsmul_eq_mul]
  rw [s1, s2]
  ring

/-- For a Boolean predicate `g : S → Bool` read as `0`/`1`, the pairwise-difference potential is
at most `|S|² / 4`. -/
theorem pairDiffPotential_bitVal_le (g : S → Bool) :
    pairDiffPotential (fun u => Cslib.BitString.bitVal ℝ (g u)) ≤
      (Fintype.card S : ℝ) ^ 2 / 4 := by
  classical
  let E : Finset S := univ.filter fun u => g u = true
  have hfun : (fun u => Cslib.BitString.bitVal ℝ (g u)) =
      (fun u => if u ∈ E then (1 : ℝ) else 0) := by
    funext u
    cases hg : g u <;> simp [E, Cslib.BitString.bitVal, hg]
  rw [hfun, pairDiffPotential_indicator]
  have hle : #E ≤ Fintype.card S := card_le_univ E
  have hcast : ((Fintype.card S - #E : ℕ) : ℝ) = (Fintype.card S : ℝ) - (#E : ℝ) :=
    Nat.cast_sub hle
  rw [hcast]
  nlinarith [sq_nonneg ((Fintype.card S : ℝ) - 2 * (#E : ℝ))]

/-! #### Properties of the layered operator norm `rowL1Norm` -/

theorem rowL1Norm_nonneg (M : Matrix S S ℝ) : 0 ≤ rowL1Norm M := by
  unfold rowL1Norm
  split_ifs with h
  · obtain ⟨u, hu⟩ := h
    exact (sum_nonneg fun _ _ => abs_nonneg _).trans
      (le_sup' (fun s => ∑ v, |M s v|) hu)
  · exact le_rfl

theorem sum_abs_row_le_rowL1Norm (M : Matrix S S ℝ) (u : S) :
    ∑ v, |M u v| ≤ rowL1Norm M := by
  unfold rowL1Norm
  have h : (univ : Finset S).Nonempty := ⟨u, mem_univ u⟩
  rw [dite_eq_left h]
  exact le_sup' (fun s => ∑ v, |M s v|) (mem_univ u)

theorem rowL1Norm_le_iff {M : Matrix S S ℝ} {C : ℝ} (hC : 0 ≤ C) :
    rowL1Norm M ≤ C ↔ ∀ u, ∑ v, |M u v| ≤ C := by
  unfold rowL1Norm
  split_ifs with h
  · rw [sup'_le_iff]
    exact ⟨fun hle u => hle u (mem_univ u), fun hle u _ => hle u⟩
  · refine ⟨fun _ u => absurd ⟨u, mem_univ u⟩ h, fun _ => hC⟩

theorem rowL1Norm_zero : rowL1Norm (0 : Matrix S S ℝ) = 0 := by
  refine le_antisymm ?_ (rowL1Norm_nonneg _)
  exact (rowL1Norm_le_iff le_rfl).2 fun _ => by simp

theorem rowL1Norm_one_le [DecidableEq S] : rowL1Norm (1 : Matrix S S ℝ) ≤ 1 := by
  refine (rowL1Norm_le_iff zero_le_one).2 fun u => ?_
  rw [sum_eq_single u]
  · simp
  · intro v _ hv
    simp [hv.symm]
  · intro hu
    exact absurd (mem_univ u) hu

theorem rowL1Norm_add_le (M N : Matrix S S ℝ) :
    rowL1Norm (M + N) ≤ rowL1Norm M + rowL1Norm N := by
  refine (rowL1Norm_le_iff (add_nonneg (rowL1Norm_nonneg M) (rowL1Norm_nonneg N))).2 fun u => ?_
  calc ∑ v, |(M + N) u v|
      ≤ ∑ v, (|M u v| + |N u v|) := sum_le_sum fun v _ => abs_add_le _ _
    _ = ∑ v, |M u v| + ∑ v, |N u v| := sum_add_distrib
    _ ≤ rowL1Norm M + rowL1Norm N :=
        add_le_add (sum_abs_row_le_rowL1Norm M u) (sum_abs_row_le_rowL1Norm N u)

theorem rowL1Norm_smul (c : ℝ) (M : Matrix S S ℝ) :
    rowL1Norm (c • M) = |c| * rowL1Norm M := by
  refine le_antisymm ?_ ?_
  · refine (rowL1Norm_le_iff (mul_nonneg (abs_nonneg c) (rowL1Norm_nonneg M))).2 fun u => ?_
    calc ∑ v, |(c • M) u v|
        = |c| * ∑ v, |M u v| := by
          rw [mul_sum]
          exact sum_congr rfl fun v _ => abs_mul c (M u v)
      _ ≤ |c| * rowL1Norm M :=
          mul_le_mul_of_nonneg_left (sum_abs_row_le_rowL1Norm M u) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [rowL1Norm_zero]
    · have hpos : 0 < |c| := abs_pos.2 hc
      rw [← le_div_iff₀' hpos]
      refine (rowL1Norm_le_iff (div_nonneg (rowL1Norm_nonneg _) hpos.le)).2 fun u => ?_
      rw [le_div_iff₀' hpos]
      calc |c| * ∑ v, |M u v|
          = ∑ v, |(c • M) u v| := by
            rw [mul_sum]
            exact sum_congr rfl fun v _ => (abs_mul c (M u v)).symm
        _ ≤ rowL1Norm (c • M) := sum_abs_row_le_rowL1Norm (c • M) u

/-- **Submultiplicativity** of the layered operator norm `rowL1Norm`. -/
theorem rowL1Norm_mul_le (M N : Matrix S S ℝ) :
    rowL1Norm (M * N) ≤ rowL1Norm M * rowL1Norm N := by
  refine (rowL1Norm_le_iff (mul_nonneg (rowL1Norm_nonneg M) (rowL1Norm_nonneg N))).2 fun u => ?_
  calc ∑ v, |(M * N) u v|
      = ∑ v, |∑ s, M u s * N s v| := by simp only [Matrix.mul_apply]
    _ ≤ ∑ v, ∑ s, |M u s| * |N s v| :=
        sum_le_sum fun v _ => (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ = ∑ s, |M u s| * ∑ v, |N s v| := by
        rw [sum_comm]
        simp only [mul_sum]
    _ ≤ ∑ s, |M u s| * rowL1Norm N :=
        sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (sum_abs_row_le_rowL1Norm N s) (abs_nonneg _)
    _ = (∑ s, |M u s|) * rowL1Norm N := (sum_mul _ _ _).symm
    _ ≤ rowL1Norm M * rowL1Norm N :=
        mul_le_mul_of_nonneg_right (sum_abs_row_le_rowL1Norm M u) (rowL1Norm_nonneg N)

/-- `rowL1Norm` is the `ℓ∞ → ℓ∞` operator norm on right-multiplied state vectors. -/
theorem vecLInfNorm_mulVec_le (M : Matrix S S ℝ) (v : S → ℝ) :
    vecLInfNorm (M *ᵥ v) ≤ rowL1Norm M * vecLInfNorm v := by
  refine (vecLInfNorm_le_iff (mul_nonneg (rowL1Norm_nonneg M) (vecLInfNorm_nonneg v))).2 fun u => ?_
  calc |(M *ᵥ v) u|
      = |∑ s, M u s * v s| := rfl
    _ ≤ ∑ s, |M u s| * |v s| := (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ ≤ ∑ s, |M u s| * vecLInfNorm v :=
        sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (abs_le_vecLInfNorm v s) (abs_nonneg _)
    _ = (∑ s, |M u s|) * vecLInfNorm v := (sum_mul _ _ _).symm
    _ ≤ rowL1Norm M * vecLInfNorm v :=
        mul_le_mul_of_nonneg_right (sum_abs_row_le_rowL1Norm M u) (vecLInfNorm_nonneg v)

/-- `rowL1Norm` is also the left-action `ℓ₁ → ℓ₁` operator norm on state distributions. -/
theorem vecL1Norm_vecMul_le (μ : S → ℝ) (M : Matrix S S ℝ) :
    vecL1Norm (μ ᵥ* M) ≤ vecL1Norm μ * rowL1Norm M := by
  calc ∑ v, |(μ ᵥ* M) v|
      = ∑ v, |∑ u, μ u * M u v| := rfl
    _ ≤ ∑ v, ∑ u, |μ u| * |M u v| :=
        sum_le_sum fun v _ => (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ = ∑ u, |μ u| * ∑ v, |M u v| := by
        rw [sum_comm]
        simp only [mul_sum]
    _ ≤ ∑ u, |μ u| * rowL1Norm M :=
        sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (sum_abs_row_le_rowL1Norm M u) (abs_nonneg _)
    _ = vecL1Norm μ * rowL1Norm M := (sum_mul _ _ _).symm

/-- Every row-stochastic matrix has `rowL1Norm ≤ 1`. -/
theorem rowL1Norm_le_one_of_mem_rowStochastic [DecidableEq S] {M : Matrix S S ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ S) : rowL1Norm M ≤ 1 := by
  refine (rowL1Norm_le_iff zero_le_one).2 fun u => ?_
  have hnn : ∀ v, |M u v| = M u v := fun v => abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hM)
  simp_rw [hnn]
  exact (Matrix.sum_row_of_mem_rowStochastic hM u).le

/-- Nonnegative entrywise dominance preserves `rowL1Norm`. -/
theorem rowL1Norm_le_of_nonneg_le {M N : Matrix S S ℝ}
    (hM : ∀ u v, 0 ≤ M u v) (hle : ∀ u v, M u v ≤ N u v) :
    rowL1Norm M ≤ rowL1Norm N := by
  refine (rowL1Norm_le_iff (rowL1Norm_nonneg N)).2 fun u => ?_
  calc ∑ v, |M u v|
      = ∑ v, M u v := sum_congr rfl fun v _ => abs_of_nonneg (hM u v)
    _ ≤ ∑ v, |N u v| := sum_le_sum fun v _ => (hle u v).trans (le_abs_self _)
    _ ≤ rowL1Norm N := sum_abs_row_le_rowL1Norm N u

/-! #### Threshold-layer (Choquet) decomposition of finite state vectors -/

/-- **Threshold-layer decomposition**: every real vector `q : S → ℝ` on a finite state space
decomposes into a constant offset plus a nonnegative linear combination of `{0, 1}`-valued
threshold indicators whose weights sum to `osc q` and which preserves every pairwise distance
`|q u - q v|` identically. -/
theorem exists_threshold_decomp [DecidableEq S] (q : S → ℝ) :
    ∃ (c₀ : ℝ) (m : ℕ) (δ : Fin m → ℝ) (E : Fin m → Finset S),
      (∀ r, 0 ≤ δ r) ∧
      (∑ r, δ r = osc q) ∧
      (∀ u, q u = c₀ + ∑ r, δ r * (if u ∈ E r then 1 else 0)) ∧
      (∀ u v, |q u - q v| =
        ∑ r, δ r * |(if u ∈ E r then (1 : ℝ) else 0) - (if v ∈ E r then 1 else 0)|) := by
  suffices h : ∀ (k : ℕ) (q : S → ℝ), #(univ.image q) ≤ k →
      ∃ (c₀ : ℝ) (m : ℕ) (δ : Fin m → ℝ) (E : Fin m → Finset S),
        (∀ r, 0 ≤ δ r) ∧
        (∑ r, δ r = osc q) ∧
        (∀ u, q u = c₀ + ∑ r, δ r * (if u ∈ E r then 1 else 0)) ∧
        (∀ u v, |q u - q v| =
          ∑ r, δ r * |(if u ∈ E r then (1 : ℝ) else 0) - (if v ∈ E r then 1 else 0)|) from
    h #(univ.image q) q le_rfl
  intro k
  induction k with
  | zero =>
    intro q hq
    have hempty : (univ : Finset S) = ∅ := by
      by_contra hne
      have hpos : 0 < #(univ.image q) :=
        card_pos.2 ((nonempty_iff_ne_empty.2 hne).image q)
      omega
    have hnotne : ¬ (univ : Finset S).Nonempty := by simp [hempty]
    refine ⟨0, 0, Fin.elim0, Fin.elim0, fun r => r.elim0, ?_, fun u => ?_, fun u => ?_⟩
    · simp [osc, hnotne]
    · exact absurd ⟨u, mem_univ u⟩ hnotne
    · exact absurd ⟨u, mem_univ u⟩ hnotne
  | succ k ih =>
    intro q hq
    by_cases hne : (univ : Finset S).Nonempty
    · set M := univ.sup' hne q
      set m₀ := univ.inf' hne q
      by_cases hconst : M = m₀
      · refine ⟨M, 0, Fin.elim0, Fin.elim0, fun r => r.elim0, ?_, fun u => ?_, fun u v => ?_⟩
        · simp [osc, hne, M, m₀, hconst]
        · have h1 : q u ≤ M := le_sup' q (mem_univ u)
          have h2 : m₀ ≤ q u := inf'_le q (mem_univ u)
          simp only [Finset.univ_eq_empty, sum_empty, add_zero]
          linarith
        · have h1 : q u ≤ M := le_sup' q (mem_univ u)
          have h2 : m₀ ≤ q u := inf'_le q (mem_univ u)
          have h3 : q v ≤ M := le_sup' q (mem_univ v)
          have h4 : m₀ ≤ q v := inf'_le q (mem_univ v)
          simp only [Finset.univ_eq_empty, sum_empty]
          have : q u = q v := by linarith
          simp [this]
      · set E₀ : Finset S := univ.filter fun u => q u = M
        have hlt : m₀ < M := lt_of_le_of_ne (by
          obtain ⟨u, hu⟩ := hne
          exact (inf'_le q hu).trans (le_sup' q hu)) (Ne.symm hconst)
        obtain ⟨u_min, _, hu_min⟩ := exists_mem_eq_inf' hne q
        have hcomp_ne : (univ \ E₀).Nonempty := by
          refine ⟨u_min, mem_sdiff.2 ⟨mem_univ _, ?_⟩⟩
          simp only [E₀, mem_filter, mem_univ, true_and]
          linarith
        set M' := (univ \ E₀).sup' hcomp_ne q
        have hM'_lt : M' < M := by
          rw [sup'_lt_iff]
          intro u hu
          have hneM : q u ≠ M := by
            have := (mem_sdiff.1 hu).2
            simpa only [E₀, mem_filter, mem_univ, true_and] using this
          exact lt_of_le_of_ne (le_sup' q (mem_univ u)) hneM
        have hm₀_le_M' : m₀ ≤ M' := by
          have : u_min ∈ univ \ E₀ := mem_sdiff.2 ⟨mem_univ _, by
            simp only [E₀, mem_filter, mem_univ, true_and]
            linarith⟩
          dsimp only [m₀, M']
          rw [hu_min]
          exact le_sup' q this
        set δ₀ := M - M'
        have hδ₀ : 0 ≤ δ₀ := sub_nonneg.2 hM'_lt.le
        set q' : S → ℝ := fun u => if u ∈ E₀ then M' else q u
        have hq'_le : ∀ u, q' u ≤ M' := fun u => by
          dsimp only [q']
          split_ifs with hu
          · exact le_rfl
          · exact le_sup' q (mem_sdiff.2 ⟨mem_univ u, hu⟩)
        have hq'_sub : univ.image q' ⊆ (univ.image q).erase M := by
          intro y hy
          obtain ⟨u, _, rfl⟩ := mem_image.1 hy
          refine mem_erase.2 ⟨ne_of_lt ((hq'_le u).trans_lt hM'_lt), ?_⟩
          dsimp only [q']
          split_ifs with hu
          · obtain ⟨w, hw, hwM'⟩ := exists_mem_eq_sup' hcomp_ne q
            exact mem_image.2 ⟨w, mem_univ w, hwM'.symm⟩
          · exact mem_image.2 ⟨u, mem_univ u, rfl⟩
        have hM_mem : M ∈ univ.image q := by
          obtain ⟨w, _, hwM⟩ := exists_mem_eq_sup' hne q
          exact mem_image.2 ⟨w, mem_univ w, hwM.symm⟩
        have hcard' : #(univ.image q') ≤ k := by
          have h1 := card_le_card hq'_sub
          rw [card_erase_of_mem hM_mem] at h1
          omega
        have hsup' : univ.sup' hne q' = M' := by
          refine le_antisymm (sup'_le hne q' fun u _ => hq'_le u) ?_
          obtain ⟨w, hw, hwM'⟩ := exists_mem_eq_sup' hcomp_ne q
          have hwnot : w ∉ E₀ := (mem_sdiff.1 hw).2
          have hqw : q' w = M' := by
            dsimp only [q', M']
            rw [ite_eq_right hwnot, ← hwM']
          rw [← hqw]
          exact le_sup' q' (mem_univ w)
        have hinf' : univ.inf' hne q' = m₀ := by
          refine le_antisymm ?_ ?_
          · have hwnot : u_min ∉ E₀ := by
              simp only [E₀, mem_filter, mem_univ, true_and]
              linarith
            have hqmin : q' u_min = m₀ := by
              dsimp only [q', m₀]
              rw [ite_eq_right hwnot, ← hu_min]
            rw [← hqmin]
            exact inf'_le q' (mem_univ u_min)
          · refine le_inf' hne q' fun u _ => ?_
            dsimp only [q']
            split_ifs with hu
            · exact hm₀_le_M'
            · exact inf'_le q (mem_univ u)
        have hosc' : osc q' = M' - m₀ := by
          unfold osc
          rw [dite_eq_left hne, hsup', hinf']
        obtain ⟨c₀, m, δ, E, hδ, hsum, hrep, habs⟩ := ih q' hcard'
        refine ⟨c₀, m + 1, Fin.cons δ₀ δ, Fin.cons E₀ E, ?_, ?_, ?_, ?_⟩
        · intro r
          refine Fin.cases hδ₀ hδ r
        · rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          rw [hsum, hosc']
          unfold osc
          rw [dite_eq_left hne]
          dsimp only [δ₀, M, m₀]
          ring
        · intro u
          rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero]
          simp only [Fin.cons_succ]
          have hru := hrep u
          by_cases hu : u ∈ E₀
          · have hqu : q u = M := (mem_filter.1 hu).2
            have hq'u : q' u = M' := ite_eq_left hu
            rw [ite_eq_left hu, mul_one, hqu]
            linarith
          · have hq'u : q' u = q u := ite_eq_right hu
            rw [ite_eq_right hu, mul_zero, zero_add]
            linarith
        · intro u v
          rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero]
          simp only [Fin.cons_succ, ← habs u v]
          by_cases hu : u ∈ E₀ <;> by_cases hv : v ∈ E₀
          · have hqu : q u = M := (mem_filter.1 hu).2
            have hqv : q v = M := (mem_filter.1 hv).2
            simp [q', hu, hv, hqu, hqv]
          · have hqu : q u = M := (mem_filter.1 hu).2
            have hqv_le : q v ≤ M' := le_sup' q (mem_sdiff.2 ⟨mem_univ v, hv⟩)
            have hq'u : q' u = M' := ite_eq_left hu
            have hq'v : q' v = q v := ite_eq_right hv
            rw [ite_eq_left hu, ite_eq_right hv, sub_zero, abs_one, mul_one, hqu, hq'u, hq'v,
              abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            dsimp only [δ₀]
            ring
          · have hqv : q v = M := (mem_filter.1 hv).2
            have hqu_le : q u ≤ M' := le_sup' q (mem_sdiff.2 ⟨mem_univ u, hu⟩)
            have hq'u : q' u = q u := ite_eq_right hu
            have hq'v : q' v = M' := ite_eq_left hv
            rw [ite_eq_right hu, ite_eq_left hv, zero_sub, abs_neg, abs_one, mul_one, hqv, hq'u,
              hq'v, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            dsimp only [δ₀]
            ring
          · simp [q', hu, hv]
    · refine ⟨0, 0, Fin.elim0, Fin.elim0, fun r => r.elim0, ?_, fun u => ?_, fun u => ?_⟩
      · simp [osc, hne]
      · exact absurd ⟨u, mem_univ u⟩ hne
      · exact absurd ⟨u, mem_univ u⟩ hne

end Cslib.BranchingPrograms

/-! ### Layered transition-matrix representation of read-once branching programs -/

namespace Cslib.BranchingPrograms.ReadOnceProgram

open Finset Matrix Cslib.BitString
open scoped BigOperators

section Slicing

variable {L : ℕ} {S X : Type*}

/-- The prefix sub-program consisting of the first `m` layers (`m ≤ L`). -/
@[expose] def take (P : ReadOnceProgram L S X) (m : ℕ) (hm : m ≤ L) :
    ReadOnceProgram m S X where
  start := P.start
  step i := P.step (i.castLE hm)
  accept := P.accept

/-- The suffix sub-program starting at layer `m` (`m ≤ L`) from start state `s`. -/
@[expose] def drop (P : ReadOnceProgram L S X) (m : ℕ) (hm : m ≤ L) (s : S) :
    ReadOnceProgram (L - m) S X where
  start := s
  step i := P.step ⟨m + i.val, by omega⟩
  accept := P.accept

/-- The left half of a program of length `m + n`. -/
@[expose] def leftHalf {m n : ℕ} (P : ReadOnceProgram (m + n) S X) :
    ReadOnceProgram m S X where
  start := P.start
  step i := P.step (Fin.castAdd n i)
  accept := P.accept

/-- The right half of a program of length `m + n`, starting from state `s`. -/
@[expose] def rightHalf {m n : ℕ} (P : ReadOnceProgram (m + n) S X) (s : S) :
    ReadOnceProgram n S X where
  start := s
  step i := P.step (Fin.natAdd m i)
  accept := P.accept

/-- The tail sub-program obtained by removing layer `0`, starting from state `s`. -/
@[expose] def tailProg (P : ReadOnceProgram (L + 1) S X) (s : S) :
    ReadOnceProgram L S X where
  start := s
  step i := P.step i.succ
  accept := P.accept

/-- The program with the same transitions and start state as `P` that accepts states in `E`. -/
@[expose] def withAccept [DecidableEq S] (P : ReadOnceProgram L S X) (E : Finset S) :
    ReadOnceProgram L S X where
  start := P.start
  step := P.step
  accept s := decide (s ∈ E)

/-- The program with the same transitions and acceptance predicate as `P` starting from `s`. -/
@[expose] def withStart (P : ReadOnceProgram L S X) (s : S) :
    ReadOnceProgram L S X where
  start := s
  step := P.step
  accept := P.accept

end Slicing

section Matrices

variable {L : ℕ} {S : Type*} [DecidableEq S]

/-- The deterministic transition matrix at layer `i` on input bit `b`: entry `(u, v)` is `1`
if `P.step i u b = v` and `0` otherwise. -/
@[expose] def layerMatrix (P : ReadOnceProgram L S Bool) (i : Fin L) (b : Bool) :
    Matrix S S ℝ :=
  fun u v => if P.step i u b = v then 1 else 0

/-- The uniform-bit average transition matrix at layer `i`:
`A_i = (1 / 2) • (M_i(false) + M_i(true))`. -/
@[expose] noncomputable def avgMatrix (P : ReadOnceProgram L S Bool) (i : Fin L) :
    Matrix S S ℝ :=
  (1 / 2 : ℝ) • (P.layerMatrix i false + P.layerMatrix i true)

/-- The signed difference (Fourier degree-1) transition matrix at layer `i`:
`D_i = (1 / 2) • (M_i(false) - M_i(true))`. -/
@[expose] noncomputable def diffMatrix (P : ReadOnceProgram L S Bool) (i : Fin L) :
    Matrix S S ℝ :=
  (1 / 2 : ℝ) • (P.layerMatrix i false - P.layerMatrix i true)

/-- Single-layer Fourier decomposition: `M_i(b) = A_i + signVal b • D_i`. -/
theorem layerMatrix_eq_avg_add_signVal_smul_diff (P : ReadOnceProgram L S Bool)
    (i : Fin L) (b : Bool) :
    P.layerMatrix i b = P.avgMatrix i + signVal b • P.diffMatrix i := by
  ext u v
  cases b <;> simp only [avgMatrix, diffMatrix, signVal_false, signVal_true, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem layerMatrix_nonneg (P : ReadOnceProgram L S Bool) (i : Fin L) (b : Bool) (u v : S) :
    0 ≤ P.layerMatrix i b u v := by
  unfold layerMatrix
  split_ifs <;> norm_num

theorem avgMatrix_nonneg (P : ReadOnceProgram L S Bool) (i : Fin L) (u v : S) :
    0 ≤ P.avgMatrix i u v := by
  simp only [avgMatrix, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact mul_nonneg (by norm_num)
    (add_nonneg (P.layerMatrix_nonneg i false u v) (P.layerMatrix_nonneg i true u v))

variable [Fintype S]

/-- The layered transition matrix of `P` on input `x : Fin L → Bool`: the ordered product
`M_0(x 0) * M_1(x 1) * ⋯ * M_{L - 1}(x (L - 1))`. -/
@[expose] def transitionMatrix (P : ReadOnceProgram L S Bool) (x : Fin L → Bool) :
    Matrix S S ℝ :=
  (List.ofFn fun i : Fin L => P.layerMatrix i (x i)).prod

/-- The Fourier matrix coefficient of `P` on coordinate subset `T : Finset (Fin L)`: the ordered
product with `D_i` at layers `i ∈ T` and `A_i` at layers `i ∉ T`. -/
@[expose] noncomputable def fourierMatrix (P : ReadOnceProgram L S Bool) (T : Finset (Fin L)) :
    Matrix S S ℝ :=
  (List.ofFn fun i : Fin L => if i ∈ T then P.diffMatrix i else P.avgMatrix i).prod

/-- The uniform random-walk transition matrix of `P`: the product `A_0 * A_1 * ⋯ * A_{L - 1}`. -/
@[expose] noncomputable def avgWalkMatrix (P : ReadOnceProgram L S Bool) : Matrix S S ℝ :=
  (List.ofFn P.avgMatrix).prod

@[simp] theorem fourierMatrix_empty (P : ReadOnceProgram L S Bool) :
    P.fourierMatrix ∅ = P.avgWalkMatrix := by
  simp [fourierMatrix, avgWalkMatrix]

theorem layerMatrix_mulVec (P : ReadOnceProgram L S Bool) (i : Fin L) (b : Bool)
    (g : S → ℝ) (u : S) :
    (P.layerMatrix i b *ᵥ g) u = g (P.step i u b) := by
  simp only [mulVec, dotProduct, layerMatrix, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true]

theorem avgMatrix_mulVec (P : ReadOnceProgram L S Bool) (i : Fin L) (g : S → ℝ) (u : S) :
    (P.avgMatrix i *ᵥ g) u = (g (P.step i u false) + g (P.step i u true)) / 2 := by
  rw [avgMatrix, smul_mulVec, add_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    layerMatrix_mulVec, layerMatrix_mulVec]
  ring

theorem diffMatrix_mulVec (P : ReadOnceProgram L S Bool) (i : Fin L) (g : S → ℝ) (u : S) :
    (P.diffMatrix i *ᵥ g) u = (g (P.step i u false) - g (P.step i u true)) / 2 := by
  rw [diffMatrix, smul_mulVec, sub_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    layerMatrix_mulVec, layerMatrix_mulVec]
  ring

theorem sum_row_layerMatrix (P : ReadOnceProgram L S Bool) (i : Fin L) (b : Bool) (u : S) :
    ∑ v, P.layerMatrix i b u v = 1 := by
  simp [layerMatrix]

theorem sum_row_avgMatrix (P : ReadOnceProgram L S Bool) (i : Fin L) (u : S) :
    ∑ v, P.avgMatrix i u v = 1 := by
  simp only [avgMatrix, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ← mul_sum,
    sum_add_distrib, sum_row_layerMatrix]
  norm_num

theorem avgMatrix_mem_rowStochastic (P : ReadOnceProgram L S Bool) (i : Fin L) :
    P.avgMatrix i ∈ Matrix.rowStochastic ℝ S := by
  refine ⟨fun u v => P.avgMatrix_nonneg i u v, funext fun u => ?_⟩
  simpa only [mulVec, dotProduct, Pi.one_apply, mul_one] using P.sum_row_avgMatrix i u

theorem rowL1Norm_avgMatrix_le_one (P : ReadOnceProgram L S Bool) (i : Fin L) :
    rowL1Norm (P.avgMatrix i) ≤ 1 :=
  rowL1Norm_le_one_of_mem_rowStochastic (P.avgMatrix_mem_rowStochastic i)

theorem diffMatrix_mulVec_one (P : ReadOnceProgram L S Bool) (i : Fin L) :
    P.diffMatrix i *ᵥ 1 = 0 := by
  funext u
  rw [diffMatrix_mulVec]
  simp

theorem rowL1Norm_diffMatrix_le_one (P : ReadOnceProgram L S Bool) (i : Fin L) :
    rowL1Norm (P.diffMatrix i) ≤ 1 := by
  refine (rowL1Norm_le_iff zero_le_one).2 fun u => ?_
  calc ∑ v, |P.diffMatrix i u v|
      = ∑ v, |(1 / 2 : ℝ) * (P.layerMatrix i false u v - P.layerMatrix i true u v)| := rfl
    _ ≤ ∑ v, (1 / 2 : ℝ) * (P.layerMatrix i false u v + P.layerMatrix i true u v) := by
        refine sum_le_sum fun v _ => ?_
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc |P.layerMatrix i false u v - P.layerMatrix i true u v|
            ≤ |P.layerMatrix i false u v| + |P.layerMatrix i true u v| := abs_sub _ _
          _ = P.layerMatrix i false u v + P.layerMatrix i true u v := by
              rw [abs_of_nonneg (P.layerMatrix_nonneg i false u v),
                abs_of_nonneg (P.layerMatrix_nonneg i true u v)]
    _ = ∑ v, P.avgMatrix i u v := rfl
    _ = 1 := P.sum_row_avgMatrix i u

/-- The uniform random-walk transition matrix has nonnegative entries. -/
theorem avgWalkMatrix_nonneg : ∀ {L : ℕ} (P : ReadOnceProgram L S Bool) (u v : S),
    0 ≤ P.avgWalkMatrix u v
  | 0, P, u, v => by
    simp only [avgWalkMatrix, List.ofFn_zero, List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | L + 1, P, u, v => by
    rw [avgWalkMatrix, List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    refine sum_nonneg fun s _ =>
      mul_nonneg (P.avgMatrix_nonneg 0 u s) (avgWalkMatrix_nonneg (P.tailProg P.start) s v)

/-- Every row of the uniform random-walk transition matrix sums to `1`. -/
theorem sum_row_avgWalkMatrix : ∀ {L : ℕ} (P : ReadOnceProgram L S Bool) (u : S),
    ∑ v, P.avgWalkMatrix u v = 1
  | 0, P, u => by
    simp [avgWalkMatrix, Matrix.one_apply]
  | L + 1, P, u => by
    rw [avgWalkMatrix, List.ofFn_succ, List.prod_cons]
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    have htail : ∀ s, ∑ v, (P.tailProg P.start).avgWalkMatrix s v = 1 :=
      fun s => sum_row_avgWalkMatrix (P.tailProg P.start) s
    simp_rw [← mul_sum]
    have hrew : ∀ s, ∑ v, (List.ofFn fun i : Fin L => P.avgMatrix i.succ).prod s v = 1 :=
      htail
    simp_rw [hrew, mul_one]
    exact P.sum_row_avgMatrix 0 u

theorem avgWalkMatrix_mem_rowStochastic (P : ReadOnceProgram L S Bool) :
    P.avgWalkMatrix ∈ Matrix.rowStochastic ℝ S := by
  refine ⟨fun u v => P.avgWalkMatrix_nonneg u v, funext fun u => ?_⟩
  simpa only [mulVec, dotProduct, Pi.one_apply, mul_one] using P.sum_row_avgWalkMatrix u

theorem rowL1Norm_avgWalkMatrix_le_one (P : ReadOnceProgram L S Bool) :
    rowL1Norm P.avgWalkMatrix ≤ 1 :=
  rowL1Norm_le_one_of_mem_rowStochastic P.avgWalkMatrix_mem_rowStochastic

/-- Right-multiplying the layered transition matrix by any state vector `g` evaluates `g` at
the state reached by folding `P.step` along `x`. -/
theorem transitionMatrix_mulVec : ∀ {L : ℕ} (P : ReadOnceProgram L S Bool)
    (x : Fin L → Bool) (g : S → ℝ) (u : S),
    (P.transitionMatrix x *ᵥ g) u = g (Fin.foldl L (fun s i => P.step i s (x i)) u)
  | 0, P, x, g, u => by
    simp [transitionMatrix, Fin.foldl_zero]
  | L + 1, P, x, g, u => by
    rw [transitionMatrix, List.ofFn_succ, List.prod_cons, ← mulVec_mulVec, layerMatrix_mulVec,
      Fin.foldl_succ]
    exact transitionMatrix_mulVec (P.tailProg P.start) (Fin.tail x) g (P.step 0 u (x 0))

/-- Starting at `P.start`, `(P.transitionMatrix x *ᵥ g) P.start = g (P.finalState x)`. -/
theorem transitionMatrix_mulVec_start (P : ReadOnceProgram L S Bool) (x : Fin L → Bool)
    (g : S → ℝ) :
    (P.transitionMatrix x *ᵥ g) P.start = g (P.finalState x) :=
  P.transitionMatrix_mulVec x g P.start

/-- Entry `(u, v)` of `P.transitionMatrix x` is `1` iff running `P` from `u` on `x` ends at
`v`. -/
theorem transitionMatrix_apply (P : ReadOnceProgram L S Bool) (x : Fin L → Bool) (u v : S) :
    P.transitionMatrix x u v =
      if Fin.foldl L (fun s i => P.step i s (x i)) u = v then 1 else 0 := by
  have h := P.transitionMatrix_mulVec x (fun s => if s = v then (1 : ℝ) else 0) u
  have hvec : (P.transitionMatrix x *ᵥ fun s => if s = v then (1 : ℝ) else 0) u =
      P.transitionMatrix x u v := by
    simp [mulVec, dotProduct]
  rw [← hvec, h]

/-- **Exact layered matrix Fourier expansion**:
`P.transitionMatrix x = ∑ T, χ_T(x) • P.fourierMatrix T`. -/
theorem transitionMatrix_eq_sum_fourierMatrix : ∀ {L : ℕ} (P : ReadOnceProgram L S Bool)
    (x : Fin L → Bool),
    P.transitionMatrix x = ∑ T : Finset (Fin L), chi ℝ T x • P.fourierMatrix T
  | 0, P, x => by
    have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
      ext T
      simp only [mem_univ, mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty T
    rw [huniv, sum_singleton, chi_empty, one_smul, fourierMatrix_empty]
    simp [transitionMatrix, avgWalkMatrix]
  | L + 1, P, x => by
    let P' := P.tailProg P.start
    let eSucc : Fin L ↪ Fin (L + 1) := Fin.succEmb L
    have heSucc : ∀ i : Fin L, eSucc i = i.succ := fun _ => rfl
    have hsplit :
        ∑ T : Finset (Fin (L + 1)), chi ℝ T x • P.fourierMatrix T =
          (∑ T ∈ univ.filter (fun T : Finset (Fin (L + 1)) => (0 : Fin (L + 1)) ∉ T),
            chi ℝ T x • P.fourierMatrix T) +
          (∑ T ∈ univ.filter (fun T : Finset (Fin (L + 1)) => (0 : Fin (L + 1)) ∈ T),
            chi ℝ T x • P.fourierMatrix T) :=
      (sum_filter_add_sum_filter_not univ (fun T : Finset (Fin (L + 1)) => (0 : Fin (L + 1)) ∉ T)
        _).symm.trans (by
          congr 1
          refine sum_congr ?_ fun _ _ => rfl
          ext T
          simp)
    have hnot :
        ∑ T ∈ univ.filter (fun T : Finset (Fin (L + 1)) => (0 : Fin (L + 1)) ∉ T),
            chi ℝ T x • P.fourierMatrix T =
          P.avgMatrix 0 * ∑ T' : Finset (Fin L), chi ℝ T' (Fin.tail x) • P'.fourierMatrix T' := by
      rw [mul_sum]
      refine (sum_nbij (fun T' : Finset (Fin L) => T'.map eSucc) ?_ ?_ ?_ ?_).symm
      · intro T' _
        simp only [mem_filter, mem_univ, true_and, mem_map, heSucc, not_exists, not_and]
        intro i _ hi
        exact Fin.succ_ne_zero i hi
      · intro T₁ _ T₂ _ h
        exact map_injective eSucc h
      · intro T hT
        have h0 : (0 : Fin (L + 1)) ∉ T := (mem_filter.1 (mem_coe.1 hT)).2
        refine ⟨univ.filter fun i : Fin L => i.succ ∈ T, mem_coe.2 (mem_univ _), ?_⟩
        ext j
        refine Fin.cases ?_ ?_ j
        · simp [h0, heSucc]
        · intro i
          simp [heSucc]
      · intro T' _
        have h0 : (0 : Fin (L + 1)) ∉ T'.map eSucc := by
          simp only [mem_map, heSucc, not_exists, not_and]
          exact fun i _ hi => Fin.succ_ne_zero i hi
        have hchi : chi ℝ (T'.map eSucc) x = chi ℝ T' (Fin.tail x) := by
          simp [chi, Fin.tail, heSucc]
        have hfm : P.fourierMatrix (T'.map eSucc) =
            P.avgMatrix 0 * P'.fourierMatrix T' := by
          rw [fourierMatrix, List.ofFn_succ, List.prod_cons, ite_eq_right h0]
          congr 1
          simp only [fourierMatrix, P', tailProg, mem_map, heSucc, Fin.succ_inj,
            exists_eq_right]
          rfl
        rw [hchi, hfm, Matrix.mul_smul]
    have hmem :
        ∑ T ∈ univ.filter (fun T : Finset (Fin (L + 1)) => (0 : Fin (L + 1)) ∈ T),
            chi ℝ T x • P.fourierMatrix T =
          (signVal (x 0) • P.diffMatrix 0) *
            ∑ T' : Finset (Fin L), chi ℝ T' (Fin.tail x) • P'.fourierMatrix T' := by
      rw [mul_sum]
      refine (sum_nbij (fun T' : Finset (Fin L) => insert 0 (T'.map eSucc))
        ?_ ?_ ?_ ?_).symm
      · intro T' _
        simp
      · intro T₁ _ T₂ _ h
        have h01 : (0 : Fin (L + 1)) ∉ T₁.map eSucc := by
          simp only [mem_map, heSucc, not_exists, not_and]
          exact fun i _ hi => Fin.succ_ne_zero i hi
        have h02 : (0 : Fin (L + 1)) ∉ T₂.map eSucc := by
          simp only [mem_map, heSucc, not_exists, not_and]
          exact fun i _ hi => Fin.succ_ne_zero i hi
        have hmap : T₁.map eSucc = T₂.map eSucc := by
          have := congrArg (fun U => U.erase 0) h
          simpa only [erase_insert h01, erase_insert h02] using this
        exact map_injective eSucc hmap
      · intro T hT
        have h0 : (0 : Fin (L + 1)) ∈ T := (mem_filter.1 (mem_coe.1 hT)).2
        refine ⟨univ.filter fun i : Fin L => i.succ ∈ T, mem_coe.2 (mem_univ _), ?_⟩
        ext j
        refine Fin.cases ?_ ?_ j
        · simp [h0]
        · intro i
          simp [heSucc]
      · intro T' _
        have h0 : (0 : Fin (L + 1)) ∉ T'.map eSucc := by
          simp only [mem_map, heSucc, not_exists, not_and]
          exact fun i _ hi => Fin.succ_ne_zero i hi
        have hchi : chi ℝ (insert 0 (T'.map eSucc)) x =
            signVal (x 0) * chi ℝ T' (Fin.tail x) := by
          rw [chi_eq_prod_signVal, prod_insert h0, ← chi_eq_prod_signVal]
          simp [chi, Fin.tail, heSucc]
        have hfm : P.fourierMatrix (insert 0 (T'.map eSucc)) =
            P.diffMatrix 0 * P'.fourierMatrix T' := by
          rw [fourierMatrix, List.ofFn_succ, List.prod_cons, ite_eq_left (mem_insert_self 0 _)]
          congr 1
          simp only [fourierMatrix, P', tailProg, mem_insert, Fin.succ_ne_zero, false_or,
            mem_map, heSucc, Fin.succ_inj, exists_eq_right]
          rfl
        rw [hchi, hfm, mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    rw [hsplit, hnot, hmem, ← add_mul, ← P.layerMatrix_eq_avg_add_signVal_smul_diff 0 (x 0),
      ← transitionMatrix_eq_sum_fourierMatrix P' (Fin.tail x)]
    rw [transitionMatrix, List.ofFn_succ, List.prod_cons]
    rfl

/-- The Fourier coefficient of entry `(u, v)` of `P.transitionMatrix` on `T` equals entry `(u, v)`
of `P.fourierMatrix T`. -/
theorem fourierCoeff_transitionMatrix_apply (P : ReadOnceProgram L S Bool) (u v : S)
    (T : Finset (Fin L)) :
    fourierCoeff (fun x => P.transitionMatrix x u v) T = P.fourierMatrix T u v := by
  have hfun : (fun x => P.transitionMatrix x u v) =
      fun x => ∑ U : Finset (Fin L), P.fourierMatrix U u v * chi ℝ U x := by
    funext x
    rw [P.transitionMatrix_eq_sum_fourierMatrix x]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [hfun, fourierCoeff_sum_mul_chi]

/-- **Fourier coefficients of any readout of `P.finalState`**: for every `g : S → ℝ`,
`(g ∘ P.finalState)̂(T) = (P.fourierMatrix T *ᵥ g) P.start`. -/
theorem fourierCoeff_comp_finalState (P : ReadOnceProgram L S Bool) (g : S → ℝ)
    (T : Finset (Fin L)) :
    fourierCoeff (fun x => g (P.finalState x)) T = (P.fourierMatrix T *ᵥ g) P.start := by
  have hfun : (fun x => g (P.finalState x)) =
      fun x => ∑ v : S, g v * P.transitionMatrix x P.start v := by
    funext x
    rw [← P.transitionMatrix_mulVec_start x g, mulVec, dotProduct]
    exact sum_congr rfl fun v _ => mul_comm _ _
  rw [hfun, fourierCoeff_sum_mul]
  simp only [fourierCoeff_transitionMatrix_apply, mulVec, dotProduct]
  exact sum_congr rfl fun v _ => mul_comm _ _

/-- The Fourier coefficients of the `0/1` readout `bitVal ℝ ∘ P.eval`. -/
theorem fourierCoeff_eval_bitVal (P : ReadOnceProgram L S Bool) (T : Finset (Fin L)) :
    fourierCoeff (fun x => bitVal ℝ (P.eval x)) T =
      (P.fourierMatrix T *ᵥ fun s => bitVal ℝ (P.accept s)) P.start :=
  P.fourierCoeff_comp_finalState (fun s => bitVal ℝ (P.accept s)) T

/-- The Fourier coefficients of the `±1` readout `signVal ∘ P.eval`. -/
theorem fourierCoeff_eval_signVal (P : ReadOnceProgram L S Bool) (T : Finset (Fin L)) :
    fourierCoeff (fun x => signVal (P.eval x)) T =
      (P.fourierMatrix T *ᵥ fun s => signVal (P.accept s)) P.start :=
  P.fourierCoeff_comp_finalState (fun s => signVal (P.accept s)) T

/-! #### Layer-splitting factorizations of Fourier matrices -/

/-- The coordinates of `T : Finset (Fin (m + n))` lying in the left block `Fin m`. -/
@[expose] def leftBlock {m n : ℕ} (T : Finset (Fin (m + n))) : Finset (Fin m) :=
  univ.filter fun i : Fin m => Fin.castAdd n i ∈ T

/-- The coordinates of `T : Finset (Fin (m + n))` lying in the right block `Fin n`. -/
@[expose] def rightBlock {m n : ℕ} (T : Finset (Fin (m + n))) : Finset (Fin n) :=
  univ.filter fun j : Fin n => Fin.natAdd m j ∈ T

/-- Combining subsets of `Fin m` and `Fin n` into a subset of `Fin (m + n)`. -/
@[expose] def combineBlocks {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) :
    Finset (Fin (m + n)) :=
  A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb m)

theorem disjoint_map_castAdd_natAdd {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) :
    Disjoint (A.map (Fin.castAddEmb n)) (B.map (Fin.natAddEmb m)) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  rcases mem_map.1 hxA with ⟨i, _, rfl⟩
  rcases mem_map.1 hxB with ⟨j, _, hj⟩
  have hval := congrArg Fin.val hj
  simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

theorem card_combineBlocks {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) :
    #(combineBlocks A B) = #A + #B := by
  rw [combineBlocks, card_union_of_disjoint (disjoint_map_castAdd_natAdd A B), card_map, card_map]

theorem leftBlock_combineBlocks {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) :
    leftBlock (combineBlocks A B) = A := by
  ext i
  simp only [leftBlock, combineBlocks, mem_filter, mem_univ, true_and, mem_union, mem_map,
    Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨i', hi', h⟩ | ⟨j, _, h⟩)
    · have : i' = i := Fin.ext (by simpa using congrArg Fin.val h)
      exact this ▸ hi'
    · have hval := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
  · intro hi
    exact Or.inl ⟨i, hi, rfl⟩

theorem rightBlock_combineBlocks {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) :
    rightBlock (combineBlocks A B) = B := by
  ext j
  simp only [rightBlock, combineBlocks, mem_filter, mem_univ, true_and, mem_union, mem_map,
    Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨i, _, h⟩ | ⟨j', hj', h⟩)
    · have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    · have : j' = j := Fin.ext (by
        have hval := congrArg Fin.val h
        simp only [Fin.val_natAdd] at hval
        omega)
      exact this ▸ hj'
  · intro hj
    exact Or.inr ⟨j, hj, rfl⟩

theorem combineBlocks_leftBlock_rightBlock {m n : ℕ} (T : Finset (Fin (m + n))) :
    combineBlocks (leftBlock T) (rightBlock T) = T := by
  ext x
  simp only [combineBlocks, leftBlock, rightBlock, mem_union, mem_map, mem_filter, mem_univ,
    true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact hi
    · exact hj
  · intro hx
    by_cases hlt : x.val < m
    · refine Or.inl ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
      convert hx using 1
      exact Fin.ext rfl
    · refine Or.inr ⟨⟨x.val - m, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
      convert hx using 1
      exact Fin.ext (by simp; omega)

/-- **Layer-splitting factorization at an arbitrary cut `m + n`**:
`P.fourierMatrix (combineBlocks A B)` factors as
`P.leftHalf.fourierMatrix A * (P.rightHalf s).fourierMatrix B`. -/
theorem fourierMatrix_combineBlocks {m n : ℕ} (P : ReadOnceProgram (m + n) S Bool)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (s : S) :
    P.fourierMatrix (combineBlocks A B) =
      P.leftHalf.fourierMatrix A * (P.rightHalf s).fourierMatrix B := by
  rw [fourierMatrix, fourierMatrix, fourierMatrix, ← List.prod_append, ← List.ofFn_fin_append]
  congr 1
  congr 1
  funext x
  by_cases hlt : x.val < m
  · have hx : x = Fin.castAdd n ⟨x.val, hlt⟩ := Fin.ext rfl
    rw [hx, Fin.append_left]
    have hmem : Fin.castAdd n ⟨x.val, hlt⟩ ∈ combineBlocks A B ↔ (⟨x.val, hlt⟩ : Fin m) ∈ A := by
      have := congrArg (fun U => (⟨x.val, hlt⟩ : Fin m) ∈ U) (leftBlock_combineBlocks A B)
      exact iff_of_eq (by simpa only [leftBlock, mem_filter, mem_univ, true_and] using this)
    by_cases hA : (⟨x.val, hlt⟩ : Fin m) ∈ A
    · rw [ite_eq_left (hmem.2 hA), ite_eq_left hA]
      rfl
    · rw [ite_eq_right (fun h => hA (hmem.1 h)), ite_eq_right hA]
      rfl
  · have hx : x = Fin.natAdd m ⟨x.val - m, by omega⟩ := Fin.ext (by simp; omega)
    rw [hx, Fin.append_right]
    have hmem : Fin.natAdd m ⟨x.val - m, by omega⟩ ∈ combineBlocks A B ↔
        (⟨x.val - m, by omega⟩ : Fin n) ∈ B := by
      have := congrArg (fun U => (⟨x.val - m, by omega⟩ : Fin n) ∈ U)
        (rightBlock_combineBlocks A B)
      exact iff_of_eq (by simpa only [rightBlock, mem_filter, mem_univ, true_and] using this)
    by_cases hB : (⟨x.val - m, by omega⟩ : Fin n) ∈ B
    · rw [ite_eq_left (hmem.2 hB), ite_eq_left hB]
      rfl
    · rw [ite_eq_right (fun h => hB (hmem.1 h)), ite_eq_right hB]
      rfl

theorem fourierMatrix_split {m n : ℕ} (P : ReadOnceProgram (m + n) S Bool)
    (T : Finset (Fin (m + n))) (s : S) :
    P.fourierMatrix T =
      P.leftHalf.fourierMatrix (leftBlock T) * (P.rightHalf s).fourierMatrix (rightBlock T) := by
  conv_lhs => rw [← combineBlocks_leftBlock_rightBlock T]
  exact P.fourierMatrix_combineBlocks (leftBlock T) (rightBlock T) s

/-- **Max-element layer-splitting factorization**: for `j : Fin L` and `T' : Finset (Fin j)`,
the Fourier matrix on `insert j (T'.map (Fin.castLEEmb j.isLt.le))` factors as the prefix Fourier
matrix on `T'`, followed by `D_j`, followed by the suffix uniform random-walk matrix. -/
theorem fourierMatrix_insert_max (P : ReadOnceProgram L S Bool) (j : Fin L)
    (T' : Finset (Fin j.val)) (s : S) :
    P.fourierMatrix (insert j (T'.map (Fin.castLEEmb j.isLt.le))) =
      (P.take j.val j.isLt.le).fourierMatrix T' * P.diffMatrix j *
        (P.drop (j.val + 1) j.isLt s).avgWalkMatrix := by
  let f : Fin L → Matrix S S ℝ := fun i =>
    if i ∈ insert j (T'.map (Fin.castLEEmb j.isLt.le)) then P.diffMatrix i else P.avgMatrix i
  have hof : List.ofFn f =
      List.ofFn (fun i : Fin j.val => f (i.castLE j.isLt.le)) ++
      [f j] ++
      List.ofFn (fun i : Fin (L - (j.val + 1)) => f ⟨j.val + 1 + i.val, by omega⟩) := by
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_append, List.length_ofFn, List.length_singleton]
      omega
    · intro k hk1 hk2
      rw [List.getElem_ofFn]
      by_cases h1 : k < j.val
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_ofFn]
        rfl
      · by_cases h2 : k = j.val
        · subst h2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          congr 1
          exact Fin.ext (by simp; omega)
  rw [fourierMatrix]
  change (List.ofFn f).prod = _
  rw [hof, List.prod_append, List.prod_append, List.prod_singleton]
  congr 2
  · congr 1
    congr 1
    funext i
    dsimp only [f]
    have hne : i.castLE j.isLt.le ≠ j := fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castLE] at this
      exact Nat.ne_of_lt i.isLt this
    have hmem : i.castLE j.isLt.le ∈ insert j (T'.map (Fin.castLEEmb j.isLt.le)) ↔ i ∈ T' := by
      simp only [mem_insert, hne, false_or, mem_map, Fin.castLEEmb_apply]
      exact ⟨fun ⟨i', hi', h⟩ => (Fin.ext (by simpa using congrArg Fin.val h)) ▸ hi',
        fun hi => ⟨i, hi, rfl⟩⟩
    by_cases hi : i ∈ T'
    · rw [ite_eq_left (hmem.2 hi), ite_eq_left hi]
      rfl
    · rw [ite_eq_right (fun h => hi (hmem.1 h)), ite_eq_right hi]
      rfl
  · dsimp only [f]
    rw [ite_eq_left (mem_insert_self j _)]
  · congr 1
    funext i
    dsimp only [f]
    have hnot : (⟨j.val + 1 + i.val, by omega⟩ : Fin L) ∉
        insert j (T'.map (Fin.castLEEmb j.isLt.le)) := by
      simp only [mem_insert, mem_map, Fin.castLEEmb_apply, not_or, not_exists, not_and]
      refine ⟨fun h => ?_, fun a _ h => ?_⟩
      · have := congrArg Fin.val h
        simp only at this
        omega
      · have := congrArg Fin.val h
        simp only [Fin.val_castLE] at this
        omega
    rw [ite_eq_right hnot]
    rfl

/-- Level-1 factorization at a single layer `j : Fin L`:
`P.fourierMatrix {j} = (P.take j).avgWalkMatrix * P.diffMatrix j * (P.drop (j + 1)).avgWalkMatrix`.
-/
theorem fourierMatrix_singleton (P : ReadOnceProgram L S Bool) (j : Fin L) (s : S) :
    P.fourierMatrix {j} =
      (P.take j.val j.isLt.le).avgWalkMatrix * P.diffMatrix j *
        (P.drop (j.val + 1) j.isLt s).avgWalkMatrix := by
  simpa only [map_empty, insert_empty_eq, fourierMatrix_empty] using
    P.fourierMatrix_insert_max j ∅ s

/-- **Level-`(k + 1)` partition by maximum coordinate**: summing over all `(k + 1)`-element
subsets of `Fin L` splits uniquely by the maximum element `j : Fin L` and a `k`-element subset
of `Fin j`. -/
theorem sum_card_succ_eq_sum_max (L k : ℕ) (F : Finset (Fin L) → ℝ) :
    ∑ T : Finset (Fin L) with #T = k + 1, F T =
      ∑ j : Fin L, ∑ T' : Finset (Fin j.val) with #T' = k,
        F (insert j (T'.map (Fin.castLEEmb j.isLt.le))) := by
  rw [← Finset.sum_sigma (s := (univ : Finset (Fin L)))
    (t := fun j : Fin L => univ.filter fun T' : Finset (Fin j.val) => #T' = k)
    (f := fun p => F (insert p.1 (p.2.map (Fin.castLEEmb p.1.isLt.le))))]
  refine (sum_nbij (fun p : Σ j : Fin L, Finset (Fin j.val) =>
      insert p.1 (p.2.map (Fin.castLEEmb p.1.isLt.le))) ?_ ?_ ?_ ?_).symm
  · rintro ⟨j, T'⟩ hp
    simp only [mem_sigma, mem_univ, true_and, mem_filter] at hp ⊢
    have hnot : j ∉ T'.map (Fin.castLEEmb j.isLt.le) := by
      simp only [mem_map, Fin.castLEEmb_apply, not_exists, not_and]
      intro a _ h
      have := congrArg Fin.val h
      simp only [Fin.val_castLE] at this
      omega
    rw [card_insert_of_notMem hnot, card_map, hp]
  · rintro ⟨j₁, T₁⟩ _ ⟨j₂, T₂⟩ _ h
    have hmax1 : (insert j₁ (T₁.map (Fin.castLEEmb j₁.isLt.le))).max'
        (insert_nonempty _ _) = j₁ := by
      refine le_antisymm ?_ (le_max' _ _ (mem_insert_self _ _))
      refine max'_le _ _ _ fun x hx => ?_
      rcases mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · rcases mem_map.1 hx with ⟨a, _, rfl⟩
        exact Fin.le_def.2 (Nat.le_of_lt a.isLt)
    have hmax2 : (insert j₂ (T₂.map (Fin.castLEEmb j₂.isLt.le))).max'
        (insert_nonempty _ _) = j₂ := by
      refine le_antisymm ?_ (le_max' _ _ (mem_insert_self _ _))
      refine max'_le _ _ _ fun x hx => ?_
      rcases mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · rcases mem_map.1 hx with ⟨a, _, rfl⟩
        exact Fin.le_def.2 (Nat.le_of_lt a.isLt)
    have hj : j₁ = j₂ := by
      calc j₁ = (insert j₁ (T₁.map (Fin.castLEEmb j₁.isLt.le))).max' (insert_nonempty _ _) :=
            hmax1.symm
        _ = (insert j₂ (T₂.map (Fin.castLEEmb j₂.isLt.le))).max' (insert_nonempty _ _) := by
            congr 1
        _ = j₂ := hmax2
    subst hj
    have hnot1 : j₁ ∉ T₁.map (Fin.castLEEmb j₁.isLt.le) := by
      simp only [mem_map, Fin.castLEEmb_apply, not_exists, not_and]
      intro a _ heq
      have := congrArg Fin.val heq
      simp only [Fin.val_castLE] at this
      omega
    have hnot2 : j₁ ∉ T₂.map (Fin.castLEEmb j₁.isLt.le) := by
      simp only [mem_map, Fin.castLEEmb_apply, not_exists, not_and]
      intro a _ heq
      have := congrArg Fin.val heq
      simp only [Fin.val_castLE] at this
      omega
    have herase := congrArg (fun U => U.erase j₁) h
    rw [erase_insert hnot1, erase_insert hnot2] at herase
    have hT : T₁ = T₂ := map_injective (Fin.castLEEmb j₁.isLt.le) herase
    subst hT
    rfl
  · intro T hT
    have hcard : #T = k + 1 := (mem_filter.1 (mem_coe.1 hT)).2
    have hne : T.Nonempty := card_pos.1 (by omega)
    let j := T.max' hne
    let T' : Finset (Fin j.val) := univ.filter fun i : Fin j.val => i.castLE j.isLt.le ∈ T
    have heq : insert j (T'.map (Fin.castLEEmb j.isLt.le)) = T := by
      ext x
      simp only [mem_insert, mem_map, mem_filter, mem_univ, true_and, Fin.castLEEmb_apply, T']
      constructor
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact max'_mem T hne
        · exact ha
      · intro hx
        have hle : x ≤ j := le_max' T x hx
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · refine Or.inr ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
          convert hx using 1
          exact Fin.ext rfl
    have hnot : j ∉ T'.map (Fin.castLEEmb j.isLt.le) := by
      simp only [mem_map, Fin.castLEEmb_apply, not_exists, not_and]
      intro a _ h
      have := congrArg Fin.val h
      simp only [Fin.val_castLE] at this
      omega
    have hcard' : #T' = k := by
      have h1 := congrArg card heq
      rw [card_insert_of_notMem hnot, card_map, hcard] at h1
      omega
    exact ⟨⟨j, T'⟩, mem_coe.2 (mem_sigma.2 ⟨mem_univ j, mem_filter.2 ⟨mem_univ T', hcard'⟩⟩), heq⟩
  · intro _ _
    rfl

end Matrices

end Cslib.BranchingPrograms.ReadOnceProgram

/-! ### General layer-splitting inequalities and martingale energy identity -/

namespace Cslib.BranchingPrograms.ReadOnceProgram

open Finset Matrix Cslib.BitString
open scoped BigOperators

section GeneralBounds

variable {L : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- The entrywise level-`k` Fourier `L¹` matrix: entry `(u, v)` is
`∑_{|T| = k} |P.fourierMatrix T u v| = L_{1,k}(x ↦ P.transitionMatrix x u v)`. -/
@[expose] noncomputable def fourierL1Matrix (P : ReadOnceProgram L S Bool) (k : ℕ) :
    Matrix S S ℝ :=
  fun u v => ∑ T : Finset (Fin L) with #T = k, |P.fourierMatrix T u v|

/-- The level-`k` layered operator-norm sum `∑_{|T| = k} ‖P.fourierMatrix T‖_{∞→∞}`. -/
@[expose] noncomputable def opFourierL1 (P : ReadOnceProgram L S Bool) (k : ℕ) : ℝ :=
  ∑ T : Finset (Fin L) with #T = k, rowL1Norm (P.fourierMatrix T)

theorem fourierL1Matrix_apply_eq_fourierL1 (P : ReadOnceProgram L S Bool) (k : ℕ) (u v : S) :
    P.fourierL1Matrix k u v = fourierL1 k (fun x => P.transitionMatrix x u v) := by
  simp only [fourierL1Matrix, fourierL1, fourierCoeff_transitionMatrix_apply]

theorem fourierL1Matrix_nonneg (P : ReadOnceProgram L S Bool) (k : ℕ) (u v : S) :
    0 ≤ P.fourierL1Matrix k u v :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem opFourierL1_nonneg (P : ReadOnceProgram L S Bool) (k : ℕ) :
    0 ≤ P.opFourierL1 k :=
  sum_nonneg fun _ _ => rowL1Norm_nonneg _

theorem fourierL1Matrix_zero (P : ReadOnceProgram L S Bool) :
    P.fourierL1Matrix 0 = P.avgWalkMatrix := by
  ext u v
  have h0 : (univ.filter fun T : Finset (Fin L) => #T = 0) = {∅} := by
    ext T
    simp
  rw [fourierL1Matrix, h0, sum_singleton, fourierMatrix_empty,
    abs_of_nonneg (P.avgWalkMatrix_nonneg u v)]

theorem rowL1Norm_fourierL1Matrix_zero_le_one (P : ReadOnceProgram L S Bool) :
    rowL1Norm (P.fourierL1Matrix 0) ≤ 1 := by
  rw [fourierL1Matrix_zero]
  exact P.rowL1Norm_avgWalkMatrix_le_one

theorem rowL1Norm_fourierL1Matrix_le_opFourierL1 (P : ReadOnceProgram L S Bool) (k : ℕ) :
    rowL1Norm (P.fourierL1Matrix k) ≤ P.opFourierL1 k := by
  refine (rowL1Norm_le_iff (P.opFourierL1_nonneg k)).2 fun u => ?_
  have habs : ∀ v, |P.fourierL1Matrix k u v| = P.fourierL1Matrix k u v :=
    fun v => abs_of_nonneg (P.fourierL1Matrix_nonneg k u v)
  simp_rw [habs, fourierL1Matrix]
  rw [sum_comm]
  exact sum_le_sum fun T _ => sum_abs_row_le_rowL1Norm (P.fourierMatrix T) u

theorem fourierL1_comp_finalState_le_rowL1Norm (P : ReadOnceProgram L S Bool) (k : ℕ)
    (g : S → ℝ) :
    fourierL1 k (fun x => g (P.finalState x)) ≤
      rowL1Norm (P.fourierL1Matrix k) * vecLInfNorm g := by
  rw [fourierL1]
  calc ∑ T with #T = k, |fourierCoeff (fun x => g (P.finalState x)) T|
      = ∑ T with #T = k, |(P.fourierMatrix T *ᵥ g) P.start| := by
        refine sum_congr rfl fun T _ => ?_
        rw [P.fourierCoeff_comp_finalState g T]
    _ ≤ ∑ T with #T = k, ∑ v : S, |P.fourierMatrix T P.start v| * |g v| :=
        sum_le_sum fun T _ => (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ ≤ ∑ T with #T = k, ∑ v : S, |P.fourierMatrix T P.start v| * vecLInfNorm g :=
        sum_le_sum fun T _ => sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (abs_le_vecLInfNorm g v) (abs_nonneg _)
    _ = (∑ v : S, P.fourierL1Matrix k P.start v) * vecLInfNorm g := by
        rw [sum_comm]
        simp only [← sum_mul, fourierL1Matrix]
    _ = (∑ v : S, |P.fourierL1Matrix k P.start v|) * vecLInfNorm g := by
        congr 1
        exact sum_congr rfl fun v _ => (abs_of_nonneg (P.fourierL1Matrix_nonneg k P.start v)).symm
    _ ≤ rowL1Norm (P.fourierL1Matrix k) * vecLInfNorm g :=
        mul_le_mul_of_nonneg_right
          (sum_abs_row_le_rowL1Norm (P.fourierL1Matrix k) P.start) (vecLInfNorm_nonneg g)

/-- Partitioning level-`k` subsets of `Fin (m + n)` by the size `a` of their left block. -/
theorem sum_card_add_eq_sum_split (m n k : ℕ) (F : Finset (Fin (m + n)) → ℝ) :
    ∑ T : Finset (Fin (m + n)) with #T = k, F T =
      ∑ a ∈ range (k + 1),
        ∑ A : Finset (Fin m) with #A = a,
          ∑ B : Finset (Fin n) with #B = k - a, F (combineBlocks A B) := by
  have hfib :
      ∑ T : Finset (Fin (m + n)) with #T = k, F T =
        ∑ a ∈ range (k + 1),
          ∑ T ∈ (univ.filter fun T : Finset (Fin (m + n)) => #T = k).filter
            (fun T => #(leftBlock T) = a), F T := by
    refine (sum_fiberwise_of_maps_to (g := fun T => #(leftBlock T)) ?_ _).symm
    intro T hT
    rw [mem_range]
    have hcard : #T = k := (mem_filter.1 hT).2
    have hsplit : #(leftBlock T) + #(rightBlock T) = k := by
      rw [← card_combineBlocks, combineBlocks_leftBlock_rightBlock, hcard]
    omega
  rw [hfib]
  refine sum_congr rfl fun a ha => ?_
  have ha_le : a ≤ k := Nat.lt_succ_iff.1 (mem_range.1 ha)
  rw [← sum_product']
  refine (sum_nbij (fun p : Finset (Fin m) × Finset (Fin n) => combineBlocks p.1 p.2)
    ?_ ?_ ?_ ?_).symm
  · rintro ⟨A, B⟩ hp
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨?_, ?_⟩
    · rw [card_combineBlocks, hp.1, hp.2]
      omega
    · rw [leftBlock_combineBlocks, hp.1]
  · rintro ⟨A₁, B₁⟩ _ ⟨A₂, B₂⟩ _ h
    have hA : A₁ = A₂ := by
      simpa only [leftBlock_combineBlocks] using congrArg leftBlock h
    have hB : B₁ = B₂ := by
      simpa only [rightBlock_combineBlocks] using congrArg rightBlock h
    exact Prod.ext hA hB
  · intro T hT
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hT
    refine ⟨(leftBlock T, rightBlock T), ?_, combineBlocks_leftBlock_rightBlock T⟩
    simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and]
    refine ⟨hT.2, ?_⟩
    have hsum : #(leftBlock T) + #(rightBlock T) = k := by
      rw [← card_combineBlocks, combineBlocks_leftBlock_rightBlock, hT.1]
    omega
  · intro _ _
    rfl

/-- **Entrywise layer-splitting convolution inequality**: cutting `P` at `m + n`, the entrywise
level-`k` Fourier `L¹` matrix is bounded entrywise by the matrix convolution of the two halves. -/
theorem fourierL1Matrix_split_le {m n : ℕ} (P : ReadOnceProgram (m + n) S Bool) (k : ℕ)
    (u v s : S) :
    P.fourierL1Matrix k u v ≤
      ∑ a ∈ range (k + 1),
        (P.leftHalf.fourierL1Matrix a * (P.rightHalf s).fourierL1Matrix (k - a)) u v := by
  rw [fourierL1Matrix, sum_card_add_eq_sum_split]
  refine sum_le_sum fun a _ => ?_
  calc ∑ A with #A = a, ∑ B with #B = k - a, |P.fourierMatrix (combineBlocks A B) u v|
      = ∑ A with #A = a, ∑ B with #B = k - a,
          |∑ w : S, P.leftHalf.fourierMatrix A u w * (P.rightHalf s).fourierMatrix B w v| := by
        refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
        rw [P.fourierMatrix_combineBlocks A B s, Matrix.mul_apply]
    _ ≤ ∑ A with #A = a, ∑ B with #B = k - a,
          ∑ w : S, |P.leftHalf.fourierMatrix A u w| * |(P.rightHalf s).fourierMatrix B w v| :=
        sum_le_sum fun A _ => sum_le_sum fun B _ =>
          (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ = ∑ w : S,
          (∑ A with #A = a, |P.leftHalf.fourierMatrix A u w|) *
          (∑ B with #B = k - a, |(P.rightHalf s).fourierMatrix B w v|) := by
        have h1 : ∀ A : Finset (Fin m),
            ∑ B with #B = k - a, ∑ w : S,
              |P.leftHalf.fourierMatrix A u w| * |(P.rightHalf s).fourierMatrix B w v| =
            ∑ w : S, |P.leftHalf.fourierMatrix A u w| *
              ∑ B with #B = k - a, |(P.rightHalf s).fourierMatrix B w v| := fun A => by
          rw [sum_comm]
          simp only [mul_sum]
        simp_rw [h1]
        rw [sum_comm]
        simp only [sum_mul]
    _ = (P.leftHalf.fourierL1Matrix a * (P.rightHalf s).fourierL1Matrix (k - a)) u v := by
        simp only [Matrix.mul_apply, fourierL1Matrix]

/-- **Layered operator-norm convolution inequality** for `rowL1Norm (P.fourierL1Matrix k)`. -/
theorem rowL1Norm_fourierL1Matrix_split_le {m n : ℕ} (P : ReadOnceProgram (m + n) S Bool)
    (k : ℕ) (s : S) :
    rowL1Norm (P.fourierL1Matrix k) ≤
      ∑ a ∈ range (k + 1),
        rowL1Norm (P.leftHalf.fourierL1Matrix a) *
          rowL1Norm ((P.rightHalf s).fourierL1Matrix (k - a)) := by
  have hsum_le : rowL1Norm (P.fourierL1Matrix k) ≤
      rowL1Norm (∑ a ∈ range (k + 1),
        P.leftHalf.fourierL1Matrix a * (P.rightHalf s).fourierL1Matrix (k - a)) := by
    refine rowL1Norm_le_of_nonneg_le (P.fourierL1Matrix_nonneg k) fun u v => ?_
    simpa only [Matrix.sum_apply] using P.fourierL1Matrix_split_le k u v s
  have htri : ∀ (t : Finset ℕ) (M : ℕ → Matrix S S ℝ),
      rowL1Norm (∑ a ∈ t, M a) ≤ ∑ a ∈ t, rowL1Norm (M a) := by
    intro t M
    induction t using Finset.induction_on with
    | empty => simp [rowL1Norm_zero]
    | insert a t ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (rowL1Norm_add_le _ _).trans (add_le_add le_rfl ih)
  calc rowL1Norm (P.fourierL1Matrix k)
      ≤ rowL1Norm (∑ a ∈ range (k + 1),
          P.leftHalf.fourierL1Matrix a * (P.rightHalf s).fourierL1Matrix (k - a)) := hsum_le
    _ ≤ ∑ a ∈ range (k + 1),
          rowL1Norm (P.leftHalf.fourierL1Matrix a * (P.rightHalf s).fourierL1Matrix (k - a)) :=
        htri _ _
    _ ≤ ∑ a ∈ range (k + 1),
          rowL1Norm (P.leftHalf.fourierL1Matrix a) *
            rowL1Norm ((P.rightHalf s).fourierL1Matrix (k - a)) :=
        sum_le_sum fun a _ => rowL1Norm_mul_le _ _

/-- **Operator-norm layer-splitting convolution inequality** for `P.opFourierL1 k`. -/
theorem opFourierL1_split_le {m n : ℕ} (P : ReadOnceProgram (m + n) S Bool) (k : ℕ) (s : S) :
    P.opFourierL1 k ≤
      ∑ a ∈ range (k + 1), P.leftHalf.opFourierL1 a * (P.rightHalf s).opFourierL1 (k - a) := by
  rw [opFourierL1, sum_card_add_eq_sum_split]
  refine sum_le_sum fun a _ => ?_
  calc ∑ A with #A = a, ∑ B with #B = k - a, rowL1Norm (P.fourierMatrix (combineBlocks A B))
      ≤ ∑ A with #A = a, ∑ B with #B = k - a,
          rowL1Norm (P.leftHalf.fourierMatrix A) *
            rowL1Norm ((P.rightHalf s).fourierMatrix B) := by
        refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
        rw [P.fourierMatrix_combineBlocks A B s]
        exact rowL1Norm_mul_le _ _
    _ = P.leftHalf.opFourierL1 a * (P.rightHalf s).opFourierL1 (k - a) := by
        simp only [opFourierL1, ← mul_sum, ← sum_mul]

/-- Every Fourier matrix `P.fourierMatrix T` has layered operator norm at most `1`. -/
theorem rowL1Norm_fourierMatrix_le_one : ∀ {L : ℕ} (P : ReadOnceProgram L S Bool)
    (T : Finset (Fin L)), rowL1Norm (P.fourierMatrix T) ≤ 1
  | 0, P, T => by
    simp only [fourierMatrix, List.ofFn_zero, List.prod_nil]
    exact rowL1Norm_one_le
  | L + 1, P, T => by
    rw [fourierMatrix, List.ofFn_succ, List.prod_cons]
    have hhead :
        rowL1Norm (if (0 : Fin (L + 1)) ∈ T then P.diffMatrix 0 else P.avgMatrix 0) ≤ 1 := by
      split_ifs
      · exact P.rowL1Norm_diffMatrix_le_one 0
      · exact P.rowL1Norm_avgMatrix_le_one 0
    let T' : Finset (Fin L) := univ.filter fun i : Fin L => i.succ ∈ T
    have htail :
        rowL1Norm (List.ofFn fun i : Fin L =>
          if i.succ ∈ T then P.diffMatrix i.succ else P.avgMatrix i.succ).prod ≤ 1 := by
      have heq : (List.ofFn fun i : Fin L =>
          if i.succ ∈ T then P.diffMatrix i.succ else P.avgMatrix i.succ).prod =
          (P.tailProg P.start).fourierMatrix T' := by
        rw [fourierMatrix]
        congr 1
        congr 1
        funext i
        simp only [T', mem_filter, mem_univ, true_and]
        rfl
      rw [heq]
      exact rowL1Norm_fourierMatrix_le_one (P.tailProg P.start) T'
    calc rowL1Norm ((if (0 : Fin (L + 1)) ∈ T then P.diffMatrix 0 else P.avgMatrix 0) * _)
        ≤ rowL1Norm (if (0 : Fin (L + 1)) ∈ T then P.diffMatrix 0 else P.avgMatrix 0) *
            rowL1Norm _ := rowL1Norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul hhead htail (rowL1Norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Baseline submultiplicative bound: `P.opFourierL1 k ≤ C(L, k)`. -/
theorem opFourierL1_le_choose (P : ReadOnceProgram L S Bool) (k : ℕ) :
    P.opFourierL1 k ≤ (L.choose k : ℝ) := by
  have hcard : #(univ.filter fun T : Finset (Fin L) => #T = k) = L.choose k := by
    have hset : (univ.filter fun T : Finset (Fin L) => #T = k) =
        powersetCard k (univ : Finset (Fin L)) := by
      ext T
      simp [mem_powersetCard]
    rw [hset, card_powersetCard, card_univ, Fintype.card_fin]
  calc P.opFourierL1 k
      ≤ ∑ _T ∈ univ.filter fun T : Finset (Fin L) => #T = k, (1 : ℝ) :=
        sum_le_sum fun T _ => P.rowL1Norm_fourierMatrix_le_one T
    _ = (L.choose k : ℝ) := by rw [sum_const, hcard, nsmul_eq_mul, mul_one]

/-- **Weighted scalar layer-splitting inequality at an arbitrary cut `m + n`**: for any level
`k ≥ 1` and readout vector `g : S → ℝ`, if every `{0, 1}`-valued acceptance set `E` on the left
half satisfies `L_{1,k}(1[state_m ∈ E]) ≤ B_L`, then `L_{1,k}(g ∘ P.finalState)` splits into
the oscillation-weighted left term, the reach-probability-weighted right term, and the bilinear
cross-level terms. -/
theorem fourierL1_split_le {m n k : ℕ} (hk : 1 ≤ k) (P : ReadOnceProgram (m + n) S Bool)
    (g : S → ℝ) {B_L : ℝ}
    (hBL : ∀ E : Finset S,
      fourierL1 k (fun x => bitVal ℝ ((P.leftHalf.withAccept E).eval x)) ≤ B_L) :
    fourierL1 k (fun x => g (P.finalState x)) ≤
      osc ((P.rightHalf P.start).avgWalkMatrix *ᵥ g) * B_L +
      ∑ v : S, P.leftHalf.avgWalkMatrix P.start v *
        fourierL1 k (fun y => g ((P.rightHalf v).finalState y)) +
      ∑ a ∈ Ioo 0 k, ∑ v : S,
        fourierL1 a (fun x => P.leftHalf.transitionMatrix x P.start v) *
          fourierL1 (k - a) (fun y => g ((P.rightHalf v).finalState y)) := by
  have hkpos : 0 < k := by omega
  have hsplit : fourierL1 k (fun x => g (P.finalState x)) =
      ∑ a ∈ range (k + 1),
        ∑ A : Finset (Fin m) with #A = a,
          ∑ B : Finset (Fin n) with #B = k - a,
            |(P.fourierMatrix (combineBlocks A B) *ᵥ g) P.start| := by
    rw [fourierL1]
    simp_rw [P.fourierCoeff_comp_finalState g]
    exact sum_card_add_eq_sum_split m n k fun T => |(P.fourierMatrix T *ᵥ g) P.start|
  -- Separate `a = 0`, `a = k`, and `0 < a < k`.
  have hrange : ∑ a ∈ range (k + 1),
      (∑ A : Finset (Fin m) with #A = a,
        ∑ B : Finset (Fin n) with #B = k - a,
          |(P.fourierMatrix (combineBlocks A B) *ᵥ g) P.start|) =
      (∑ A : Finset (Fin m) with #A = k,
        ∑ B : Finset (Fin n) with #B = 0,
          |(P.fourierMatrix (combineBlocks A B) *ᵥ g) P.start|) +
      (∑ A : Finset (Fin m) with #A = 0,
        ∑ B : Finset (Fin n) with #B = k,
          |(P.fourierMatrix (combineBlocks A B) *ᵥ g) P.start|) +
      ∑ a ∈ Ioo 0 k,
        ∑ A : Finset (Fin m) with #A = a,
          ∑ B : Finset (Fin n) with #B = k - a,
            |(P.fourierMatrix (combineBlocks A B) *ᵥ g) P.start| := by
    rw [sum_range_succ, Nat.sub_self]
    have h0 : range k = insert 0 (Ioo 0 k) := by
      ext a
      simp only [mem_range, mem_insert, mem_Ioo]
      omega
    rw [h0, sum_insert (by simp), Nat.sub_zero]
    ring
  -- Bound the pure-left term (`a = k`) via threshold-layer decomposition of `q_m`.
  set qm : S → ℝ := (P.rightHalf P.start).avgWalkMatrix *ᵥ g
  have hleft :
      ∑ A : Finset (Fin m) with #A = k,
        ∑ B : Finset (Fin n) with #B = 0,
          |(P.fourierMatrix (combineBlocks A B) *ᵥ g) P.start| ≤ osc qm * B_L := by
    have hB0 : (univ.filter fun B : Finset (Fin n) => #B = 0) = {∅} := by ext B; simp
    simp_rw [hB0, sum_singleton]
    have heq : ∑ A : Finset (Fin m) with #A = k,
        |(P.fourierMatrix (combineBlocks A ∅) *ᵥ g) P.start| =
        fourierL1 k (fun x => qm (P.leftHalf.finalState x)) := by
      rw [fourierL1]
      refine sum_congr rfl fun A _ => ?_
      rw [P.fourierMatrix_combineBlocks A ∅ P.start, fourierMatrix_empty, ← mulVec_mulVec,
        P.leftHalf.fourierCoeff_comp_finalState qm A]
      rfl
    rw [heq]
    obtain ⟨c₀, r, δ, E, hδ, hsumδ, hrep, _⟩ := exists_threshold_decomp qm
    have hfun : (fun x => qm (P.leftHalf.finalState x)) =
        fun x => c₀ + ∑ j : Fin r, δ j * bitVal ℝ ((P.leftHalf.withAccept (E j)).eval x) := by
      funext x
      rw [hrep (P.leftHalf.finalState x)]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      congr 1
      have hfs : (P.leftHalf.withAccept (E j)).finalState x = P.leftHalf.finalState x := rfl
      rw [eval, hfs]
      by_cases hmem : P.leftHalf.finalState x ∈ E j <;>
        simp [withAccept, bitVal, hmem]
    rw [hfun, fourierL1_add_const hkpos]
    calc fourierL1 k (fun x => ∑ j : Fin r,
            δ j * bitVal ℝ ((P.leftHalf.withAccept (E j)).eval x))
        ≤ ∑ j : Fin r, |δ j| *
            fourierL1 k (fun x => bitVal ℝ ((P.leftHalf.withAccept (E j)).eval x)) :=
          fourierL1_sum_mul_le k δ _
      _ ≤ ∑ j : Fin r, δ j * B_L := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_of_nonneg (hδ j)]
          exact mul_le_mul_of_nonneg_left (hBL (E j)) (hδ j)
      _ = osc qm * B_L := by rw [← sum_mul, hsumδ]
  -- Bound the pure-right term (`a = 0`) by convex combination over `p_m`.
  have hright :
      ∑ A : Finset (Fin m) with #A = 0,
        ∑ B : Finset (Fin n) with #B = k,
          |(P.fourierMatrix (combineBlocks A B) *ᵥ g) P.start| ≤
      ∑ v : S, P.leftHalf.avgWalkMatrix P.start v *
        fourierL1 k (fun y => g ((P.rightHalf v).finalState y)) := by
    have hA0 : (univ.filter fun A : Finset (Fin m) => #A = 0) = {∅} := by ext A; simp
    rw [hA0, sum_singleton]
    calc ∑ B : Finset (Fin n) with #B = k,
          |(P.fourierMatrix (combineBlocks ∅ B) *ᵥ g) P.start|
        = ∑ B : Finset (Fin n) with #B = k,
            |∑ v : S, P.leftHalf.avgWalkMatrix P.start v *
              ((P.rightHalf v).fourierMatrix B *ᵥ g) v| := by
          refine sum_congr rfl fun B _ => ?_
          rw [P.fourierMatrix_combineBlocks ∅ B P.start, fourierMatrix_empty, ← mulVec_mulVec]
          rfl
      _ ≤ ∑ B : Finset (Fin n) with #B = k,
            ∑ v : S, P.leftHalf.avgWalkMatrix P.start v *
              |((P.rightHalf v).fourierMatrix B *ᵥ g) v| := by
          refine sum_le_sum fun B _ => (abs_sum_le_sum_abs _ _).trans_eq ?_
          refine sum_congr rfl fun v _ => ?_
          rw [abs_mul, abs_of_nonneg (P.leftHalf.avgWalkMatrix_nonneg P.start v)]
      _ = ∑ v : S, P.leftHalf.avgWalkMatrix P.start v *
            fourierL1 k (fun y => g ((P.rightHalf v).finalState y)) := by
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [← mul_sum, fourierL1]
          congr 1
          refine sum_congr rfl fun B _ => ?_
          rw [(P.rightHalf v).fourierCoeff_comp_finalState g B]
          rfl
  -- Bound the cross terms (`0 < a < k`).
  have hcross :
      ∑ a ∈ Ioo 0 k,
        ∑ A : Finset (Fin m) with #A = a,
          ∑ B : Finset (Fin n) with #B = k - a,
            |(P.fourierMatrix (combineBlocks A B) *ᵥ g) P.start| ≤
      ∑ a ∈ Ioo 0 k, ∑ v : S,
        fourierL1 a (fun x => P.leftHalf.transitionMatrix x P.start v) *
          fourierL1 (k - a) (fun y => g ((P.rightHalf v).finalState y)) := by
    refine sum_le_sum fun a _ => ?_
    calc ∑ A : Finset (Fin m) with #A = a,
          ∑ B : Finset (Fin n) with #B = k - a,
            |(P.fourierMatrix (combineBlocks A B) *ᵥ g) P.start|
        = ∑ A : Finset (Fin m) with #A = a,
            ∑ B : Finset (Fin n) with #B = k - a,
              |∑ v : S, P.leftHalf.fourierMatrix A P.start v *
                ((P.rightHalf v).fourierMatrix B *ᵥ g) v| := by
          refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
          rw [P.fourierMatrix_combineBlocks A B P.start, ← mulVec_mulVec]
          rfl
      _ ≤ ∑ A : Finset (Fin m) with #A = a,
            ∑ B : Finset (Fin n) with #B = k - a,
              ∑ v : S, |P.leftHalf.fourierMatrix A P.start v| *
                |((P.rightHalf v).fourierMatrix B *ᵥ g) v| :=
          sum_le_sum fun A _ => sum_le_sum fun B _ =>
            (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
      _ = ∑ v : S,
            fourierL1 a (fun x => P.leftHalf.transitionMatrix x P.start v) *
              fourierL1 (k - a) (fun y => g ((P.rightHalf v).finalState y)) := by
          have h1 : ∀ A : Finset (Fin m),
              ∑ B : Finset (Fin n) with #B = k - a,
                ∑ v : S, |P.leftHalf.fourierMatrix A P.start v| *
                  |((P.rightHalf v).fourierMatrix B *ᵥ g) v| =
              ∑ v : S, |P.leftHalf.fourierMatrix A P.start v| *
                fourierL1 (k - a) (fun y => g ((P.rightHalf v).finalState y)) := fun A => by
            rw [sum_comm]
            refine sum_congr rfl fun v _ => ?_
            rw [← mul_sum, fourierL1]
            congr 1
            refine sum_congr rfl fun B _ => ?_
            rw [(P.rightHalf v).fourierCoeff_comp_finalState g B]
            rfl
          simp_rw [h1]
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_mul, fourierL1]
          congr 1
          refine sum_congr rfl fun A _ => ?_
          rw [P.leftHalf.fourierCoeff_transitionMatrix_apply P.start v A]
  rw [hsplit, hrange]
  linarith

/-- **Level-1 weighted layer-splitting inequality** at an arbitrary cut `m + n`. -/
theorem fourierL1_one_split_le {m n : ℕ} (P : ReadOnceProgram (m + n) S Bool) (g : S → ℝ)
    {B_L : ℝ}
    (hBL : ∀ E : Finset S,
      fourierL1 1 (fun x => bitVal ℝ ((P.leftHalf.withAccept E).eval x)) ≤ B_L) :
    fourierL1 1 (fun x => g (P.finalState x)) ≤
      osc ((P.rightHalf P.start).avgWalkMatrix *ᵥ g) * B_L +
      ∑ v : S, P.leftHalf.avgWalkMatrix P.start v *
        fourierL1 1 (fun y => g ((P.rightHalf v).finalState y)) := by
  have h := P.fourierL1_split_le le_rfl g hBL
  have hempty : Ioo 0 1 = ∅ := by ext a; simp; omega
  rw [hempty, sum_empty, add_zero] at h
  exact h

/-! #### Suffix random-walk recursion helpers -/

private theorem avgWalkMatrix_drop_one {L : ℕ} (P : ReadOnceProgram (L + 1) S Bool)
    (h1 : 1 ≤ L + 1) (s : S) :
    (P.drop 1 h1 s).avgWalkMatrix = (P.tailProg P.start).avgWalkMatrix := by
  rw [avgWalkMatrix, avgWalkMatrix]
  congr 1
  refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
  rw [List.getElem_ofFn, List.getElem_ofFn]
  simp only [List.length_ofFn] at hk2
  ext u v
  simp only [drop, tailProg, avgMatrix, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    layerMatrix]
  have hfin : (⟨1 + k, by omega⟩ : Fin (L + 1)) = (⟨k, hk2⟩ : Fin L).succ :=
    Fin.ext (by simp; omega)
  simp only [hfin]

private theorem avgWalkMatrix_drop_succ {L : ℕ} (P : ReadOnceProgram (L + 1) S Bool) (j : Fin L)
    (h : j.succ.val + 1 ≤ L + 1) (s : S) :
    (P.drop (j.succ.val + 1) h s).avgWalkMatrix =
      ((P.tailProg P.start).drop (j.val + 1) j.isLt s).avgWalkMatrix := by
  rw [avgWalkMatrix, avgWalkMatrix]
  congr 1
  refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
  rw [List.getElem_ofFn, List.getElem_ofFn]
  simp only [List.length_ofFn] at hk2
  have hjs : j.succ.val = j.val + 1 := rfl
  ext u v
  simp only [drop, tailProg, avgMatrix, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    layerMatrix]
  have hfin :
      (⟨j.succ.val + 1 + k, by omega⟩ : Fin (L + 1)) =
        (⟨j.val + 1 + k, by omega⟩ : Fin L).succ :=
    Fin.ext (by simp; omega)
  simp only [hfin]

/-! #### Layered martingale variance identity -/

/-- One-layer martingale variance drop: for any state distribution `p` and continuation vector
`q`, the expected squared increment `∑ u, p u * (D_i q u)²` equals the one-step increase in
second moment `∑ v, (p ᵥ* A_i) v * q v² - ∑ u, p u * (A_i q u)²`. -/
theorem sum_martingale_step_eq (P : ReadOnceProgram L S Bool) (i : Fin L)
    (p q : S → ℝ) :
    ∑ u : S, p u * (P.diffMatrix i *ᵥ q) u ^ 2 =
      ∑ v : S, (p ᵥ* P.avgMatrix i) v * q v ^ 2 -
        ∑ u : S, p u * (P.avgMatrix i *ᵥ q) u ^ 2 := by
  have hfirst : ∑ v : S, (p ᵥ* P.avgMatrix i) v * q v ^ 2 =
      ∑ u : S, p u * ((q (P.step i u false) ^ 2 + q (P.step i u true) ^ 2) / 2) := by
    calc ∑ v : S, (p ᵥ* P.avgMatrix i) v * q v ^ 2
        = ∑ v : S, ∑ u : S, p u * (P.avgMatrix i u v * q v ^ 2) := by
          refine sum_congr rfl fun v _ => ?_
          simp only [vecMul, dotProduct, sum_mul, mul_assoc]
      _ = ∑ u : S, p u * (P.avgMatrix i *ᵥ fun v => q v ^ 2) u := by
          rw [sum_comm]
          refine sum_congr rfl fun u _ => ?_
          rw [← mul_sum]
          rfl
      _ = ∑ u : S, p u * ((q (P.step i u false) ^ 2 + q (P.step i u true) ^ 2) / 2) := by
          refine sum_congr rfl fun u _ => ?_
          rw [P.avgMatrix_mulVec i (fun v => q v ^ 2) u]
  rw [hfirst, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [P.diffMatrix_mulVec i q u, P.avgMatrix_mulVec i q u]
  ring

/-- **Exact layered martingale energy identity**: summing the expected squared layer-`j`
derivative over all layers `j : Fin L` equals the variance of the terminal readout `g` under the
uniform random walk from `p`. -/
theorem sum_martingale_energy_eq_var : ∀ {L : ℕ} (P : ReadOnceProgram L S Bool)
    (p g : S → ℝ),
    ∑ j : Fin L, ∑ u : S,
        (p ᵥ* (P.take j.val j.isLt.le).avgWalkMatrix) u *
          (P.diffMatrix j *ᵥ ((P.drop (j.val + 1) j.isLt P.start).avgWalkMatrix *ᵥ g)) u ^ 2 =
      ∑ v : S, (p ᵥ* P.avgWalkMatrix) v * g v ^ 2 -
        ∑ u : S, p u * (P.avgWalkMatrix *ᵥ g) u ^ 2
  | 0, P, p, g => by
    simp [avgWalkMatrix]
  | L + 1, P, p, g => by
    rw [Fin.sum_univ_succ]
    let P' := P.tailProg P.start
    have hwalk : P.avgWalkMatrix = P.avgMatrix 0 * P'.avgWalkMatrix := by
      rw [avgWalkMatrix, List.ofFn_succ, List.prod_cons]
      rfl
    have h0 :
        ∑ u : S, (p ᵥ* (P.take (0 : Fin (L + 1)).val (0 : Fin (L + 1)).isLt.le).avgWalkMatrix) u *
          (P.diffMatrix 0 *ᵥ
            ((P.drop ((0 : Fin (L + 1)).val + 1) (0 : Fin (L + 1)).isLt P.start).avgWalkMatrix *ᵥ
              g)) u ^ 2 =
        ∑ v : S, (p ᵥ* P.avgMatrix 0) v * (P'.avgWalkMatrix *ᵥ g) v ^ 2 -
          ∑ u : S, p u * (P.avgWalkMatrix *ᵥ g) u ^ 2 := by
      have htake0 : (P.take 0 (Nat.zero_le _)).avgWalkMatrix = 1 := by
        simp [avgWalkMatrix]
      have h0drop :
          (P.drop ((0 : Fin (L + 1)).val + 1) (0 : Fin (L + 1)).isLt P.start).avgWalkMatrix =
            P'.avgWalkMatrix :=
        P.avgWalkMatrix_drop_one (Nat.zero_lt_succ L) P.start
      rw [h0drop]
      simp only [Fin.val_zero, htake0, vecMul_one]
      rw [P.sum_martingale_step_eq 0 p (P'.avgWalkMatrix *ᵥ g), hwalk, mulVec_mulVec]
    have hrest :
        ∑ j : Fin L, ∑ u : S,
          (p ᵥ* (P.take j.succ.val j.succ.isLt.le).avgWalkMatrix) u *
            (P.diffMatrix j.succ *ᵥ
              ((P.drop (j.succ.val + 1) j.succ.isLt P.start).avgWalkMatrix *ᵥ g)) u ^ 2 =
        ∑ v : S, ((p ᵥ* P.avgMatrix 0) ᵥ* P'.avgWalkMatrix) v * g v ^ 2 -
          ∑ u : S, (p ᵥ* P.avgMatrix 0) u * (P'.avgWalkMatrix *ᵥ g) u ^ 2 := by
      rw [← sum_martingale_energy_eq_var P' (p ᵥ* P.avgMatrix 0) g]
      refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => ?_
      have htake : (P.take j.succ.val j.succ.isLt.le).avgWalkMatrix =
          P.avgMatrix 0 * (P'.take j.val j.isLt.le).avgWalkMatrix := by
        rw [avgWalkMatrix, List.ofFn_succ, List.prod_cons]
        rfl
      rw [htake, ← vecMul_vecMul, avgWalkMatrix_drop_succ]
      rfl
    rw [h0, hrest, hwalk, ← vecMul_vecMul]
    ring

/-- **Level-1 Fourier `L¹` bound for arbitrary width-`w` ROBPs** via the sharp level-1 inequality:
with acceptance probability `μ = (P.avgWalkMatrix *ᵥ (bitVal ℝ ∘ P.accept)) P.start`,
`L_{1,1}(bitVal ℝ ∘ P.eval) ≤ μ · √(2 L ln(1 / μ))`. -/
theorem fourierL1_one_bitVal_le_sqrt_log (P : ReadOnceProgram L S Bool) :
    fourierL1 1 (fun x => bitVal ℝ (P.eval x)) ≤
      ((P.avgWalkMatrix *ᵥ fun s => bitVal ℝ (P.accept s)) P.start) *
        √(2 * L * Real.log
          ((P.avgWalkMatrix *ᵥ fun s => bitVal ℝ (P.accept s)) P.start)⁻¹) := by
  let A : Set (Fin L → Bool) := {x | P.eval x = true}
  have hfun : (fun x => bitVal ℝ (P.eval x)) = A.indicator 1 := by
    funext x
    cases h : P.eval x <;> simp [A, bitVal, h]
  have hexp : 𝔼 x : Fin L → Bool, A.indicator (1 : (Fin L → Bool) → ℝ) x =
      (P.avgWalkMatrix *ᵥ fun s => bitVal ℝ (P.accept s)) P.start := by
    rw [← hfun, ← fourierCoeff_empty, P.fourierCoeff_eval_bitVal ∅, fourierMatrix_empty]
  have h := fourierL1_one_indicator_le A
  rw [Fintype.card_fin, hexp] at h
  simpa only [hfun] using h

end GeneralBounds

/-! ### Sharp length-independent Fourier `L¹` growth bounds for width-2 ROBPs -/

section WidthTwo

private theorem fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩
  rcases Nat.eq_zero_or_pos v with rfl | hpos
  · exact Or.inl rfl
  · have hv1 : v = 1 := by omega
    subst hv1
    exact Or.inr rfl

/-- Auxiliary two-state step evaluation for `Fin 2`. -/
private theorem fin_two_pair_cases (a b : Fin 2) (q : Fin 2 → ℝ) :
    (a = b ∧ (q a - q b) / 2 = 0 ∧ (q a + q b) / 2 = q a) ∨
    (a ≠ b ∧ |(q a - q b) / 2| = |q 0 - q 1| / 2 ∧
      (q a + q b) / 2 = (q 0 + q 1) / 2) := by
  rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl
  · exact Or.inl ⟨rfl, by ring, by ring⟩
  · exact Or.inr ⟨by decide, by rw [abs_div, abs_two], by ring⟩
  · refine Or.inr ⟨by decide, ?_, by ring⟩
    rw [abs_div, abs_two, abs_sub_comm]
  · exact Or.inl ⟨rfl, by ring, by ring⟩

/-- **One-layer width-2 oscillation contraction**: for every layer `j` of a width-2 ROBP and
every vector `q : Fin 2 → ℝ`, both `‖D_j q‖_∞` and the oscillation `|(D_j q) 0 - (D_j q) 1|` are
bounded by the oscillation drop `|q 0 - q 1| - |(A_j q) 0 - (A_j q) 1|`. -/
theorem width_two_layer_contraction {L : ℕ} (P : ReadOnceProgram L (Fin 2) Bool) (j : Fin L)
    (q : Fin 2 → ℝ) :
    vecLInfNorm (P.diffMatrix j *ᵥ q) ≤
        |q 0 - q 1| - |(P.avgMatrix j *ᵥ q) 0 - (P.avgMatrix j *ᵥ q) 1| ∧
      |(P.diffMatrix j *ᵥ q) 0 - (P.diffMatrix j *ᵥ q) 1| ≤
        |q 0 - q 1| - |(P.avgMatrix j *ᵥ q) 0 - (P.avgMatrix j *ᵥ q) 1| := by
  set d := |q 0 - q 1|
  have hd : 0 ≤ d := abs_nonneg _
  have hD0 : (P.diffMatrix j *ᵥ q) 0 = (q (P.step j 0 false) - q (P.step j 0 true)) / 2 :=
    P.diffMatrix_mulVec j q 0
  have hD1 : (P.diffMatrix j *ᵥ q) 1 = (q (P.step j 1 false) - q (P.step j 1 true)) / 2 :=
    P.diffMatrix_mulVec j q 1
  have hA0 : (P.avgMatrix j *ᵥ q) 0 = (q (P.step j 0 false) + q (P.step j 0 true)) / 2 :=
    P.avgMatrix_mulVec j q 0
  have hA1 : (P.avgMatrix j *ᵥ q) 1 = (q (P.step j 1 false) + q (P.step j 1 true)) / 2 :=
    P.avgMatrix_mulVec j q 1
  have hsub_le : ∀ a b : Fin 2, |q a - q b| ≤ d := fun a b => by
    rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl
    · simp [d]
    · exact le_rfl
    · rw [abs_sub_comm]
    · simp [d]
  have hmid : ∀ a : Fin 2, |(q 0 + q 1) / 2 - q a| = d / 2 := fun a => by
    rcases fin_two_cases a with rfl | rfl
    · have : (q 0 + q 1) / 2 - q 0 = -(q 0 - q 1) / 2 := by ring
      rw [this, abs_div, abs_neg, abs_two]
    · have : (q 0 + q 1) / 2 - q 1 = (q 0 - q 1) / 2 := by ring
      rw [this, abs_div, abs_two]
  rcases fin_two_pair_cases (P.step j 0 false) (P.step j 0 true) q with
    ⟨_, h0D, h0A⟩ | ⟨_, h0D, h0A⟩ <;>
  rcases fin_two_pair_cases (P.step j 1 false) (P.step j 1 true) q with
    ⟨_, h1D, h1A⟩ | ⟨_, h1D, h1A⟩
  · -- Neither row splits
    have hle : |(P.avgMatrix j *ᵥ q) 0 - (P.avgMatrix j *ᵥ q) 1| ≤ d := by
      rw [hA0, hA1, h0A, h1A]
      exact hsub_le _ _
    have hinf : vecLInfNorm (P.diffMatrix j *ᵥ q) ≤ 0 :=
      (vecLInfNorm_le_iff le_rfl).2 fun u => by
        rcases fin_two_cases u with rfl | rfl <;> simp [hD0, hD1, h0D, h1D]
    have hosc : |(P.diffMatrix j *ᵥ q) 0 - (P.diffMatrix j *ᵥ q) 1| = 0 := by
      simp [hD0, hD1, h0D, h1D]
    exact ⟨by linarith, by linarith⟩
  · -- Only row 1 splits
    have havg : |(P.avgMatrix j *ᵥ q) 0 - (P.avgMatrix j *ᵥ q) 1| = d / 2 := by
      rw [hA0, hA1, h0A, h1A, abs_sub_comm]
      exact hmid _
    have hinf : vecLInfNorm (P.diffMatrix j *ᵥ q) ≤ d / 2 :=
      (vecLInfNorm_le_iff (by linarith)).2 fun u => by
        rcases fin_two_cases u with rfl | rfl
        · rw [hD0, h0D, abs_zero]
          linarith
        · rw [hD1, h1D]
    have hosc : |(P.diffMatrix j *ᵥ q) 0 - (P.diffMatrix j *ᵥ q) 1| = d / 2 := by
      rw [hD0, h0D, zero_sub, abs_neg, hD1, h1D]
    exact ⟨by linarith, by linarith⟩
  · -- Only row 0 splits
    have havg : |(P.avgMatrix j *ᵥ q) 0 - (P.avgMatrix j *ᵥ q) 1| = d / 2 := by
      rw [hA0, hA1, h0A, h1A]
      exact hmid _
    have hinf : vecLInfNorm (P.diffMatrix j *ᵥ q) ≤ d / 2 :=
      (vecLInfNorm_le_iff (by linarith)).2 fun u => by
        rcases fin_two_cases u with rfl | rfl
        · rw [hD0, h0D]
        · rw [hD1, h1D, abs_zero]
          linarith
    have hosc : |(P.diffMatrix j *ᵥ q) 0 - (P.diffMatrix j *ᵥ q) 1| = d / 2 := by
      rw [hD1, h1D, sub_zero, hD0, h0D]
    exact ⟨by linarith, by linarith⟩
  · -- Both rows split: average vector is constant!
    have havg : |(P.avgMatrix j *ᵥ q) 0 - (P.avgMatrix j *ᵥ q) 1| = 0 := by
      rw [hA0, hA1, h0A, h1A, sub_self, abs_zero]
    have hinf : vecLInfNorm (P.diffMatrix j *ᵥ q) ≤ d :=
      (vecLInfNorm_le_iff hd).2 fun u => by
        rcases fin_two_cases u with rfl | rfl
        · rw [hD0, h0D]
          linarith
        · rw [hD1, h1D]
          linarith
    have hosc : |(P.diffMatrix j *ᵥ q) 0 - (P.diffMatrix j *ᵥ q) 1| ≤ d := by
      calc |(P.diffMatrix j *ᵥ q) 0 - (P.diffMatrix j *ᵥ q) 1|
          ≤ |(P.diffMatrix j *ᵥ q) 0| + |(P.diffMatrix j *ᵥ q) 1| := abs_sub _ _
        _ = d / 2 + d / 2 := by rw [hD0, hD1, h0D, h1D]
        _ = d := by ring
    exact ⟨by linarith, by linarith⟩

/-- Telescoping bound across all layers of a width-2 ROBP for both `‖D_j q_{j+1}‖_∞` and the
oscillation `|(D_j q_{j+1}) 0 - (D_j q_{j+1}) 1|`. -/
private theorem sum_width_two_telescoping : ∀ {L : ℕ} (P : ReadOnceProgram L (Fin 2) Bool)
    (g : Fin 2 → ℝ),
    (∑ j : Fin L,
        vecLInfNorm (P.diffMatrix j *ᵥ ((P.drop (j.val + 1) j.isLt 0).avgWalkMatrix *ᵥ g)) ≤
      |g 0 - g 1| - |(P.avgWalkMatrix *ᵥ g) 0 - (P.avgWalkMatrix *ᵥ g) 1|) ∧
    (∑ j : Fin L,
        |(P.diffMatrix j *ᵥ ((P.drop (j.val + 1) j.isLt 0).avgWalkMatrix *ᵥ g)) 0 -
          (P.diffMatrix j *ᵥ ((P.drop (j.val + 1) j.isLt 0).avgWalkMatrix *ᵥ g)) 1| ≤
      |g 0 - g 1| - |(P.avgWalkMatrix *ᵥ g) 0 - (P.avgWalkMatrix *ᵥ g) 1|)
  | 0, P, g => by
    simp [avgWalkMatrix]
  | L + 1, P, g => by
    let P' := P.tailProg P.start
    have ih := sum_width_two_telescoping P' g
    have hstep := P.width_two_layer_contraction 0 (P'.avgWalkMatrix *ᵥ g)
    have hwalk : P.avgWalkMatrix = P.avgMatrix 0 * P'.avgWalkMatrix := by
      rw [avgWalkMatrix, List.ofFn_succ, List.prod_cons]
      rfl
    have h0drop :
        (P.drop ((0 : Fin (L + 1)).val + 1) (0 : Fin (L + 1)).isLt 0).avgWalkMatrix =
          P'.avgWalkMatrix :=
      P.avgWalkMatrix_drop_one (Nat.zero_lt_succ L) 0
    constructor
    · rw [Fin.sum_univ_succ, h0drop, hwalk, ← mulVec_mulVec]
      have hrew : ∑ j : Fin L,
          vecLInfNorm (P.diffMatrix j.succ *ᵥ
            ((P.drop (j.succ.val + 1) j.succ.isLt 0).avgWalkMatrix *ᵥ g)) =
          ∑ j : Fin L,
            vecLInfNorm (P'.diffMatrix j *ᵥ
              ((P'.drop (j.val + 1) j.isLt 0).avgWalkMatrix *ᵥ g)) :=
        sum_congr rfl fun j _ => by rw [avgWalkMatrix_drop_succ]; rfl
      rw [hrew]
      linarith [hstep.1, ih.1]
    · rw [Fin.sum_univ_succ, h0drop, hwalk, ← mulVec_mulVec]
      have hrew : ∑ j : Fin L,
          |(P.diffMatrix j.succ *ᵥ
              ((P.drop (j.succ.val + 1) j.succ.isLt 0).avgWalkMatrix *ᵥ g)) 0 -
            (P.diffMatrix j.succ *ᵥ
              ((P.drop (j.succ.val + 1) j.succ.isLt 0).avgWalkMatrix *ᵥ g)) 1| =
          ∑ j : Fin L,
            |(P'.diffMatrix j *ᵥ
                ((P'.drop (j.val + 1) j.isLt 0).avgWalkMatrix *ᵥ g)) 0 -
              (P'.diffMatrix j *ᵥ
                ((P'.drop (j.val + 1) j.isLt 0).avgWalkMatrix *ᵥ g)) 1| :=
        sum_congr rfl fun j _ => by rw [avgWalkMatrix_drop_succ]; rfl
      rw [hrew]
      linarith [hstep.2, ih.2]

/-- **Inductive layer-splitting bound for width-2 ROBPs (all lengths `L`, all levels `k ≥ 1`)**:
for every width-2 read-once branching program `P`, every `k : ℕ`, and every readout vector
`g : Fin 2 → ℝ`,
`∑_{|T| = k + 1} ‖P.fourierMatrix T *ᵥ g‖_∞ ≤ |g 0 - g 1|`. -/
theorem sum_vecLInfNorm_fourierMatrix_width_two : ∀ (k : ℕ) {L : ℕ}
    (P : ReadOnceProgram L (Fin 2) Bool) (g : Fin 2 → ℝ),
    ∑ T : Finset (Fin L) with #T = k + 1, vecLInfNorm (P.fourierMatrix T *ᵥ g) ≤
      |g 0 - g 1|
  | 0, L, P, g => by
    have h1 : (univ.filter fun T : Finset (Fin L) => #T = 1) =
        univ.map ⟨fun j : Fin L => {j}, singleton_injective⟩ := by
      ext T
      simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk, card_eq_one]
      exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩
    rw [h1, sum_map]
    calc ∑ j : Fin L, vecLInfNorm (P.fourierMatrix {j} *ᵥ g)
        ≤ ∑ j : Fin L,
            vecLInfNorm (P.diffMatrix j *ᵥ ((P.drop (j.val + 1) j.isLt 0).avgWalkMatrix *ᵥ g)) := by
          refine sum_le_sum fun j _ => ?_
          rw [P.fourierMatrix_singleton j 0, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
          calc vecLInfNorm ((P.take j.val j.isLt.le).avgWalkMatrix *ᵥ _)
              ≤ rowL1Norm (P.take j.val j.isLt.le).avgWalkMatrix * vecLInfNorm _ :=
                vecLInfNorm_mulVec_le _ _
            _ ≤ 1 * vecLInfNorm _ :=
                mul_le_mul_of_nonneg_right (P.take j.val j.isLt.le).rowL1Norm_avgWalkMatrix_le_one
                  (vecLInfNorm_nonneg _)
            _ = vecLInfNorm _ := one_mul _
      _ ≤ |g 0 - g 1| - |(P.avgWalkMatrix *ᵥ g) 0 - (P.avgWalkMatrix *ᵥ g) 1| :=
          (sum_width_two_telescoping P g).1
      _ ≤ |g 0 - g 1| := by
          linarith [abs_nonneg ((P.avgWalkMatrix *ᵥ g) 0 - (P.avgWalkMatrix *ᵥ g) 1)]
  | k + 1, L, P, g => by
    rw [sum_card_succ_eq_sum_max]
    calc ∑ j : Fin L, ∑ T' : Finset (Fin j.val) with #T' = k + 1,
          vecLInfNorm (P.fourierMatrix (insert j (T'.map (Fin.castLEEmb j.isLt.le))) *ᵥ g)
        = ∑ j : Fin L, ∑ T' : Finset (Fin j.val) with #T' = k + 1,
            vecLInfNorm ((P.take j.val j.isLt.le).fourierMatrix T' *ᵥ
              (P.diffMatrix j *ᵥ ((P.drop (j.val + 1) j.isLt 0).avgWalkMatrix *ᵥ g))) := by
          refine sum_congr rfl fun j _ => sum_congr rfl fun T' _ => ?_
          rw [P.fourierMatrix_insert_max j T' 0, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      _ ≤ ∑ j : Fin L,
            |(P.diffMatrix j *ᵥ ((P.drop (j.val + 1) j.isLt 0).avgWalkMatrix *ᵥ g)) 0 -
              (P.diffMatrix j *ᵥ ((P.drop (j.val + 1) j.isLt 0).avgWalkMatrix *ᵥ g)) 1| :=
          sum_le_sum fun j _ => sum_vecLInfNorm_fourierMatrix_width_two k (P.take j.val j.isLt.le) _
      _ ≤ |g 0 - g 1| - |(P.avgWalkMatrix *ᵥ g) 0 - (P.avgWalkMatrix *ᵥ g) 1| :=
          (sum_width_two_telescoping P g).2
      _ ≤ |g 0 - g 1| := by
          linarith [abs_nonneg ((P.avgWalkMatrix *ᵥ g) 0 - (P.avgWalkMatrix *ᵥ g) 1)]

/-- Transporting a read-once branching program along a state equivalence preserves `eval`. -/
private def mapStates {L : ℕ} {S T X : Type*} (e : S ≃ T) (P : ReadOnceProgram L S X) :
    ReadOnceProgram L T X where
  start := e P.start
  step i t b := e (P.step i (e.symm t) b)
  accept t := P.accept (e.symm t)

private theorem finalState_mapStates {L : ℕ} {S T X : Type*} (e : S ≃ T)
    (P : ReadOnceProgram L S X) (x : Fin L → X) :
    (mapStates e P).finalState x = e (P.finalState x) := by
  suffices h : ∀ (m : ℕ) (step : Fin m → S → X → S) (s : S) (y : Fin m → X),
      Fin.foldl m (fun t i => e (step i (e.symm t) (y i))) (e s) =
        e (Fin.foldl m (fun s i => step i s (y i)) s) from
    h L P.step P.start x
  intro m
  induction m with
  | zero =>
    intro step s y
    simp [Fin.foldl_zero]
  | succ m ih =>
    intro step s y
    rw [Fin.foldl_succ, Fin.foldl_succ, Equiv.symm_apply_apply]
    exact ih (fun i => step i.succ) (step 0 s (y 0)) (Fin.tail y)

private theorem eval_mapStates {L : ℕ} {S T X : Type*} (e : S ≃ T)
    (P : ReadOnceProgram L S X) (x : Fin L → X) :
    (mapStates e P).eval x = P.eval x := by
  rw [eval, finalState_mapStates]
  simp [eval, mapStates]

/-- **Length-independent Fourier `L¹` bound for width-`≤ 2` ROBPs (`0/1` reading)**:
every read-once branching program of width at most `2` and arbitrary length `L` satisfies
`L_{1,k}(bitVal ℝ ∘ P.eval) ≤ 1` for every level `k ≥ 1`. -/
theorem fourierL1_bitVal_le_one_of_card_le_two {L : ℕ} {S : Type*} [Fintype S]
    (hcard : Fintype.card S ≤ 2) (P : ReadOnceProgram L S Bool) {k : ℕ} (hk : 1 ≤ k) :
    fourierL1 k (fun x => bitVal ℝ (P.eval x)) ≤ 1 := by
  have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨P.start⟩
  rcases Nat.lt_or_eq_of_le hcard with hlt | h2
  · have h1 : Fintype.card S = 1 := by omega
    have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have hconst : (fun x => bitVal ℝ (P.eval x)) = fun _ => bitVal ℝ (P.accept P.start) := by
      funext x
      rw [eval, Subsingleton.elim (P.finalState x) P.start]
    rw [hconst, fourierL1_const (by omega)]
    exact zero_le_one
  · let e : S ≃ Fin 2 := Fintype.equivFinOfCardEq h2
    let Q := mapStates e P
    have heval : (fun x => bitVal ℝ (P.eval x)) = fun x => bitVal ℝ (Q.eval x) := by
      funext x
      rw [eval_mapStates]
    rw [heval]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    calc fourierL1 (m + 1) (fun x => bitVal ℝ (Q.eval x))
        = ∑ T : Finset (Fin L) with #T = m + 1,
            |(Q.fourierMatrix T *ᵥ fun s => bitVal ℝ (Q.accept s)) Q.start| := by
          rw [fourierL1]
          exact sum_congr rfl fun T _ => by rw [Q.fourierCoeff_eval_bitVal T]
      _ ≤ ∑ T : Finset (Fin L) with #T = m + 1,
            vecLInfNorm (Q.fourierMatrix T *ᵥ fun s => bitVal ℝ (Q.accept s)) :=
          sum_le_sum fun T _ => abs_le_vecLInfNorm _ Q.start
      _ ≤ |bitVal ℝ (Q.accept 0) - bitVal ℝ (Q.accept 1)| :=
          sum_vecLInfNorm_fourierMatrix_width_two m Q (fun s => bitVal ℝ (Q.accept s))
      _ ≤ 1 := by
          cases Q.accept 0 <;> cases Q.accept 1 <;> norm_num [bitVal]

/-- **Length-independent Fourier `L¹` bound for width-`≤ 2` ROBPs (`±1` reading)**:
every read-once branching program of width at most `2` and arbitrary length `L` satisfies
`L_{1,k}(signVal ∘ P.eval) ≤ 2` for every level `k ≥ 1`. -/
theorem fourierL1_signVal_le_two_of_card_le_two {L : ℕ} {S : Type*} [Fintype S]
    (hcard : Fintype.card S ≤ 2) (P : ReadOnceProgram L S Bool) {k : ℕ} (hk : 1 ≤ k) :
    fourierL1 k (fun x => signVal (P.eval x)) ≤ 2 := by
  rw [fourierL1_signVal_eq_two_mul_bitVal (by omega)]
  linarith [fourierL1_bitVal_le_one_of_card_le_two hcard P hk]

end WidthTwo

end Cslib.BranchingPrograms.ReadOnceProgram

/-! ### Regular and permutation ROBPs of arbitrary width: length-independent `L_{1,k}` bounds -/

namespace Cslib.BranchingPrograms.ReadOnceProgram

open Finset Matrix Cslib.BitString
open scoped BigOperators

section Regular

variable {L : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- A read-once branching program over `Bool` is *regular* when at every layer `i` every state
`v` has in-degree `2` (equivalently, every `P.avgMatrix i` is doubly stochastic). -/
@[expose] def IsRegular (P : ReadOnceProgram L S Bool) : Prop :=
  ∀ (i : Fin L) (v : S), #(univ.filter fun p : S × Bool => P.step i p.1 p.2 = v) = 2

/-- A read-once branching program over `Bool` is a *permutation branching program* when every
layer transition `u ↦ P.step i u b` is a bijection on `S`. -/
@[expose] def IsPermutation (P : ReadOnceProgram L S Bool) : Prop :=
  ∀ (i : Fin L) (b : Bool), Function.Bijective fun u : S => P.step i u b

/-- Every permutation read-once branching program is regular. -/
theorem IsPermutation.isRegular {P : ReadOnceProgram L S Bool} (hperm : P.IsPermutation) :
    P.IsRegular := by
  intro i v
  obtain ⟨u₀, hu₀⟩ := (hperm i false).2 v
  obtain ⟨u₁, hu₁⟩ := (hperm i true).2 v
  have hset : (univ.filter fun p : S × Bool => P.step i p.1 p.2 = v) =
      {(u₀, false), (u₁, true)} := by
    ext ⟨u, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    cases b
    · simp only [Bool.false_eq_true, and_false, or_false, and_true]
      exact ⟨fun h => (hperm i false).1 (h.trans hu₀.symm), fun h => h ▸ hu₀⟩
    · simp only [Bool.true_eq_false, and_false, false_or, and_true]
      exact ⟨fun h => (hperm i true).1 (h.trans hu₁.symm), fun h => h ▸ hu₁⟩
  rw [hset, card_pair (by simp)]

theorem IsRegular.take {P : ReadOnceProgram L S Bool} (hreg : P.IsRegular)
    (m : ℕ) (hm : m ≤ L) : (P.take m hm).IsRegular :=
  fun i v => hreg (i.castLE hm) v

theorem IsRegular.drop {P : ReadOnceProgram L S Bool} (hreg : P.IsRegular)
    (m : ℕ) (hm : m ≤ L) (s : S) : (P.drop m hm s).IsRegular :=
  fun i v => hreg ⟨m + i.val, by omega⟩ v

theorem IsRegular.tailProg {P : ReadOnceProgram (L + 1) S Bool} (hreg : P.IsRegular) (s : S) :
    (P.tailProg s).IsRegular :=
  fun i v => hreg i.succ v

/-- **Regular summation identity**: at a regular layer `i`, summing `φ (step i u false) +
φ (step i u true)` over all states `u` equals `2 * ∑ s, φ s`. -/
theorem IsRegular.sum_step_eq_two_mul {P : ReadOnceProgram L S Bool} (hreg : P.IsRegular)
    (i : Fin L) (φ : S → ℝ) :
    ∑ u : S, (φ (P.step i u false) + φ (P.step i u true)) = 2 * ∑ s : S, φ s := by
  have hpair : ∑ u : S, (φ (P.step i u false) + φ (P.step i u true)) =
      ∑ p : S × Bool, φ (P.step i p.1 p.2) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_bool, add_comm]
  rw [hpair, ← sum_fiberwise_of_maps_to (g := fun p : S × Bool => P.step i p.1 p.2)
    (t := (univ : Finset S)) (fun _ _ => mem_univ _), mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have hcongr : ∑ p ∈ univ.filter (fun p : S × Bool => P.step i p.1 p.2 = s),
      φ (P.step i p.1 p.2) =
      ∑ _p ∈ univ.filter (fun p : S × Bool => P.step i p.1 p.2 = s), φ s :=
    sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]
  rw [hcongr, sum_const, hreg i s, nsmul_eq_mul]
  norm_num

/-- Every column of `P.avgMatrix i` sums to `1` in a regular ROBP (doubly stochastic). -/
theorem IsRegular.sum_col_avgMatrix {P : ReadOnceProgram L S Bool} (hreg : P.IsRegular)
    (i : Fin L) (v : S) : ∑ u : S, P.avgMatrix i u v = 1 := by
  have hsum := hreg.sum_step_eq_two_mul i (fun s => if s = v then (1 : ℝ) else 0)
  simp only [sum_ite_eq', mem_univ, ite_true, mul_one] at hsum
  calc ∑ u : S, P.avgMatrix i u v
      = (1 / 2 : ℝ) * ∑ u : S,
          ((if P.step i u false = v then (1 : ℝ) else 0) +
            (if P.step i u true = v then (1 : ℝ) else 0)) := by
        rw [mul_sum]
        rfl
    _ = (1 / 2 : ℝ) * 2 := by rw [hsum]
    _ = 1 := by norm_num

/-- Doubly stochastic average transition matrices contract the `ℓ¹` norm on column vectors. -/
theorem IsRegular.vecL1Norm_avgMatrix_mulVec_le {P : ReadOnceProgram L S Bool}
    (hreg : P.IsRegular) (i : Fin L) (v : S → ℝ) :
    vecL1Norm (P.avgMatrix i *ᵥ v) ≤ vecL1Norm v := by
  calc ∑ u : S, |(P.avgMatrix i *ᵥ v) u|
      ≤ ∑ u : S, ∑ s : S, P.avgMatrix i u s * |v s| := by
        refine sum_le_sum fun u _ => (abs_sum_le_sum_abs _ _).trans_eq ?_
        refine sum_congr rfl fun s _ => ?_
        rw [abs_mul, abs_of_nonneg (P.avgMatrix_nonneg i u s)]
    _ = ∑ s : S, (∑ u : S, P.avgMatrix i u s) * |v s| := by
        rw [sum_comm]
        simp only [sum_mul]
    _ = ∑ s : S, |v s| := by
        simp only [hreg.sum_col_avgMatrix i, one_mul]

/-- The full uniform random-walk matrix of a regular ROBP contracts the `ℓ¹` norm. -/
theorem IsRegular.vecL1Norm_avgWalkMatrix_mulVec_le : ∀ {L : ℕ} {P : ReadOnceProgram L S Bool},
    P.IsRegular → ∀ (v : S → ℝ), vecL1Norm (P.avgWalkMatrix *ᵥ v) ≤ vecL1Norm v
  | 0, P, _, v => by
    simp [avgWalkMatrix]
  | L + 1, P, hreg, v => by
    have hwalk : P.avgWalkMatrix = P.avgMatrix 0 * (P.tailProg P.start).avgWalkMatrix := by
      rw [avgWalkMatrix, List.ofFn_succ, List.prod_cons]
      rfl
    rw [hwalk, ← mulVec_mulVec]
    exact (hreg.vecL1Norm_avgMatrix_mulVec_le 0 _).trans
      ((hreg.tailProg P.start).vecL1Norm_avgWalkMatrix_mulVec_le v)

/-- **Regular-layer `ℓ²` parallelogram energy conservation**:
`∑ u, (A_i v u)² + ∑ u, (D_i v u)² = ∑ u, v u²`. -/
theorem IsRegular.sum_sq_avgMatrix_add_diffMatrix {P : ReadOnceProgram L S Bool}
    (hreg : P.IsRegular) (i : Fin L) (v : S → ℝ) :
    ∑ u : S, (P.avgMatrix i *ᵥ v) u ^ 2 + ∑ u : S, (P.diffMatrix i *ᵥ v) u ^ 2 =
      ∑ u : S, v u ^ 2 := by
  rw [← sum_add_distrib]
  have hterm : ∀ u : S, (P.avgMatrix i *ᵥ v) u ^ 2 + (P.diffMatrix i *ᵥ v) u ^ 2 =
      (1 / 2 : ℝ) * (v (P.step i u false) ^ 2 + v (P.step i u true) ^ 2) := fun u => by
    rw [P.avgMatrix_mulVec i v u, P.diffMatrix_mulVec i v u]
    ring
  simp_rw [hterm, ← mul_sum, hreg.sum_step_eq_two_mul i (fun s => v s ^ 2)]
  ring

/-- **Exact quadratic potential drop for `{0, 1}`-valued indicators at a regular layer**:
for every `E : Finset S` with indicator `c u = 1_{u ∈ E}`,
`pairDiffPotential c - pairDiffPotential (A_i c) = (vecL1Norm (D_i c))²`,
and moreover `vecL1Norm (D_i c)` is a natural number, yielding the linear potential drop
`vecL1Norm (D_i c) + pairDiffPotential (A_i c) ≤ pairDiffPotential c`. -/
theorem IsRegular.pairDiffPotential_sub_avgMatrix_indicator {P : ReadOnceProgram L S Bool}
    (hreg : P.IsRegular) (i : Fin L) (E : Finset S) :
    let c : S → ℝ := fun u => if u ∈ E then 1 else 0
    pairDiffPotential c - pairDiffPotential (P.avgMatrix i *ᵥ c) =
        (vecL1Norm (P.diffMatrix i *ᵥ c)) ^ 2 ∧
      vecL1Norm (P.diffMatrix i *ᵥ c) + pairDiffPotential (P.avgMatrix i *ᵥ c) ≤
        pairDiffPotential c := by
  intro c
  let S00 : Finset S := univ.filter fun u => P.step i u false ∉ E ∧ P.step i u true ∉ E
  let S11 : Finset S := univ.filter fun u => P.step i u false ∈ E ∧ P.step i u true ∈ E
  let S01 : Finset S := univ.filter fun u =>
    (P.step i u false ∈ E ∧ P.step i u true ∉ E) ∨ (P.step i u false ∉ E ∧ P.step i u true ∈ E)
  have hpart : ∀ u : S,
      ((if u ∈ S00 then (1 : ℝ) else 0) + (if u ∈ S11 then 1 else 0) +
        (if u ∈ S01 then 1 else 0)) = 1 := fun u => by
    by_cases h0 : P.step i u false ∈ E <;> by_cases h1 : P.step i u true ∈ E <;>
      simp [S00, S11, S01, h0, h1]
  have hcard_sum : (#S00 : ℝ) + (#S11 : ℝ) + (#S01 : ℝ) = (Fintype.card S : ℝ) := by
    have h1 := sum_congr (s₁ := (univ : Finset S)) rfl fun u _ => hpart u
    simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
      nsmul_eq_mul, mul_one, card_univ] at h1
    exact h1
  have hreg_sum := hreg.sum_step_eq_two_mul i c
  have hsum_c : ∑ s : S, c s = (#E : ℝ) := by
    simp only [c, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have hsum_step : ∑ u : S, (c (P.step i u false) + c (P.step i u true)) =
      2 * (#S11 : ℝ) + (#S01 : ℝ) := by
    have hpt : ∀ u : S, c (P.step i u false) + c (P.step i u true) =
        2 * (if u ∈ S11 then (1 : ℝ) else 0) + (if u ∈ S01 then 1 else 0) := fun u => by
      by_cases h0 : P.step i u false ∈ E <;> by_cases h1 : P.step i u true ∈ E <;>
        simp [c, S11, S01, h0, h1]
      norm_num
    simp_rw [hpt]
    rw [sum_add_distrib, ← mul_sum]
    simp only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have hdeg_real : 2 * (#S11 : ℝ) + (#S01 : ℝ) = 2 * (#E : ℝ) := by
    linarith [hreg_sum, hsum_c, hsum_step]
  have hdeg_nat : 2 * #S11 + #S01 = 2 * #E := by exact_mod_cast hdeg_real
  have hS01_even : ∃ m : ℕ, #S01 = 2 * m := ⟨#E - #S11, by omega⟩
  obtain ⟨m, hm⟩ := hS01_even
  -- Compute `vecL1Norm (P.diffMatrix i *ᵥ c) = #S01 / 2 = m`.
  have hD_norm : vecL1Norm (P.diffMatrix i *ᵥ c) = (#S01 : ℝ) / 2 := by
    have hpt : ∀ u : S, |(P.diffMatrix i *ᵥ c) u| = if u ∈ S01 then (1 / 2 : ℝ) else 0 :=
      fun u => by
        rw [P.diffMatrix_mulVec i c u]
        by_cases h0 : P.step i u false ∈ E <;> by_cases h1 : P.step i u true ∈ E <;>
          simp [c, S01, h0, h1]
        norm_num
    rw [vecL1Norm]
    simp_rw [hpt, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    ring
  -- Compute `pairDiffPotential (P.avgMatrix i *ᵥ c)`.
  let f : S → ℝ := P.avgMatrix i *ᵥ c
  have hf_val : ∀ u : S,
      (u ∈ S00 → f u = 0) ∧ (u ∈ S01 → f u = 1 / 2) ∧ (u ∈ S11 → f u = 1) := fun u => by
    refine ⟨fun hu => ?_, fun hu => ?_, fun hu => ?_⟩
    · have h := (mem_filter.1 hu).2
      simp only [f, P.avgMatrix_mulVec, c, ite_eq_right h.1, ite_eq_right h.2]
      norm_num
    · have h := (mem_filter.1 hu).2
      rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · simp only [f, P.avgMatrix_mulVec, c, ite_eq_left h0, ite_eq_right h1]
        norm_num
      · simp only [f, P.avgMatrix_mulVec, c, ite_eq_right h0, ite_eq_left h1]
        norm_num
    · have h := (mem_filter.1 hu).2
      simp only [f, P.avgMatrix_mulVec, c, ite_eq_left h.1, ite_eq_left h.2]
      norm_num
  have hsum_row : ∀ u : S, ∑ v : S, |f u - f v| =
      (if u ∈ S00 then (#S01 : ℝ) / 2 + (#S11 : ℝ) else 0) +
      (if u ∈ S01 then (#S00 : ℝ) / 2 + (#S11 : ℝ) / 2 else 0) +
      (if u ∈ S11 then (#S00 : ℝ) + (#S01 : ℝ) / 2 else 0) := fun u => by
    have hsplit_v : ∀ g : S → ℝ,
        ∑ v : S, g v = (∑ v ∈ S00, g v) + (∑ v ∈ S01, g v) + (∑ v ∈ S11, g v) := fun g => by
      have hdisj01 : Disjoint S00 S01 := Finset.disjoint_left.2 fun v h0 h1 => by
        simp only [S00, S01, mem_filter, mem_univ, true_and] at h0 h1
        tauto
      have hdisj01_11 : Disjoint (S00 ∪ S01) S11 := Finset.disjoint_left.2 fun v h0 h1 => by
        simp only [mem_union, S00, S01, S11, mem_filter, mem_univ, true_and] at h0 h1
        tauto
      have hunion : S00 ∪ S01 ∪ S11 = univ := by
        ext v
        simp only [mem_union, S00, S01, S11, mem_filter, mem_univ, true_and, iff_true]
        tauto
      rw [← hunion, sum_union hdisj01_11, sum_union hdisj01]
    rw [hsplit_v]
    by_cases h0 : P.step i u false ∈ E <;> by_cases h1 : P.step i u true ∈ E
    · have hu11 : u ∈ S11 := mem_filter.2 ⟨mem_univ u, h0, h1⟩
      have hu00 : u ∉ S00 := by simp [S00, h0]
      have hu01 : u ∉ S01 := by simp [S01, h0, h1]
      rw [ite_eq_right hu00, ite_eq_right hu01, ite_eq_left hu11, zero_add, zero_add]
      have s0 : ∑ v ∈ S00, |f u - f v| = (#S00 : ℝ) := by
        calc ∑ v ∈ S00, |f u - f v| = ∑ _v ∈ S00, (1 : ℝ) :=
              sum_congr rfl fun v hv => by rw [(hf_val u).2.2 hu11, (hf_val v).1 hv]; norm_num
          _ = (#S00 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      have s1 : ∑ v ∈ S01, |f u - f v| = (#S01 : ℝ) / 2 := by
        calc ∑ v ∈ S01, |f u - f v| = ∑ _v ∈ S01, (1 / 2 : ℝ) :=
              sum_congr rfl fun v hv => by rw [(hf_val u).2.2 hu11, (hf_val v).2.1 hv]; norm_num
          _ = (#S01 : ℝ) / 2 := by rw [sum_const, nsmul_eq_mul]; ring
      have s2 : ∑ v ∈ S11, |f u - f v| = 0 :=
        sum_eq_zero fun v hv => by rw [(hf_val u).2.2 hu11, (hf_val v).2.2 hv]; norm_num
      rw [s0, s1, s2, add_zero]
    · have hu01 : u ∈ S01 := mem_filter.2 ⟨mem_univ u, Or.inl ⟨h0, h1⟩⟩
      have hu00 : u ∉ S00 := by simp [S00, h0]
      have hu11 : u ∉ S11 := by simp [S11, h1]
      rw [ite_eq_right hu00, ite_eq_left hu01, ite_eq_right hu11, zero_add, add_zero]
      have s0 : ∑ v ∈ S00, |f u - f v| = (#S00 : ℝ) / 2 := by
        calc ∑ v ∈ S00, |f u - f v| = ∑ _v ∈ S00, (1 / 2 : ℝ) :=
              sum_congr rfl fun v hv => by rw [(hf_val u).2.1 hu01, (hf_val v).1 hv]; norm_num
          _ = (#S00 : ℝ) / 2 := by rw [sum_const, nsmul_eq_mul]; ring
      have s1 : ∑ v ∈ S01, |f u - f v| = 0 :=
        sum_eq_zero fun v hv => by rw [(hf_val u).2.1 hu01, (hf_val v).2.1 hv]; norm_num
      have s2 : ∑ v ∈ S11, |f u - f v| = (#S11 : ℝ) / 2 := by
        calc ∑ v ∈ S11, |f u - f v| = ∑ _v ∈ S11, (1 / 2 : ℝ) :=
              sum_congr rfl fun v hv => by rw [(hf_val u).2.1 hu01, (hf_val v).2.2 hv]; norm_num
          _ = (#S11 : ℝ) / 2 := by rw [sum_const, nsmul_eq_mul]; ring
      rw [s0, s1, s2, add_zero]
    · have hu01 : u ∈ S01 := mem_filter.2 ⟨mem_univ u, Or.inr ⟨h0, h1⟩⟩
      have hu00 : u ∉ S00 := by simp [S00, h1]
      have hu11 : u ∉ S11 := by simp [S11, h0]
      rw [ite_eq_right hu00, ite_eq_left hu01, ite_eq_right hu11, zero_add, add_zero]
      have s0 : ∑ v ∈ S00, |f u - f v| = (#S00 : ℝ) / 2 := by
        calc ∑ v ∈ S00, |f u - f v| = ∑ _v ∈ S00, (1 / 2 : ℝ) :=
              sum_congr rfl fun v hv => by rw [(hf_val u).2.1 hu01, (hf_val v).1 hv]; norm_num
          _ = (#S00 : ℝ) / 2 := by rw [sum_const, nsmul_eq_mul]; ring
      have s1 : ∑ v ∈ S01, |f u - f v| = 0 :=
        sum_eq_zero fun v hv => by rw [(hf_val u).2.1 hu01, (hf_val v).2.1 hv]; norm_num
      have s2 : ∑ v ∈ S11, |f u - f v| = (#S11 : ℝ) / 2 := by
        calc ∑ v ∈ S11, |f u - f v| = ∑ _v ∈ S11, (1 / 2 : ℝ) :=
              sum_congr rfl fun v hv => by rw [(hf_val u).2.1 hu01, (hf_val v).2.2 hv]; norm_num
          _ = (#S11 : ℝ) / 2 := by rw [sum_const, nsmul_eq_mul]; ring
      rw [s0, s1, s2, add_zero]
    · have hu00 : u ∈ S00 := mem_filter.2 ⟨mem_univ u, h0, h1⟩
      have hu01 : u ∉ S01 := by simp [S01, h0, h1]
      have hu11 : u ∉ S11 := by simp [S11, h0]
      rw [ite_eq_left hu00, ite_eq_right hu01, ite_eq_right hu11, add_zero, add_zero]
      have s0 : ∑ v ∈ S00, |f u - f v| = 0 :=
        sum_eq_zero fun v hv => by rw [(hf_val u).1 hu00, (hf_val v).1 hv]; norm_num
      have s1 : ∑ v ∈ S01, |f u - f v| = (#S01 : ℝ) / 2 := by
        calc ∑ v ∈ S01, |f u - f v| = ∑ _v ∈ S01, (1 / 2 : ℝ) :=
              sum_congr rfl fun v hv => by rw [(hf_val u).1 hu00, (hf_val v).2.1 hv]; norm_num
          _ = (#S01 : ℝ) / 2 := by rw [sum_const, nsmul_eq_mul]; ring
      have s2 : ∑ v ∈ S11, |f u - f v| = (#S11 : ℝ) := by
        calc ∑ v ∈ S11, |f u - f v| = ∑ _v ∈ S11, (1 : ℝ) :=
              sum_congr rfl fun v hv => by rw [(hf_val u).1 hu00, (hf_val v).2.2 hv]; norm_num
          _ = (#S11 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      rw [s0, s1, s2, zero_add]
  have hpot_f : pairDiffPotential f =
      (#S00 : ℝ) * (#S11 : ℝ) + (1 / 2 : ℝ) * (#S01 : ℝ) * ((#S00 : ℝ) + (#S11 : ℝ)) := by
    rw [pairDiffPotential]
    simp_rw [hsum_row, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
      nsmul_eq_mul]
    ring
  have hpot_c : pairDiffPotential c = (#E : ℝ) * ((Fintype.card S : ℝ) - (#E : ℝ)) := by
    rw [pairDiffPotential_indicator, Nat.cast_sub (card_le_univ E)]
  have hquad :
      pairDiffPotential c - pairDiffPotential f = (vecL1Norm (P.diffMatrix i *ᵥ c)) ^ 2 := by
    rw [hpot_c, hpot_f, hD_norm]
    nlinarith [hcard_sum, hdeg_real]
  have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hnat : m ≤ m * m := Nat.le_mul_self m
    have hreal : (m : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast hnat
    linarith [sq (m : ℝ)]
  have hD_eq_m : vecL1Norm (P.diffMatrix i *ᵥ c) = (m : ℝ) := by
    rw [hD_norm, hm]
    push_cast
    ring
  refine ⟨hquad, ?_⟩
  dsimp only [f] at hquad
  rw [hD_eq_m] at hquad ⊢
  linarith

/-- **General regular-layer potential drop**: at every regular layer `i` and for every real state
vector `q : S → ℝ`,
`vecL1Norm (D_i q) + pairDiffPotential (A_i q) ≤ pairDiffPotential q`. -/
theorem IsRegular.vecL1Norm_diffMatrix_add_pairDiffPotential_le {P : ReadOnceProgram L S Bool}
    (hreg : P.IsRegular) (i : Fin L) (q : S → ℝ) :
    vecL1Norm (P.diffMatrix i *ᵥ q) + pairDiffPotential (P.avgMatrix i *ᵥ q) ≤
      pairDiffPotential q := by
  obtain ⟨c₀, r, δ, E, hδ, _, hrep, habs⟩ := exists_threshold_decomp q
  let ind : Fin r → S → ℝ := fun j u => if u ∈ E j then 1 else 0
  have hq_eq : q = (fun _ => c₀) + ∑ j : Fin r, δ j • ind j := by
    funext u
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind]
    exact hrep u
  have hpot_q : pairDiffPotential q = ∑ j : Fin r, δ j * pairDiffPotential (ind j) := by
    rw [pairDiffPotential]
    simp_rw [habs, pairDiffPotential]
    have hswap : ∑ u : S, ∑ v : S,
        ∑ j : Fin r, δ j * |ind j u - ind j v| =
        ∑ j : Fin r, δ j * ∑ u : S, ∑ v : S, |ind j u - ind j v| := by
      have h1 : ∀ u : S,
          ∑ v : S, ∑ j : Fin r, δ j * |ind j u - ind j v| =
          ∑ j : Fin r, δ j * ∑ v : S, |ind j u - ind j v| := fun u => by
        rw [sum_comm]
        simp only [mul_sum]
      simp_rw [h1]
      rw [sum_comm]
      simp only [mul_sum]
    rw [hswap, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  have hD_const : P.diffMatrix i *ᵥ (fun _ : S => c₀) = 0 := by
    have h1 : (fun _ : S => c₀) = c₀ • (1 : S → ℝ) := by funext u; simp
    rw [h1, mulVec_smul, P.diffMatrix_mulVec_one, smul_zero]
  have hA_const : P.avgMatrix i *ᵥ (fun _ : S => c₀) = fun _ => c₀ := by
    funext u
    rw [P.avgMatrix_mulVec]
    ring
  have hmul_sum : ∀ (M : Matrix S S ℝ) (f : Fin r → S → ℝ),
      M *ᵥ (∑ j : Fin r, f j) = ∑ j : Fin r, M *ᵥ f j := fun M f => by
    funext u
    simp only [mulVec, dotProduct, Finset.sum_apply, mul_sum]
    exact sum_comm
  have hD_tri : ∀ (t : Finset (Fin r)) (f : Fin r → S → ℝ),
      vecL1Norm (∑ j ∈ t, f j) ≤ ∑ j ∈ t, vecL1Norm (f j) := fun t f => by
    induction t using Finset.induction_on with
    | empty => simp [vecL1Norm]
    | insert j t hj ih =>
      rw [sum_insert hj, sum_insert hj]
      exact (vecL1Norm_add_le _ _).trans (add_le_add le_rfl ih)
  have hP_tri : ∀ (t : Finset (Fin r)) (f : Fin r → S → ℝ),
      pairDiffPotential (∑ j ∈ t, f j) ≤ ∑ j ∈ t, pairDiffPotential (f j) := fun t f => by
    induction t using Finset.induction_on with
    | empty => simp [pairDiffPotential]
    | insert j t hj ih =>
      rw [sum_insert hj, sum_insert hj]
      exact (pairDiffPotential_add_le _ _).trans (add_le_add le_rfl ih)
  have hD_le : vecL1Norm (P.diffMatrix i *ᵥ q) ≤
      ∑ j : Fin r, δ j * vecL1Norm (P.diffMatrix i *ᵥ ind j) := by
    rw [hq_eq, mulVec_add, hD_const, zero_add, hmul_sum]
    calc vecL1Norm (∑ j : Fin r, P.diffMatrix i *ᵥ (δ j • ind j))
        ≤ ∑ j : Fin r, vecL1Norm (P.diffMatrix i *ᵥ (δ j • ind j)) := hD_tri _ _
      _ = ∑ j : Fin r, δ j * vecL1Norm (P.diffMatrix i *ᵥ ind j) := by
          refine sum_congr rfl fun j _ => ?_
          rw [mulVec_smul, vecL1Norm_smul, abs_of_nonneg (hδ j)]
  have hA_le : pairDiffPotential (P.avgMatrix i *ᵥ q) ≤
      ∑ j : Fin r, δ j * pairDiffPotential (P.avgMatrix i *ᵥ ind j) := by
    rw [hq_eq, mulVec_add, hA_const, hmul_sum]
    have hshift : pairDiffPotential ((fun _ => c₀) + ∑ j : Fin r, P.avgMatrix i *ᵥ (δ j • ind j)) =
        pairDiffPotential (∑ j : Fin r, P.avgMatrix i *ᵥ (δ j • ind j)) :=
      pairDiffPotential_add_const c₀ _
    rw [hshift]
    calc pairDiffPotential (∑ j : Fin r, P.avgMatrix i *ᵥ (δ j • ind j))
        ≤ ∑ j : Fin r, pairDiffPotential (P.avgMatrix i *ᵥ (δ j • ind j)) := hP_tri _ _
      _ = ∑ j : Fin r, δ j * pairDiffPotential (P.avgMatrix i *ᵥ ind j) := by
          refine sum_congr rfl fun j _ => ?_
          rw [mulVec_smul, pairDiffPotential_smul, abs_of_nonneg (hδ j)]
  calc vecL1Norm (P.diffMatrix i *ᵥ q) + pairDiffPotential (P.avgMatrix i *ᵥ q)
      ≤ ∑ j : Fin r, δ j * vecL1Norm (P.diffMatrix i *ᵥ ind j) +
        ∑ j : Fin r, δ j * pairDiffPotential (P.avgMatrix i *ᵥ ind j) := add_le_add hD_le hA_le
    _ = ∑ j : Fin r, δ j *
          (vecL1Norm (P.diffMatrix i *ᵥ ind j) + pairDiffPotential (P.avgMatrix i *ᵥ ind j)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j : Fin r, δ j * pairDiffPotential (ind j) :=
        sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hreg.pairDiffPotential_sub_avgMatrix_indicator i (E j)).2
            (hδ j)
    _ = pairDiffPotential q := hpot_q.symm

/-- Telescoping bound on `∑ j, ‖D_j q_{j+1}‖₁` across all layers of a regular ROBP. -/
private theorem IsRegular.sum_vecL1Norm_diffMatrix_le :
    ∀ {L : ℕ} {P : ReadOnceProgram L S Bool}, P.IsRegular → ∀ (g : S → ℝ),
    ∑ j : Fin L,
        vecL1Norm (P.diffMatrix j *ᵥ ((P.drop (j.val + 1) j.isLt P.start).avgWalkMatrix *ᵥ g)) ≤
      pairDiffPotential g - pairDiffPotential (P.avgWalkMatrix *ᵥ g)
  | 0, P, _, g => by
    simp [avgWalkMatrix]
  | L + 1, P, hreg, g => by
    let P' := P.tailProg P.start
    have ih := (hreg.tailProg P.start).sum_vecL1Norm_diffMatrix_le g
    have hstep := hreg.vecL1Norm_diffMatrix_add_pairDiffPotential_le 0 (P'.avgWalkMatrix *ᵥ g)
    have hwalk : P.avgWalkMatrix = P.avgMatrix 0 * P'.avgWalkMatrix := by
      rw [avgWalkMatrix, List.ofFn_succ, List.prod_cons]
      rfl
    have h0drop :
        (P.drop ((0 : Fin (L + 1)).val + 1) (0 : Fin (L + 1)).isLt P.start).avgWalkMatrix =
          P'.avgWalkMatrix :=
      P.avgWalkMatrix_drop_one (Nat.zero_lt_succ L) P.start
    rw [Fin.sum_univ_succ, h0drop, hwalk, ← mulVec_mulVec]
    have hrew : ∑ j : Fin L,
        vecL1Norm (P.diffMatrix j.succ *ᵥ
          ((P.drop (j.succ.val + 1) j.succ.isLt P.start).avgWalkMatrix *ᵥ g)) =
        ∑ j : Fin L,
          vecL1Norm (P'.diffMatrix j *ᵥ
            ((P'.drop (j.val + 1) j.isLt P'.start).avgWalkMatrix *ᵥ g)) :=
      sum_congr rfl fun j _ => by rw [avgWalkMatrix_drop_succ]; rfl
    rw [hrew]
    linarith

/-- **Inductive layer-splitting bound for regular width-`w` ROBPs (all widths `w`, all lengths
`L`, all levels `k ≥ 1`)**:
`∑_{|T| = k + 1} ‖P.fourierMatrix T *ᵥ g‖₁ ≤ (w - 1)^k · pairDiffPotential g`. -/
theorem IsRegular.sum_vecL1Norm_fourierMatrix_le :
    ∀ (k : ℕ) {L : ℕ} {P : ReadOnceProgram L S Bool}, P.IsRegular → ∀ (g : S → ℝ),
    ∑ T : Finset (Fin L) with #T = k + 1, vecL1Norm (P.fourierMatrix T *ᵥ g) ≤
      ((Fintype.card S - 1 : ℕ) : ℝ) ^ k * pairDiffPotential g
  | 0, L, P, hreg, g => by
    have h1 : (univ.filter fun T : Finset (Fin L) => #T = 1) =
        univ.map ⟨fun j : Fin L => {j}, singleton_injective⟩ := by
      ext T
      simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk, card_eq_one]
      exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩
    rw [h1, sum_map, pow_zero, one_mul]
    calc ∑ j : Fin L, vecL1Norm (P.fourierMatrix {j} *ᵥ g)
        ≤ ∑ j : Fin L,
            vecL1Norm (P.diffMatrix j *ᵥ
              ((P.drop (j.val + 1) j.isLt P.start).avgWalkMatrix *ᵥ g)) := by
          refine sum_le_sum fun j _ => ?_
          rw [P.fourierMatrix_singleton j P.start, Matrix.mul_assoc, ← mulVec_mulVec,
            ← mulVec_mulVec]
          exact (hreg.take j.val j.isLt.le).vecL1Norm_avgWalkMatrix_mulVec_le _
      _ ≤ pairDiffPotential g - pairDiffPotential (P.avgWalkMatrix *ᵥ g) :=
          hreg.sum_vecL1Norm_diffMatrix_le g
      _ ≤ pairDiffPotential g := by linarith [pairDiffPotential_nonneg (P.avgWalkMatrix *ᵥ g)]
  | k + 1, L, P, hreg, g => by
    rw [sum_card_succ_eq_sum_max]
    calc ∑ j : Fin L, ∑ T' : Finset (Fin j.val) with #T' = k + 1,
          vecL1Norm (P.fourierMatrix (insert j (T'.map (Fin.castLEEmb j.isLt.le))) *ᵥ g)
        = ∑ j : Fin L, ∑ T' : Finset (Fin j.val) with #T' = k + 1,
            vecL1Norm ((P.take j.val j.isLt.le).fourierMatrix T' *ᵥ
              (P.diffMatrix j *ᵥ ((P.drop (j.val + 1) j.isLt P.start).avgWalkMatrix *ᵥ g))) := by
          refine sum_congr rfl fun j _ => sum_congr rfl fun T' _ => ?_
          rw [P.fourierMatrix_insert_max j T' P.start, Matrix.mul_assoc, ← mulVec_mulVec,
            ← mulVec_mulVec]
      _ ≤ ∑ j : Fin L, ((Fintype.card S - 1 : ℕ) : ℝ) ^ k *
            pairDiffPotential
              (P.diffMatrix j *ᵥ ((P.drop (j.val + 1) j.isLt P.start).avgWalkMatrix *ᵥ g)) :=
          sum_le_sum fun j _ =>
            (hreg.take j.val j.isLt.le).sum_vecL1Norm_fourierMatrix_le k _
      _ ≤ ∑ j : Fin L, ((Fintype.card S - 1 : ℕ) : ℝ) ^ k *
            (((Fintype.card S - 1 : ℕ) : ℝ) *
              vecL1Norm
                (P.diffMatrix j *ᵥ ((P.drop (j.val + 1) j.isLt P.start).avgWalkMatrix *ᵥ g))) :=
          sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (pairDiffPotential_le_mul_vecL1Norm _) (by positivity)
      _ = ((Fintype.card S - 1 : ℕ) : ℝ) ^ (k + 1) *
            ∑ j : Fin L,
              vecL1Norm
                (P.diffMatrix j *ᵥ ((P.drop (j.val + 1) j.isLt P.start).avgWalkMatrix *ᵥ g)) := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [pow_succ]
          ring
      _ ≤ ((Fintype.card S - 1 : ℕ) : ℝ) ^ (k + 1) *
            (pairDiffPotential g - pairDiffPotential (P.avgWalkMatrix *ᵥ g)) :=
          mul_le_mul_of_nonneg_left (hreg.sum_vecL1Norm_diffMatrix_le g) (by positivity)
      _ ≤ ((Fintype.card S - 1 : ℕ) : ℝ) ^ (k + 1) * pairDiffPotential g :=
          mul_le_mul_of_nonneg_left
            (by linarith [pairDiffPotential_nonneg (P.avgWalkMatrix *ᵥ g)]) (by positivity)

/-- **Sum over all start states for regular width-`w` ROBPs**: the sum of `L_{1,k}` over all
start states `s : S` is bounded independently of the length `L` by
`(w - 1)^{k - 1} · (w² / 4)`. -/
theorem IsRegular.sum_start_fourierL1_bitVal_le {P : ReadOnceProgram L S Bool}
    (hreg : P.IsRegular) {k : ℕ} (hk : 1 ≤ k) :
    ∑ s : S, fourierL1 k (fun x => bitVal ℝ ((P.withStart s).eval x)) ≤
      ((Fintype.card S - 1 : ℕ) : ℝ) ^ (k - 1) * ((Fintype.card S : ℝ) ^ 2 / 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one]
  have hsum : ∑ s : S, fourierL1 (m + 1) (fun x => bitVal ℝ ((P.withStart s).eval x)) =
      ∑ T : Finset (Fin L) with #T = m + 1,
        vecL1Norm (P.fourierMatrix T *ᵥ fun s => bitVal ℝ (P.accept s)) := by
    simp only [fourierL1]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [vecL1Norm]
    refine sum_congr rfl fun s _ => ?_
    rw [(P.withStart s).fourierCoeff_eval_bitVal T]
    rfl
  rw [hsum]
  exact (hreg.sum_vecL1Norm_fourierMatrix_le m _).trans
    (mul_le_mul_of_nonneg_left (pairDiffPotential_bitVal_le P.accept) (by positivity))

/-- **Length-independent Fourier `L¹` growth bound for regular width-`w` ROBPs (`0/1` reading)**:
for every regular ROBP `P` of width `w = |S|` and arbitrary length `L`, and every level `k ≥ 1`,
`L_{1,k}(bitVal ℝ ∘ P.eval) ≤ (w - 1)^{k - 1} · (w² / 4)`. -/
theorem IsRegular.fourierL1_bitVal_le {P : ReadOnceProgram L S Bool} (hreg : P.IsRegular)
    {k : ℕ} (hk : 1 ≤ k) :
    fourierL1 k (fun x => bitVal ℝ (P.eval x)) ≤
      ((Fintype.card S - 1 : ℕ) : ℝ) ^ (k - 1) * ((Fintype.card S : ℝ) ^ 2 / 4) := by
  have hsingle : fourierL1 k (fun x => bitVal ℝ (P.eval x)) ≤
      ∑ s : S, fourierL1 k (fun x => bitVal ℝ ((P.withStart s).eval x)) :=
    single_le_sum (f := fun s => fourierL1 k (fun x => bitVal ℝ ((P.withStart s).eval x)))
      (fun _ _ => fourierL1_nonneg _ _) (mem_univ P.start)
  exact hsingle.trans (hreg.sum_start_fourierL1_bitVal_le hk)

/-- **Length-independent level-1 Fourier `L¹` bound for regular width-`w` ROBPs**:
`L_{1,1}(bitVal ℝ ∘ P.eval) ≤ w² / 4`. -/
theorem IsRegular.fourierL1_one_bitVal_le {P : ReadOnceProgram L S Bool} (hreg : P.IsRegular) :
    fourierL1 1 (fun x => bitVal ℝ (P.eval x)) ≤ (Fintype.card S : ℝ) ^ 2 / 4 := by
  have h := hreg.fourierL1_bitVal_le le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h
  exact h

/-- **Length-independent Fourier `L¹` growth bound for regular width-`w` ROBPs (`±1` reading)**:
`L_{1,k}(signVal ∘ P.eval) ≤ (w - 1)^{k - 1} · (w² / 2)`. -/
theorem IsRegular.fourierL1_signVal_le {P : ReadOnceProgram L S Bool} (hreg : P.IsRegular)
    {k : ℕ} (hk : 1 ≤ k) :
    fourierL1 k (fun x => signVal (P.eval x)) ≤
      ((Fintype.card S - 1 : ℕ) : ℝ) ^ (k - 1) * ((Fintype.card S : ℝ) ^ 2 / 2) := by
  rw [fourierL1_signVal_eq_two_mul_bitVal (by omega)]
  have h := hreg.fourierL1_bitVal_le hk
  linarith

omit [DecidableEq S] in
/-- **Length-independent Fourier `L¹` growth bound for permutation width-`w` ROBPs** (`0/1`
reading). -/
theorem IsPermutation.fourierL1_bitVal_le {P : ReadOnceProgram L S Bool}
    (hperm : P.IsPermutation) {k : ℕ} (hk : 1 ≤ k) :
    fourierL1 k (fun x => bitVal ℝ (P.eval x)) ≤
      ((Fintype.card S - 1 : ℕ) : ℝ) ^ (k - 1) * ((Fintype.card S : ℝ) ^ 2 / 4) := by
  classical
  exact hperm.isRegular.fourierL1_bitVal_le hk

omit [DecidableEq S] in
/-- **Length-independent Fourier `L¹` growth bound for permutation width-`w` ROBPs** (`±1`
reading). -/
theorem IsPermutation.fourierL1_signVal_le {P : ReadOnceProgram L S Bool}
    (hperm : P.IsPermutation) {k : ℕ} (hk : 1 ≤ k) :
    fourierL1 k (fun x => signVal (P.eval x)) ≤
      ((Fintype.card S - 1 : ℕ) : ℝ) ^ (k - 1) * ((Fintype.card S : ℝ) ^ 2 / 2) := by
  classical
  exact hperm.isRegular.fourierL1_signVal_le hk

end Regular

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- The width-2 permutation ROBP of length `L` computing the parity of all `L` input bits. -/
@[expose] def parityProgram (L : ℕ) : ReadOnceProgram L (Fin 2) Bool where
  start := 0
  step _ s b := if b then s + 1 else s
  accept s := decide (s = 1)

theorem parityProgram_isPermutation (L : ℕ) : (parityProgram L).IsPermutation := by
  intro i b
  cases b
  · exact Function.bijective_id
  · refine ⟨fun u v h => ?_, fun v => ⟨v + 1, ?_⟩⟩
    · dsimp only [parityProgram] at h
      rcases fin_two_cases u with rfl | rfl <;> rcases fin_two_cases v with rfl | rfl <;>
        simp_all
    · dsimp only [parityProgram]
      rcases fin_two_cases v with rfl | rfl <;> decide

theorem parityProgram_isRegular (L : ℕ) : (parityProgram L).IsRegular :=
  (parityProgram_isPermutation L).isRegular

private theorem parityProgram_finalState_eq : ∀ (L : ℕ) (x : Fin L → Bool),
    (parityProgram L).finalState x = if parityOn univ x then 1 else 0
  | 0, x => by
    simp [parityProgram, finalState, Fin.foldl_zero, parityOn]
  | L + 1, x => by
    have hfold : ∀ (m : ℕ) (s : Fin 2) (y : Fin m → Bool),
        Fin.foldl m (fun t i => if y i then t + 1 else t) s =
          s + if parityOn univ y then 1 else 0 := by
      intro m
      induction m with
      | zero =>
        intro s y
        simp [Fin.foldl_zero, parityOn]
      | succ m ih =>
        intro s y
        rw [Fin.foldl_succ, ih]
        have huniv : (univ : Finset (Fin (m + 1))) =
            insert 0 ((univ : Finset (Fin m)).map (Fin.succEmb m)) := by
          ext j
          refine Fin.cases (by simp) (fun i => by simp) j
        have hnot : (0 : Fin (m + 1)) ∉ (univ : Finset (Fin m)).map (Fin.succEmb m) := by
          simp only [mem_map, mem_univ, true_and, not_exists]
          intro i h
          exact Fin.succ_ne_zero i h
        have hpar : parityOn univ y = (y 0 ^^ parityOn univ (Fin.tail y)) := by
          rw [huniv, parityOn_insert hnot]
          congr 1
          simp only [parityOn, filter_map, card_map, Fin.tail]
          rfl
        rw [hpar]
        change (if y 0 = true then s + 1 else s) +
            (if parityOn univ (Fin.tail y) = true then 1 else 0) =
          s + if (y 0 ^^ parityOn univ (Fin.tail y)) = true then 1 else 0
        cases y 0 <;> cases parityOn univ (Fin.tail y) <;>
          rcases fin_two_cases s with rfl | rfl <;> decide
    have h0 := hfold (L + 1) 0 x
    simpa only [finalState, parityProgram, zero_add] using h0

theorem eval_parityProgram (L : ℕ) (x : Fin L → Bool) :
    (parityProgram L).eval x = parityOn univ x := by
  rw [eval, parityProgram_finalState_eq]
  cases parityOn univ x <;> simp [parityProgram]

/-- At top level `L`, the width-2 parity ROBP has `L_{1,L}(signVal ∘ eval) = 1`, and for `L ≥ 1`
it has `L_{1,L}(bitVal ∘ eval) = 1 / 2`. -/
theorem fourierL1_parityProgram_signVal (L : ℕ) :
    fourierL1 L (fun x => signVal ((parityProgram L).eval x)) = 1 := by
  have hfun : (fun x : Fin L → Bool => signVal ((parityProgram L).eval x)) = chi ℝ univ := by
    funext x
    rw [eval_parityProgram, chi_eq_signVal_parityOn]
  rw [hfun, fourierL1_chi, card_univ, Fintype.card_fin, ite_eq_left rfl]

theorem fourierL1_parityProgram_bitVal {L : ℕ} (hL : 1 ≤ L) :
    fourierL1 L (fun x => bitVal ℝ ((parityProgram L).eval x)) = 1 / 2 := by
  have h := fourierL1_signVal_eq_two_mul_bitVal (by omega : 0 < L) (parityProgram L).eval
  rw [fourierL1_parityProgram_signVal L] at h
  linarith

/-- A concrete non-regular width-2 ROBP of length `3` whose level-1 Fourier `L¹` norm is `5 / 8`
(for `0/1` values) and `5 / 4` (for `±1` values), witnessing both non-vacuity and sharpness of the
constant bounds `1` and `2` (ruling out `1 / 2` and `1`). -/
@[expose] def resetOrThreeProgram : ReadOnceProgram 3 (Fin 2) Bool where
  start := 0
  step i s b :=
    if s = 0 then (if b then 1 else 0)
    else (if i = 2 then 1 else 0)
  accept s := decide (s = 1)

theorem resetOrThreeProgram_not_isRegular : ¬ resetOrThreeProgram.IsRegular := by
  intro hreg
  have h0 := hreg 0 0
  have hset : (univ.filter fun p : Fin 2 × Bool => resetOrThreeProgram.step 0 p.1 p.2 = 0) =
      {(0, false), (1, false), (1, true)} := by
    ext ⟨u, b⟩
    rcases fin_two_cases u with rfl | rfl <;> cases b <;>
      simp [resetOrThreeProgram]
  rw [hset] at h0
  have hcard : #({((0 : Fin 2), false), (1, false), (1, true)} : Finset (Fin 2 × Bool)) = 3 := by
    decide
  omega

/-- Exact evaluation of `resetOrThreeProgram`: `L_{1,1}(bitVal ∘ eval) = 5 / 8`. -/
theorem fourierL1_one_resetOrThreeProgram_bitVal :
    fourierL1 1 (fun x => bitVal ℝ (resetOrThreeProgram.eval x)) = 5 / 8 := by
  rw [fourierL1_one]
  have hsum : ∑ i : Fin 3, |fourierCoeff (fun x => bitVal ℝ (resetOrThreeProgram.eval x)) {i}| =
      |fourierCoeff (fun x => bitVal ℝ (resetOrThreeProgram.eval x)) {0}| +
      |fourierCoeff (fun x => bitVal ℝ (resetOrThreeProgram.eval x)) {1}| +
      |fourierCoeff (fun x => bitVal ℝ (resetOrThreeProgram.eval x)) {2}| := by
    rw [Fin.sum_univ_three]
  rw [hsum]
  have hA0 : ∀ g : Fin 2 → ℝ,
      (resetOrThreeProgram.avgMatrix 0 *ᵥ g) 0 = (g 0 + g 1) / 2 ∧
      (resetOrThreeProgram.avgMatrix 0 *ᵥ g) 1 = g 0 := fun g => by
    constructor
    · rw [avgMatrix_mulVec]; simp [resetOrThreeProgram]
    · rw [avgMatrix_mulVec]; simp [resetOrThreeProgram]
  have hD0 : ∀ g : Fin 2 → ℝ,
      (resetOrThreeProgram.diffMatrix 0 *ᵥ g) 0 = (g 0 - g 1) / 2 ∧
      (resetOrThreeProgram.diffMatrix 0 *ᵥ g) 1 = 0 := fun g => by
    constructor
    · rw [diffMatrix_mulVec]; simp [resetOrThreeProgram]
    · rw [diffMatrix_mulVec]; simp [resetOrThreeProgram]
  have hA1 : ∀ g : Fin 2 → ℝ,
      (resetOrThreeProgram.avgMatrix 1 *ᵥ g) 0 = (g 0 + g 1) / 2 ∧
      (resetOrThreeProgram.avgMatrix 1 *ᵥ g) 1 = g 0 := fun g => by
    constructor
    · rw [avgMatrix_mulVec]; simp [resetOrThreeProgram]
    · rw [avgMatrix_mulVec]; simp [resetOrThreeProgram]
  have hD1 : ∀ g : Fin 2 → ℝ,
      (resetOrThreeProgram.diffMatrix 1 *ᵥ g) 0 = (g 0 - g 1) / 2 ∧
      (resetOrThreeProgram.diffMatrix 1 *ᵥ g) 1 = 0 := fun g => by
    constructor
    · rw [diffMatrix_mulVec]; simp [resetOrThreeProgram]
    · rw [diffMatrix_mulVec]; simp [resetOrThreeProgram]
  have hA2 : ∀ g : Fin 2 → ℝ,
      (resetOrThreeProgram.avgMatrix 2 *ᵥ g) 0 = (g 0 + g 1) / 2 ∧
      (resetOrThreeProgram.avgMatrix 2 *ᵥ g) 1 = g 1 := fun g => by
    constructor
    · rw [avgMatrix_mulVec]; simp [resetOrThreeProgram]
    · rw [avgMatrix_mulVec]; simp [resetOrThreeProgram]
  have hD2 : ∀ g : Fin 2 → ℝ,
      (resetOrThreeProgram.diffMatrix 2 *ᵥ g) 0 = (g 0 - g 1) / 2 ∧
      (resetOrThreeProgram.diffMatrix 2 *ᵥ g) 1 = 0 := fun g => by
    constructor
    · rw [diffMatrix_mulVec]; simp [resetOrThreeProgram]
    · rw [diffMatrix_mulVec]; simp [resetOrThreeProgram]
  let a : Fin 2 → ℝ := fun s => bitVal ℝ (resetOrThreeProgram.accept s)
  have ha0 : a 0 = 0 := by simp [a, resetOrThreeProgram, bitVal]
  have ha1 : a 1 = 1 := by simp [a, resetOrThreeProgram, bitVal]
  have hfm : ∀ j : Fin 3,
      fourierCoeff (fun x => bitVal ℝ (resetOrThreeProgram.eval x)) {j} =
        (resetOrThreeProgram.fourierMatrix {j} *ᵥ a) 0 := fun j =>
    resetOrThreeProgram.fourierCoeff_eval_bitVal {j}
  have hc0 : fourierCoeff (fun x => bitVal ℝ (resetOrThreeProgram.eval x)) {0} = 1 / 8 := by
    rw [hfm 0, fourierMatrix]
    have hprod : (List.ofFn fun i : Fin 3 =>
        if i ∈ ({0} : Finset (Fin 3)) then resetOrThreeProgram.diffMatrix i
        else resetOrThreeProgram.avgMatrix i).prod =
        resetOrThreeProgram.diffMatrix 0 * resetOrThreeProgram.avgMatrix 1 *
          resetOrThreeProgram.avgMatrix 2 := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp [Matrix.mul_assoc]
    rw [hprod, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      (hD0 _).1, (hA1 _).1, (hA1 _).2, (hA2 _).1, (hA2 _).2, ha0, ha1]
    norm_num
  have hc1 : fourierCoeff (fun x => bitVal ℝ (resetOrThreeProgram.eval x)) {1} = -1 / 8 := by
    rw [hfm 1, fourierMatrix]
    have hprod : (List.ofFn fun i : Fin 3 =>
        if i ∈ ({1} : Finset (Fin 3)) then resetOrThreeProgram.diffMatrix i
        else resetOrThreeProgram.avgMatrix i).prod =
        resetOrThreeProgram.avgMatrix 0 * resetOrThreeProgram.diffMatrix 1 *
          resetOrThreeProgram.avgMatrix 2 := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp [Matrix.mul_assoc]
    rw [hprod, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      (hA0 _).1, (hD1 _).1, (hD1 _).2, (hA2 _).1, (hA2 _).2, ha0, ha1]
    norm_num
  have hc2 : fourierCoeff (fun x => bitVal ℝ (resetOrThreeProgram.eval x)) {2} = -3 / 8 := by
    rw [hfm 2, fourierMatrix]
    have hprod : (List.ofFn fun i : Fin 3 =>
        if i ∈ ({2} : Finset (Fin 3)) then resetOrThreeProgram.diffMatrix i
        else resetOrThreeProgram.avgMatrix i).prod =
        resetOrThreeProgram.avgMatrix 0 * resetOrThreeProgram.avgMatrix 1 *
          resetOrThreeProgram.diffMatrix 2 := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp [Matrix.mul_assoc]
    rw [hprod, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      (hA0 _).1, (hA1 _).1, (hA1 _).2, (hD2 _).1, (hD2 _).2, ha0, ha1]
    norm_num
  rw [hc0, hc1, hc2]
  norm_num

theorem fourierL1_one_resetOrThreeProgram_signVal :
    fourierL1 1 (fun x => signVal (resetOrThreeProgram.eval x)) = 5 / 4 := by
  rw [fourierL1_signVal_eq_two_mul_bitVal zero_lt_one, fourierL1_one_resetOrThreeProgram_bitVal]
  norm_num

/-- A concrete width-3 permutation ROBP of length `L` counting the Hamming weight modulo `3`. -/
@[expose] def modThreeProgram (L : ℕ) : ReadOnceProgram L (Fin 3) Bool where
  start := 0
  step _ s b := if b then s + 1 else s
  accept s := decide (s = 0)

theorem modThreeProgram_isPermutation (L : ℕ) : (modThreeProgram L).IsPermutation := by
  intro i b
  cases b
  · exact Function.bijective_id
  · refine ⟨fun u v h => ?_, fun v => ⟨v + 2, ?_⟩⟩
    · dsimp only [modThreeProgram] at h
      exact add_right_cancel h
    · dsimp only [modThreeProgram]
      fin_cases v <;> decide

theorem modThreeProgram_isRegular (L : ℕ) : (modThreeProgram L).IsRegular :=
  (modThreeProgram_isPermutation L).isRegular

/-- Width-3 length-independent bound for `modThreeProgram L` at every level `k ≥ 1`:
`L_{1,k}(bitVal ℝ ∘ (modThreeProgram L).eval) ≤ 2^{k - 1} · (9 / 4)`. -/
theorem fourierL1_modThreeProgram_bitVal_le (L : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    fourierL1 k (fun x => bitVal ℝ ((modThreeProgram L).eval x)) ≤
      (2 : ℝ) ^ (k - 1) * (9 / 4) := by
  have h := (modThreeProgram_isPermutation L).fourierL1_bitVal_le hk
  rw [Fintype.card_fin] at h
  norm_num at h
  exact h

/-- Exact level-1 Fourier `L¹` norm of `modThreeProgram 2`: `L_{1,1}(bitVal ∘ eval) = 1 / 2`. -/
theorem fourierL1_one_modThreeProgram_two_bitVal :
    fourierL1 1 (fun x => bitVal ℝ ((modThreeProgram 2).eval x)) = 1 / 2 := by
  rw [fourierL1_one, Fin.sum_univ_two]
  let a : Fin 3 → ℝ := fun s => bitVal ℝ ((modThreeProgram 2).accept s)
  have ha0 : a 0 = 1 := by simp [a, modThreeProgram, bitVal]
  have ha1 : a 1 = 0 := by simp [a, modThreeProgram, bitVal]
  have ha2 : a 2 = 0 := by simp [a, modThreeProgram, bitVal]
  have hA : ∀ (i : Fin 2) (g : Fin 3 → ℝ),
      ((modThreeProgram 2).avgMatrix i *ᵥ g) 0 = (g 0 + g 1) / 2 ∧
      ((modThreeProgram 2).avgMatrix i *ᵥ g) 1 = (g 1 + g 2) / 2 := fun i g => by
    constructor
    · rw [avgMatrix_mulVec]; simp [modThreeProgram]
    · rw [avgMatrix_mulVec]; simp [modThreeProgram]
  have hD : ∀ (i : Fin 2) (g : Fin 3 → ℝ),
      ((modThreeProgram 2).diffMatrix i *ᵥ g) 0 = (g 0 - g 1) / 2 ∧
      ((modThreeProgram 2).diffMatrix i *ᵥ g) 1 = (g 1 - g 2) / 2 := fun i g => by
    constructor
    · rw [diffMatrix_mulVec]; simp [modThreeProgram]
    · rw [diffMatrix_mulVec]; simp [modThreeProgram]
  have hc0 : fourierCoeff (fun x => bitVal ℝ ((modThreeProgram 2).eval x)) {0} = 1 / 4 := by
    rw [(modThreeProgram 2).fourierCoeff_eval_bitVal {0}, fourierMatrix]
    have hprod : (List.ofFn fun i : Fin 2 =>
        if i ∈ ({0} : Finset (Fin 2)) then (modThreeProgram 2).diffMatrix i
        else (modThreeProgram 2).avgMatrix i).prod =
        (modThreeProgram 2).diffMatrix 0 * (modThreeProgram 2).avgMatrix 1 := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp
    rw [hprod, ← mulVec_mulVec]
    change ((modThreeProgram 2).diffMatrix 0 *ᵥ ((modThreeProgram 2).avgMatrix 1 *ᵥ a)) 0 = 1 / 4
    rw [(hD 0 _).1, (hA 1 _).1, (hA 1 _).2, ha0, ha1, ha2]
    norm_num
  have hc1 : fourierCoeff (fun x => bitVal ℝ ((modThreeProgram 2).eval x)) {1} = 1 / 4 := by
    rw [(modThreeProgram 2).fourierCoeff_eval_bitVal {1}, fourierMatrix]
    have hprod : (List.ofFn fun i : Fin 2 =>
        if i ∈ ({1} : Finset (Fin 2)) then (modThreeProgram 2).diffMatrix i
        else (modThreeProgram 2).avgMatrix i).prod =
        (modThreeProgram 2).avgMatrix 0 * (modThreeProgram 2).diffMatrix 1 := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp
    rw [hprod, ← mulVec_mulVec]
    change ((modThreeProgram 2).avgMatrix 0 *ᵥ ((modThreeProgram 2).diffMatrix 1 *ᵥ a)) 0 = 1 / 4
    rw [(hA 0 _).1, (hD 1 _).1, (hD 1 _).2, ha0, ha1, ha2]
    norm_num
  rw [hc0, hc1]
  norm_num

end Witnesses

end Cslib.BranchingPrograms.ReadOnceProgram
