module

public import CslibFrontier.Foundations.BooleanAnalysis.SliceBasis
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slice `L¹` Norm and Threshold Rounding for Real Approximations

This module defines the normalized `L¹` norm and Boolean misclassification rate on constant-weight
slices of `{0, 1}ⁿ`, proves Cauchy–Schwarz `‖f‖₁ ≤ ‖f‖₂` on slices, establishes randomized
threshold rounding over `[-1, 1]` and its discrete `K`-point midpoint corollary, and relates
uniform misclassification error on `{0, 1}ⁿ` to slice and off-slice contributions.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.sliceL1Norm`: normalized `L¹` norm on
  `Slice n r`.
* `CslibFrontier.Foundations.BooleanAnalysis.sliceError`: misclassification probability of a
  Boolean hypothesis on `Slice n r`.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.sliceL1Norm_le_sqrt_sliceNormSq`: Cauchy–
  Schwarz inequality `‖f‖₁ ≤ ‖f‖₂` on `Slice n r`.
* `CslibFrontier.Foundations.BooleanAnalysis.randomized_threshold_rounding_le`: uniform
  random threshold rounding in `[-1, 1]` achieves expected slice error at most
  `‖signVal ∘ f - g‖₁ / 2`.
* `CslibFrontier.Foundations.BooleanAnalysis.grid_threshold_rounding_le`: among `K`
  uniformly spaced midpoints in `[-1, 1]`, at least one achieves slice error at most
  `‖signVal ∘ f - g‖₁ / 2 + 1 / (2K)`.
* `CslibFrontier.Foundations.BooleanAnalysis.uniformError_slice_decompose`,
  `exists_offSlice_const_le_half`: decomposition of uniform error into on-slice and off-slice
  parts, and existence of a constant off-slice predictor with error at most half the off-slice mass.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Cslib Cslib.BitString Cslib.MachineLearning.UniformLearning Finset MeasureTheory Real
open scoped BigOperators

/-! ### Slice `L¹` norm, slice error, and threshold rounding -/

/-- The normalized `L¹` norm `‖f‖₁ = E_{x ∈ Slice n r}[|f x|]` on `Slice n r`. -/
noncomputable def sliceL1Norm {n r : ℕ} (f : Slice n r → ℝ) : ℝ :=
  (∑ x : Slice n r, |f x|) / (n.choose r : ℝ)

/-- Formula characterization of `sliceL1Norm`. -/
theorem sliceL1Norm_eq_sum_div {n r : ℕ} (f : Slice n r → ℝ) :
    sliceL1Norm f = (∑ x : Slice n r, |f x|) / (n.choose r : ℝ) := by rfl

/-- Nonnegativity of `sliceL1Norm`. -/
theorem sliceL1Norm_nonneg {n r : ℕ} (f : Slice n r → ℝ) : 0 ≤ sliceL1Norm f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)

/-- Cauchy–Schwarz on `Slice n r`: `‖f‖₁ ≤ ‖f‖₂ = √(sliceNormSq f)`. -/
theorem sliceL1Norm_le_sqrt_sliceNormSq {n r : ℕ} (hr : r ≤ n) (f : Slice n r → ℝ) :
    sliceL1Norm f ≤ Real.sqrt (sliceNormSq f) := by
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  refine Real.le_sqrt_of_sq_le ?_
  rw [sliceL1Norm_eq_sum_div, sliceNormSq_eq_inner, sliceInner_eq_sum_div, div_pow]
  have hcs : (∑ x : Slice n r, |f x|) ^ 2 ≤
      (n.choose r : ℝ) * ∑ x : Slice n r, f x * f x := by
    have hnonneg : (0 : ℝ) ≤
        ∑ x : Slice n r, ∑ y : Slice n r, (|f x| - |f y|) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ x : Slice n r, ∑ y : Slice n r, (|f x| - |f y|) ^ 2 =
        2 * (n.choose r : ℝ) * (∑ x : Slice n r, f x * f x) -
          2 * (∑ x : Slice n r, |f x|) ^ 2 := by
      have hterm : ∀ x y : Slice n r,
          (|f x| - |f y|) ^ 2 = f x * f x + f y * f y - 2 * |f x| * |f y| := by
        intro x y
        have hx : |f x| ^ 2 = f x * f x := by rw [sq_abs, sq]
        have hy : |f y| ^ 2 = f y * f y := by rw [sq_abs, sq]
        nlinarith
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, card_slice, nsmul_eq_mul]
      have hmul : ∑ x : Slice n r, ∑ y : Slice n r, 2 * |f x| * |f y| =
          2 * (∑ x : Slice n r, |f x|) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hmul, ← Finset.mul_sum]
      ring
    linarith
  rw [div_le_div_iff₀ (pow_pos hch_pos 2) hch_pos]
  nlinarith

/-- Misclassification probability of Boolean hypothesis `h` against `f` on `Slice n r`. -/
noncomputable def sliceError {n r : ℕ} (f h : Slice n r → Bool) : ℝ :=
  ((Finset.univ.filter fun x : Slice n r => h x ≠ f x).card : ℝ) / (n.choose r : ℝ)

/-- Sum representation of `sliceError`. -/
theorem sliceError_eq_sum_div {n r : ℕ} (f h : Slice n r → Bool) :
    sliceError f h =
      (∑ x : Slice n r, if h x ≠ f x then (1 : ℝ) else 0) / (n.choose r : ℝ) := by
  unfold sliceError
  congr 1
  rw [← Finset.sum_boole]

/-- Pointwise Lebesgue integral bound for randomized threshold rounding on `[-1, 1]`. -/
private theorem pointwise_threshold_integral_le (b : Bool) (y : ℝ) :
    ∫ θ in Set.Icc (-1 : ℝ) 1, (if decide (y < θ) ≠ b then (1 : ℝ) else 0) ≤
      |signVal b - y| := by
  cases b with
  | false =>
    have hset : (fun θ : ℝ => if decide (y < θ) ≠ false then (1 : ℝ) else 0) =
        (Set.Ioi y).indicator (1 : ℝ → ℝ) := by
      funext θ
      by_cases h : y < θ
      · simp [Set.indicator, h]
      · simp [Set.indicator, h]
    rw [hset, ← MeasureTheory.integral_indicator measurableSet_Icc,
      Set.indicator_indicator, MeasureTheory.integral_indicator_one
        (measurableSet_Icc.inter measurableSet_Ioi)]
    have hsub : Set.Icc (-1 : ℝ) 1 ∩ Set.Ioi y ⊆ Set.Icc (max (-1 : ℝ) y) 1 := by
      rintro θ ⟨⟨h1, h2⟩, hy⟩
      exact ⟨max_le h1 (le_of_lt hy), h2⟩
    have hvol : volume.real (Set.Icc (-1 : ℝ) 1 ∩ Set.Ioi y) ≤
        volume.real (Set.Icc (max (-1 : ℝ) y) 1) := by
      unfold Measure.real
      exact ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono hsub)
    refine hvol.trans ?_
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal']
    simp only [signVal_false]
    have h1 : 1 - max (-1 : ℝ) y ≤ |1 - y| := by
      have : y ≤ max (-1 : ℝ) y := le_max_right _ _
      have : 1 - y ≤ |1 - y| := le_abs_self _
      linarith
    exact max_le h1 (abs_nonneg _)
  | true =>
    have hset : (fun θ : ℝ => if decide (y < θ) ≠ true then (1 : ℝ) else 0) =
        (Set.Iic y).indicator (1 : ℝ → ℝ) := by
      funext θ
      by_cases h : y < θ
      · simp [Set.indicator, h, not_le.mpr h]
      · simp [Set.indicator, h, le_of_not_gt h]
    rw [hset, ← MeasureTheory.integral_indicator measurableSet_Icc,
      Set.indicator_indicator, MeasureTheory.integral_indicator_one
        (measurableSet_Icc.inter measurableSet_Iic)]
    have hinter : Set.Icc (-1 : ℝ) 1 ∩ Set.Iic y = Set.Icc (-1 : ℝ) (min 1 y) := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, le_min_iff]
      tauto
    rw [hinter, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal']
    simp only [signVal_true]
    have h1 : min 1 y - (-1 : ℝ) ≤ |-1 - y| := by
      have : min 1 y ≤ y := min_le_right _ _
      have : y + 1 ≤ |-1 - y| := by
        have := neg_le_abs (-1 - y)
        linarith
      linarith
    exact max_le h1 (abs_nonneg _)

/-- **Randomized threshold rounding on a slice**: for `f : Slice n r → Bool` (viewed in `{±1}`
via `signVal`) and any real function `g : Slice n r → ℝ`, picking `θ ∈ [-1, 1]` uniformly at random
and rounding to `x ↦ decide (g x < θ)` (which corresponds to `sgn(g(x) - θ)` in `{±1}`) achieves
expected slice error at most `‖signVal ∘ f - g‖₁ / 2`. -/
theorem randomized_threshold_rounding_le {n r : ℕ} (hr : r ≤ n)
    (f : Slice n r → Bool) (g : Slice n r → ℝ) :
    (1 / 2 : ℝ) * ∫ θ in Set.Icc (-1 : ℝ) 1, sliceError f (fun x => decide (g x < θ)) ≤
      sliceL1Norm (fun x => signVal (f x) - g x) / 2 := by
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  simp_rw [sliceError_eq_sum_div]
  rw [MeasureTheory.integral_div]
  have hint : ∀ x ∈ (Finset.univ : Finset (Slice n r)),
      IntegrableOn (fun θ : ℝ => if decide (g x < θ) ≠ f x then (1 : ℝ) else 0)
        (Set.Icc (-1 : ℝ) 1) volume := by
    intro x _
    cases hf : f x with
    | false =>
      have hset : (fun θ : ℝ => if decide (g x < θ) ≠ false then (1 : ℝ) else 0) =
          (Set.Ioi (g x)).indicator (1 : ℝ → ℝ) := by
        funext θ; by_cases h : g x < θ <;> simp [Set.indicator, h]
      rw [hset]
      exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioi
    | true =>
      have hset : (fun θ : ℝ => if decide (g x < θ) ≠ true then (1 : ℝ) else 0) =
          (Set.Iic (g x)).indicator (1 : ℝ → ℝ) := by
        funext θ; by_cases h : g x < θ <;> simp [Set.indicator, h, le_of_not_gt, not_le.mpr]
      rw [hset]
      exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Iic
  rw [MeasureTheory.integral_finsetSum Finset.univ hint, sliceL1Norm_eq_sum_div]
  have hsum : ∑ x : Slice n r,
        ∫ θ in Set.Icc (-1 : ℝ) 1, (if decide (g x < θ) ≠ f x then (1 : ℝ) else 0) ≤
      ∑ x : Slice n r, |signVal (f x) - g x| :=
    Finset.sum_le_sum fun x _ => pointwise_threshold_integral_le (f x) (g x)
  have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hch_pos)
  linarith

/-- Discrete `K`-point grid threshold rounding: among the `K` midpoints
`θ_j = -1 + (2j + 1) / K` (`j : Fin K`), at least one achieves slice error at most
`‖signVal ∘ f - g‖₁ / 2 + 1 / (2K)`. -/
theorem grid_threshold_rounding_le {n r K : ℕ} (hr : r ≤ n) (hK : 0 < K)
    (f : Slice n r → Bool) (g : Slice n r → ℝ) :
    ∃ j : Fin K,
      sliceError f (fun x => decide (g x < -1 + (2 * (j.1 : ℝ) + 1) / (K : ℝ))) ≤
        sliceL1Norm (fun x => signVal (f x) - g x) / 2 + 1 / (2 * (K : ℝ)) := by
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hpt : ∀ x : Slice n r,
      (∑ j : Fin K,
        if decide (g x < -1 + (2 * (j.1 : ℝ) + 1) / (K : ℝ)) ≠ f x then (1 : ℝ) else 0) ≤
        (K : ℝ) * |signVal (f x) - g x| / 2 + 1 / 2 := by
    intro x
    let S : Finset (Fin K) := Finset.univ.filter fun j : Fin K =>
      decide (g x < -1 + (2 * (j.1 : ℝ) + 1) / (K : ℝ)) ≠ f x
    have hcard_eq : (∑ j : Fin K,
        if decide (g x < -1 + (2 * (j.1 : ℝ) + 1) / (K : ℝ)) ≠ f x then (1 : ℝ) else 0) =
        (S.card : ℝ) := by
      dsimp only [S]
      rw [Finset.sum_boole]
    rw [hcard_eq]
    by_cases hne : S.Nonempty
    · cases hf : f x with
      | false =>
        let j₀ : Fin K := S.min' hne
        have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hne
        have hj₀_lt : g x < -1 + (2 * (j₀.1 : ℝ) + 1) / (K : ℝ) := by
          have := (Finset.mem_filter.mp hj₀_mem).2
          simpa [hf] using this
        have hS_sub : S ⊆ Finset.univ.filter fun j : Fin K => j₀.1 ≤ j.1 := by
          intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le S j hj⟩
        have hcard_le : S.card ≤ K - j₀.1 := by
          have h1 := Finset.card_le_card hS_sub
          have h2 : (Finset.univ.filter fun j : Fin K => j₀.1 ≤ j.1).card = K - j₀.1 := by
            have hbij : (Finset.univ.filter fun j : Fin K => j₀.1 ≤ j.1).card =
                (Finset.range (K - j₀.1)).card := by
              refine Finset.card_bij (fun j _ => j.1 - j₀.1)
                (fun j hj => Finset.mem_range.mpr (by
                  have := (Finset.mem_filter.mp hj).2; omega))
                (fun j₁ hj₁ j₂ hj₂ hEq => by
                  have h1' := (Finset.mem_filter.mp hj₁).2
                  have h2' := (Finset.mem_filter.mp hj₂).2
                  exact Fin.ext (by omega))
                (fun t ht => ⟨⟨j₀.1 + t, by have := Finset.mem_range.mp ht; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩)
            simpa using hbij
          omega
        have hcast : (S.card : ℝ) ≤ (K : ℝ) - (j₀.1 : ℝ) := by
          have hle_r : (S.card : ℝ) ≤ ((K - j₀.1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
          rwa [Nat.cast_sub (le_of_lt j₀.2)] at hle_r
        have hmul : (K : ℝ) * g x < -(K : ℝ) + (2 * (j₀.1 : ℝ) + 1) := by
          have h1 := mul_lt_mul_of_pos_left hj₀_lt hK_pos
          have hrew : (K : ℝ) * (-1 + (2 * (j₀.1 : ℝ) + 1) / (K : ℝ)) =
              -(K : ℝ) + (2 * (j₀.1 : ℝ) + 1) := by field_simp [ne_of_gt hK_pos]
          linarith
        have habs : 1 - g x ≤ |signVal false - g x| := by
          simpa [signVal_false] using le_abs_self (1 - g x)
        have hKabs : (K : ℝ) * (1 - g x) ≤ (K : ℝ) * |signVal false - g x| :=
          mul_le_mul_of_nonneg_left habs (le_of_lt hK_pos)
        linarith
      | true =>
        let j₁ : Fin K := S.max' hne
        have hj₁_mem : j₁ ∈ S := Finset.max'_mem S hne
        have hj₁_le : -1 + (2 * (j₁.1 : ℝ) + 1) / (K : ℝ) ≤ g x := by
          have := (Finset.mem_filter.mp hj₁_mem).2
          simpa [hf, not_lt] using this
        have hS_sub : S ⊆ Finset.univ.filter fun j : Fin K => j.1 ≤ j₁.1 := by
          intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_max' S j hj⟩
        have hcard_le : S.card ≤ j₁.1 + 1 := by
          have h1 := Finset.card_le_card hS_sub
          have h2 : (Finset.univ.filter fun j : Fin K => j.1 ≤ j₁.1).card = j₁.1 + 1 := by
            have hbij : (Finset.univ.filter fun j : Fin K => j.1 ≤ j₁.1).card =
                (Finset.range (j₁.1 + 1)).card := by
              refine Finset.card_bij (fun j _ => j.1)
                (fun j hj => Finset.mem_range.mpr (by
                  have := (Finset.mem_filter.mp hj).2; omega))
                (fun _ _ _ _ hEq => Fin.ext hEq)
                (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have := Finset.mem_range.mp ht; simp; omega⟩, rfl⟩)
            simpa using hbij
          omega
        have hcast : (S.card : ℝ) ≤ (j₁.1 : ℝ) + 1 := by exact_mod_cast hcard_le
        have hmul : -(K : ℝ) + (2 * (j₁.1 : ℝ) + 1) ≤ (K : ℝ) * g x := by
          have h1 := mul_le_mul_of_nonneg_left hj₁_le (le_of_lt hK_pos)
          have hrew : (K : ℝ) * (-1 + (2 * (j₁.1 : ℝ) + 1) / (K : ℝ)) =
              -(K : ℝ) + (2 * (j₁.1 : ℝ) + 1) := by field_simp [ne_of_gt hK_pos]
          linarith
        have habs : 1 + g x ≤ |signVal true - g x| := by
          simp only [signVal_true]
          have := neg_le_abs (-1 - g x)
          linarith
        have hKabs : (K : ℝ) * (1 + g x) ≤ (K : ℝ) * |signVal true - g x| :=
          mul_le_mul_of_nonneg_left habs (le_of_lt hK_pos)
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum_avg : ∑ j : Fin K,
        sliceError f (fun x => decide (g x < -1 + (2 * (j.1 : ℝ) + 1) / (K : ℝ))) ≤
      (K : ℝ) * (sliceL1Norm (fun x => signVal (f x) - g x) / 2 + 1 / (2 * (K : ℝ))) := by
    simp_rw [sliceError_eq_sum_div]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hsum_le : ∑ x : Slice n r, ∑ j : Fin K,
          (if decide (g x < -1 + (2 * (j.1 : ℝ) + 1) / (K : ℝ)) ≠ f x then (1 : ℝ) else 0) ≤
        ∑ x : Slice n r, ((K : ℝ) * |signVal (f x) - g x| / 2 + 1 / 2) :=
      Finset.sum_le_sum fun x _ => hpt x
    refine (div_le_div_of_nonneg_right hsum_le (le_of_lt hch_pos)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_slice, nsmul_eq_mul,
      sliceL1Norm_eq_sum_div]
    have hmul_sum : ∑ x : Slice n r, (K : ℝ) * |signVal (f x) - g x| / 2 =
        ((K : ℝ) / 2) * ∑ x : Slice n r, |signVal (f x) - g x| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hmul_sum]
    field_simp [ne_of_gt hch_pos, ne_of_gt hK_pos]
  by_contra hall
  push Not at hall
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne fun j _ => hall j
  have hconst : ∑ _j : Fin K,
      (sliceL1Norm (fun x => signVal (f x) - g x) / 2 + 1 / (2 * (K : ℝ))) =
      (K : ℝ) * (sliceL1Norm (fun x => signVal (f x) - g x) / 2 + 1 / (2 * (K : ℝ))) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Decomposing `uniformError f h` into the contribution of `Slice n r` and the off-slice
complement `{x | weight x ≠ r}`. -/
theorem uniformError_slice_decompose {n r : ℕ} (hr : r ≤ n) (f h : BooleanFunction n) :
    uniformError f h =
      ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
        sliceError (fun x : Slice n r => f x.1) (fun x : Slice n r => h x.1) +
      ((Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ h x ≠ f x).card : ℝ) /
        (2 : ℝ) ^ n := by
  have hch_ne : (n.choose r : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hr))
  unfold uniformError sliceError
  rw [show Fintype.card (Fin n) = n from Fintype.card_fin n]
  have hham : hammingDist h f =
      (Finset.univ.filter fun x : Slice n r => h x.1 ≠ f x.1).card +
      (Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ h x ≠ f x).card := by
    have hsplit : (Finset.univ.filter fun x : BitString n => h x ≠ f x).card =
        (Finset.univ.filter fun x : BitString n => weight x = r ∧ h x ≠ f x).card +
        (Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ h x ≠ f x).card := by
      have hdisj : Disjoint
          (Finset.univ.filter fun x : BitString n => weight x = r ∧ h x ≠ f x)
          (Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ h x ≠ f x) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2.1 (Finset.mem_filter.mp hx1).2.1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      tauto
    have hbij : (Finset.univ.filter fun x : BitString n => weight x = r ∧ h x ≠ f x).card =
        (Finset.univ.filter fun x : Slice n r => h x.1 ≠ f x.1).card := by
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.1⟩)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩)
        (fun _ _ _ _ hEq => congrArg Subtype.val hEq)
        (fun y hy => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2,
          (Finset.mem_filter.mp hy).2⟩, rfl⟩)
    simpa [hammingDist, hbij] using hsplit
  rw [hham]
  push_cast
  field_simp [hch_ne]

/-- One of the two constant off-slice predictions `false` or `true` errs on at most half of
the off-slice points `{x | weight x ≠ r}`. -/
theorem exists_offSlice_const_le_half {n r : ℕ} (f : BooleanFunction n) :
    ∃ b : Bool,
      ((Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ b ≠ f x).card : ℝ) /
        (2 : ℝ) ^ n ≤
      (1 - (n.choose r : ℝ) / (2 : ℝ) ^ n) / 2 := by
  let S0 := Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ false ≠ f x
  let S1 := Finset.univ.filter fun x : BitString n => weight x ≠ r ∧ true ≠ f x
  have hsum : S0.card + S1.card = 2 ^ n - n.choose r := by
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp hx0).2.2
      have h1 := (Finset.mem_filter.mp hx1).2.2
      cases hfx : f x <;> simp_all
    have hunion : S0 ∪ S1 = Finset.univ.filter fun x : BitString n => weight x ≠ r := by
      ext x
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases f x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have htot : (Finset.univ.filter fun x : BitString n => weight x = r).card +
        (Finset.univ.filter fun x : BitString n => weight x ≠ r).card = 2 ^ n := by
      have hdisj : Disjoint
          (Finset.univ.filter fun x : BitString n => weight x = r)
          (Finset.univ.filter fun x : BitString n => weight x ≠ r) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hun : (Finset.univ.filter fun x : BitString n => weight x = r) ∪
          (Finset.univ.filter fun x : BitString n => weight x ≠ r) = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em (weight x = r))
      rw [hun, Finset.card_univ, Fintype.card_pi]
      simp
    have heq : (Finset.univ.filter fun x : BitString n => weight x = r).card = n.choose r := by
      have hbij : (Finset.univ.filter fun x : BitString n => weight x = r).card =
          Fintype.card (Slice n r) := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ hEq => congrArg Subtype.val hEq)
          (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
      rw [hbij, card_slice]
    omega
  have hch_le : n.choose r ≤ 2 ^ n := by
    have h := Nat.sum_range_choose n
    by_cases hr : r ≤ n
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).trans_eq h
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hr)]
      exact Nat.zero_le _
  have hsum_r : (S0.card : ℝ) + (S1.card : ℝ) = (2 : ℝ) ^ n - (n.choose r : ℝ) := by
    have hcast : ((S0.card + S1.card : ℕ) : ℝ) = ((2 ^ n - n.choose r : ℕ) : ℝ) := by
      exact_mod_cast hsum
    rw [Nat.cast_add, Nat.cast_sub hch_le] at hcast
    simpa using hcast
  by_cases hle : S0.card ≤ S1.card
  · refine ⟨false, ?_⟩
    have hle_r : (S0.card : ℝ) ≤ (S1.card : ℝ) := Nat.cast_le.mpr hle
    have h2 : 2 * (S0.card : ℝ) ≤ (2 : ℝ) ^ n - (n.choose r : ℝ) := by linarith
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ h2n_pos]
    have hrew : (1 - (n.choose r : ℝ) / (2 : ℝ) ^ n) / 2 * (2 : ℝ) ^ n =
        ((2 : ℝ) ^ n - (n.choose r : ℝ)) / 2 := by field_simp [ne_of_gt h2n_pos]
    linarith
  · refine ⟨true, ?_⟩
    have hle_r : (S1.card : ℝ) ≤ (S0.card : ℝ) := Nat.cast_le.mpr (le_of_not_ge hle)
    have h2 : 2 * (S1.card : ℝ) ≤ (2 : ℝ) ^ n - (n.choose r : ℝ) := by linarith
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ h2n_pos]
    have hrew : (1 - (n.choose r : ℝ) / (2 : ℝ) ^ n) / 2 * (2 : ℝ) ^ n =
        ((2 : ℝ) ^ n - (n.choose r : ℝ)) / 2 := by field_simp [ne_of_gt h2n_pos]
    linarith

end CslibFrontier.Foundations.BooleanAnalysis
