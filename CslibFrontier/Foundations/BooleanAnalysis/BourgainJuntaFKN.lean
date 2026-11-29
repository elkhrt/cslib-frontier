/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.FriedgutJunta
public import CslibFrontier.Foundations.BooleanAnalysis.FriedgutKalaiNaor
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegreePart
import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import CslibFrontier.Foundations.BooleanAnalysis.Concentration
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.HammingFourier
import CslibFrontier.Foundations.BooleanAnalysis.LevelK
import CslibFrontier.Foundations.BooleanAnalysis.SpectralConcentration
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field

/-!
# Fourier tail weight, FKN degree-one stability, Friedgut junta, and Bourgain tail bounds

This module develops a unified Fourier-analytic interface for degree tails, degree-one stability,
junta approximation, and sharp hypercontractive Fourier tail lower bounds for Boolean functions
`f : (ι → Bool) → Bool` (in particular on `Fin n → Bool`), read in sign form `F x = signVal (f x)`.

## Overview

* **Fourier tail weight and total influence**: the degree-`k` Fourier tail weight
  `W_{>k}[f] = ∑_{|S| > k} f̂(S) ^ 2` (`Cslib.BitString.fourierTailWeight`) equals the sum of
  level weights above `k`, coincides with the variance at `k = 0`, satisfies the tail-sum identity
  `∑_{k < n} W_{>k}[f] = I[f]` (`Cslib.BitString.sum_fourierTailWeight_eq_totalInfluence`), and is
  controlled above by `I[f] / (k + 1)` and by noise sensitivity.
* **Friedgut–Kalai–Naor degree-`≤ 1` stability**: extending the homogeneous degree-one theorem via
  an odd symmetrization on `Option ι`, a Boolean function with `W_{>1}[F] ≤ δ` has either
  `|F̂(∅)| ≥ 1 - 3202 δ` or `|F̂({i})| ≥ 1 - 3202 δ` for some `i` (when `δ ≤ 1 / 1600`), and in
  general is `1601 δ`-close in relative Hamming distance to a constant or a signed dictator
  (`Cslib.BitString.exists_const_or_xor_hammingDist_div_le_of_fourierTailWeight_one_le`). At
  `δ = 0` this characterizes exact degree-`≤ 1` Boolean functions as constants and signed dictators.
* **Friedgut's junta theorem in Fourier-tail form**: functions with bounded total influence and
  bounded Fourier tail weight `W_{>k}[F]` are approximated by juntas on the coordinates of large
  influence (`Cslib.BitString.exists_dependsOn_hammingDist_div_le_of_fourierTailWeight_le`).
* **Discrete cube `L¹`-gradient isoperimetry**: by one-coordinate induction with Euclidean
  Minkowski convexity, every `[0, 1]`-valued function `h` on the cube satisfies
  `(𝔼 h)(1 - 𝔼 h) ≤ 𝔼 √((h (1 - h)) ^ 2 + (1 / 2) ∑ᵢ (Dᵢ h) ^ 2)`
  (`Cslib.BitString.expect_mul_one_sub_le_expect_sqrt_gradient_sq`), yielding Talagrand's
  `√`-sensitivity boundary inequality `Var[F] ≤ √2 𝔼 √(s_f(x))` for Boolean functions as an
  immediate corollary.
* **Bourgain's sharp Fourier tail and junta bounds**: combining random coordinate restrictions,
  the sharp level-one inequality, degree-`≤ 1` FKN stability, the Bonami fourth-moment bound, and
  the `L¹`-gradient isoperimetric inequality yields an explicit coordinate set `J` of size at most
  `2 ^ 57 * k ^ 2 * 9 ^ k` outside whose subsets the Fourier weight is at most
  `2 ^ 27 * √k * W_{>k}[F]` (`Cslib.BitString.bourgain_fourierTail_junta`), giving both a
  `J`-junta approximation and the sharp `Ω(Var[F] / √k)` Fourier tail lower bound for Boolean
  functions with small degree-`≤ k` influences (`Cslib.BitString.bourgain_tail_lower_bound`).

## Main definitions

* `Cslib.BitString.fourierTailWeight`: the Fourier tail weight `W_{>k}[f] = ∑_{|S| > k} f̂(S) ^ 2`.

## Main results

* `Cslib.BitString.sum_fourierTailWeight_eq_totalInfluence`: `∑_{k < |ι|} W_{>k}[f] = I[f]`.
* `Cslib.BitString.fourierTailWeight_le_totalInfluence_div`: `W_{>k}[f] ≤ I[f] / (k + 1)`.
* `Cslib.BitString.exists_abs_fourierCoeff_le_one_of_fourierTailWeight_one_le`: coefficient form
  of degree-`≤ 1` FKN stability.
* `Cslib.BitString.exists_const_or_xor_hammingDist_div_le_of_fourierTailWeight_one_le`: Hamming
  distance form of degree-`≤ 1` FKN stability (close to a constant or signed dictator).
* `Cslib.BitString.fourierTailWeight_one_signVal_eq_zero_iff`: Boolean functions with `W_{>1} = 0`
  are precisely constants and signed dictators.
* `Cslib.BitString.exists_dependsOn_hammingDist_div_le_of_fourierTailWeight_le`: Friedgut junta
  approximation from total influence and Fourier tail weight.
* `Cslib.BitString.expect_mul_one_sub_le_expect_sqrt_gradient_sq`: discrete cube `L¹`-gradient
  isoperimetric inequality for `[0, 1]`-valued functions.
* `Cslib.BitString.expect_sub_expect_sq_signVal_le_sqrt_two_mul_expect_sqrt_sensitivity`:
  Talagrand's `√`-sensitivity boundary inequality for Boolean functions.
* `Cslib.BitString.bourgain_fourierTail_junta`: Bourgain's sharp Fourier tail junta theorem with
  exact `√k` scaling.
* `Cslib.BitString.bourgain_tail_lower_bound`: Bourgain's sharp `Ω(Var[F] / √k)` Fourier tail
  lower bound for Boolean functions with small low-degree influences.
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Fourier tail weight and total influence -/

/-- The Fourier tail weight above degree `k`: `W_{>k}[f] = ∑_{|S| > k} f̂(S) ^ 2`. -/
@[expose] noncomputable def fourierTailWeight (k : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S with k < #S, fourierCoeff f S ^ 2

/-- The Fourier tail weight is nonnegative. -/
theorem fourierTailWeight_nonneg (k : ℕ) (f : (ι → Bool) → ℝ) :
    0 ≤ fourierTailWeight k f :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- The Fourier tail weight above degree `k` equals the sum of level weights above `k`. -/
theorem fourierTailWeight_eq_sum_levelWeight_Ioc (k : ℕ) (f : (ι → Bool) → ℝ) :
    fourierTailWeight k f = ∑ j ∈ Ioc k (Fintype.card ι), levelWeight j f :=
  (sum_levelWeight_Ioc f k).symm

/-- The Fourier tail weight is antitone in the degree cutoff `k`. -/
theorem fourierTailWeight_antitone (f : (ι → Bool) → ℝ) :
    Antitone (fun k => fourierTailWeight k f) := by
  intro k₁ k₂ hle
  exact sum_le_sum_of_subset_of_nonneg
    (monotone_filter_right _ fun _ _ h => lt_of_le_of_lt hle h)
    fun _ _ _ => sq_nonneg _

/-- The Fourier tail weight above degree zero is the variance. -/
theorem fourierTailWeight_zero (f : (ι → Bool) → ℝ) :
    fourierTailWeight 0 f = 𝔼 x, (f x - 𝔼 y, f y) ^ 2 := by
  rw [fourierTailWeight, expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
  refine sum_congr (filter_congr fun S _ => ?_) fun _ _ => rfl
  simp [Finset.card_pos, Finset.nonempty_iff_ne_empty]

/-- Parseval's identity split at degree `k`: low-degree weight plus tail weight equals `𝔼 f ^ 2`. -/
theorem sum_filter_card_le_add_fourierTailWeight (k : ℕ) (f : (ι → Bool) → ℝ) :
    (∑ S with #S ≤ k, fourierCoeff f S ^ 2) + fourierTailWeight k f = 𝔼 x, f x ^ 2 := by
  rw [fourierTailWeight, expect_sq_eq_sum_fourierCoeff_sq,
    ← sum_filter_add_sum_filter_not univ (fun S : Finset ι => #S ≤ k)]
  congr 1
  exact sum_congr (filter_congr fun _ _ => not_le.symm) fun _ _ => rfl

/-- For a Boolean function read as signs, the Fourier tail weight above degree `k` is one minus
its Fourier weight up to degree `k`. -/
theorem fourierTailWeight_signVal_eq_one_sub (k : ℕ) (f : (ι → Bool) → Bool) :
    fourierTailWeight k (fun x => signVal (f x)) =
      1 - ∑ S with #S ≤ k, fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
  have h := sum_filter_card_le_add_fourierTailWeight k (fun x => signVal (f x))
  rw [expect_sq_eq_sum_fourierCoeff_sq, sum_fourierCoeff_sq_signVal] at h
  linarith

/-- For a Boolean function read as signs, the degree-one tail weight `W_{>1}[F]` is
`1 - W⁰[F] - W¹[F]`. -/
theorem fourierTailWeight_one_signVal (f : (ι → Bool) → Bool) :
    fourierTailWeight 1 (fun x => signVal (f x)) =
      1 - levelWeight 0 (fun x => signVal (f x)) - levelWeight 1 (fun x => signVal (f x)) := by
  rw [fourierTailWeight_signVal_eq_one_sub]
  have hsplit : (∑ S with #S ≤ 1, fourierCoeff (fun x => signVal (f x)) S ^ 2) =
      levelWeight 0 (fun x => signVal (f x)) + levelWeight 1 (fun x => signVal (f x)) := by
    rw [levelWeight, levelWeight, ← sum_union]
    · refine sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_union]
      omega
    · rw [disjoint_filter]
      intro S _ h0 h1
      omega
  linarith

/-- For a Boolean function read as signs, the variance decomposes as `W¹[F] + W_{>1}[F]`. -/
theorem variance_signVal_eq_levelWeight_one_add_tail (f : (ι → Bool) → Bool) :
    𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 =
      levelWeight 1 (fun x => signVal (f x)) + fourierTailWeight 1 (fun x => signVal (f x)) := by
  rw [expect_sub_expect_sq_signVal, fourierTailWeight_one_signVal, levelWeight_zero]
  ring

/-- The Fourier tail weight vanishes at or above the number of coordinates. -/
theorem fourierTailWeight_eq_zero_of_card_le {k : ℕ} (hk : Fintype.card ι ≤ k)
    (f : (ι → Bool) → ℝ) : fourierTailWeight k f = 0 := by
  refine sum_eq_zero fun S hS => ?_
  have h1 := card_le_univ S
  have h2 := (mem_filter.1 hS).2
  omega

/-- The Fourier tail weight of a real function is at most `𝔼 f ^ 2`. -/
theorem fourierTailWeight_le_expect_sq (k : ℕ) (f : (ι → Bool) → ℝ) :
    fourierTailWeight k f ≤ 𝔼 x, f x ^ 2 :=
  sum_fourierCoeff_sq_le_expect_sq _ f

/-- The Fourier tail weight of a Boolean function read as signs is at most one. -/
theorem fourierTailWeight_signVal_le_one (k : ℕ) (f : (ι → Bool) → Bool) :
    fourierTailWeight k (fun x => signVal (f x)) ≤ 1 :=
  sum_fourierCoeff_sq_signVal_le_one f _

/-- **Tail-sum identity for total influence**: the sum of the Fourier tail weights `W_{>k}[f]`
for `0 ≤ k < |ι|` equals the total influence `I[f]`. -/
theorem sum_fourierTailWeight_eq_totalInfluence (f : (ι → Bool) → ℝ) :
    ∑ k ∈ range (Fintype.card ι), fourierTailWeight k f = totalInfluence f := by
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
  simp only [fourierTailWeight, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : (range (Fintype.card ι)).filter (fun k => k < #S) = range #S := by
    ext k
    simp only [mem_filter, mem_range]
    have hcard : #S ≤ Fintype.card ι := card_le_univ S
    omega
  rw [hfilt, card_range]

/-- **Markov tail bound from total influence**: `W_{>k}[f] ≤ I[f] / (k + 1)`. -/
theorem fourierTailWeight_le_totalInfluence_div (k : ℕ) (f : (ι → Bool) → ℝ) :
    fourierTailWeight k f ≤ totalInfluence f / (k + 1) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < k + 1), mul_comm]
  exact add_one_mul_sum_fourierCoeff_sq_le_totalInfluence f k

/-- **Tail bound from noise sensitivity**: for `δ ≤ 1 / 2` with `1 ≤ δ * (k + 1)`,
`W_{>k}[F] ≤ 3 NS_δ[f]`. -/
theorem fourierTailWeight_signVal_le_three_mul_noiseSensitivity {δ : ℝ} (hδ : δ ≤ 1 / 2) {k : ℕ}
    (hk : 1 ≤ δ * (k + 1)) (f : (ι → Bool) → Bool) :
    fourierTailWeight k (fun x => signVal (f x)) ≤ 3 * noiseSensitivity δ f :=
  sum_fourierCoeff_sq_le_three_mul_noiseSensitivity hδ hk f

/-- **Tail bound from low-degree approximation**: if a Boolean function `f` is close to a Boolean
function `g` of degree at most `k`, then `W_{>k}[F] ≤ 4 dist(f, g)`. -/
theorem fourierTailWeight_signVal_le_four_mul_hammingDist_of_lowDegree {k : ℕ}
    {f g : (ι → Bool) → Bool} (hg : (fun x => signVal (g x)) ∈ lowDegree ℝ ι k) :
    fourierTailWeight k (fun x => signVal (f x)) ≤
      4 * ((hammingDist f g : ℝ) / 2 ^ Fintype.card ι) := by
  have h := sum_fourierCoeff_sq_le_expect_sub_sq
    (T := ({S : Finset ι | k < #S} : Finset (Finset ι)))
    (f := fun x => signVal (f x)) (g := fun x => signVal (g x))
    (fun S hS => mem_lowDegree_iff_fourierCoeff_eq_zero.1 hg S (mem_filter.1 hS).2)
  rw [expect_sq_signVal_sub_signVal] at h
  simpa [fourierTailWeight, mul_div_assoc] using h

/-! ### Friedgut–Kalai–Naor degree-`≤ 1` stability -/

/-- The odd symmetrization of `f : (ι → Bool) → Bool` on `Option ι`, sending
`y ↦ y none ⊕ f (i ↦ y none ⊕ y (some i))`. It moves the degree-`0` Fourier coefficient of `f`
to `{none}` and preserves each degree-`1` coefficient `{i}` at `{some i}`. -/
private def oddLift (f : (ι → Bool) → Bool) (y : Option ι → Bool) : Bool :=
  y none ^^ f (fun i => y none ^^ y (some i))

/-- Splitting a uniform expectation over `Option ι → Bool` into the `none` bit and the `ι` bits. -/
private theorem expect_option_fun {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (φ : (Option ι → Bool) → M) :
    𝔼 y : Option ι → Bool, φ y =
      𝔼 b : Bool, 𝔼 z : ι → Bool, φ (Option.elim' b z) := by
  let e : (Option ι → Bool) ≃ Bool × (ι → Bool) :=
    { toFun := fun y => (y none, fun i => y (some i))
      invFun := fun p => Option.elim' p.1 p.2
      left_inv := fun y => funext fun o => by cases o <;> rfl
      right_inv := fun ⟨b, z⟩ => rfl }
  rw [← Fintype.expect_prod_type (fun p : Bool × (ι → Bool) => φ (Option.elim' p.1 p.2))]
  exact Fintype.expect_equiv e _ _ fun y => congrArg φ (e.left_inv y).symm

/-- XORing every coordinate with a fixed bit `b` preserves the uniform expectation on `ι → Bool`. -/
private theorem expect_xor_const {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (b : Bool) (φ : (ι → Bool) → M) :
    𝔼 z : ι → Bool, φ (fun i => b ^^ z i) = 𝔼 x : ι → Bool, φ x :=
  Fintype.expect_equiv
    (Function.Involutive.toPerm (fun (z : ι → Bool) i => b ^^ z i)
      fun z => funext fun i => by dsimp only; cases b <;> cases z i <;> rfl)
    _ _ fun _ => rfl

/-- The `{none}` Fourier coefficient of `oddLift f` equals the empty-set coefficient `f̂(∅)`. -/
private theorem fourierCoeff_oddLift_none (f : (ι → Bool) → Bool) :
    fourierCoeff (fun y => signVal (oddLift f y)) {none} =
      fourierCoeff (fun x => signVal (f x)) ∅ := by
  simp only [fourierCoeff, chi_singleton, chi_empty, mul_one, oddLift]
  have hpt (y : Option ι → Bool) :
      signVal (y none ^^ f (fun i => y none ^^ y (some i))) * signVal (y none) =
        signVal (f (fun i => y none ^^ y (some i))) := by
    rw [signVal_xor, mul_right_comm, signVal_mul_self, one_mul]
  simp only [hpt]
  rw [expect_option_fun]
  have hinner (b : Bool) :
      𝔼 z : ι → Bool, signVal (f (fun i => Option.elim' b z none ^^ Option.elim' b z (some i))) =
        𝔼 x : ι → Bool, signVal (f x) := by
    simpa only [Option.elim'_none, Option.elim'_some] using
      expect_xor_const b (fun x => signVal (f x))
  simp only [hinner, Fintype.expect_const]

/-- The `{some i}` Fourier coefficient of `oddLift f` equals the `{i}` coefficient `f̂({i})`. -/
private theorem fourierCoeff_oddLift_some (f : (ι → Bool) → Bool) (i : ι) :
    fourierCoeff (fun y => signVal (oddLift f y)) {some i} =
      fourierCoeff (fun x => signVal (f x)) {i} := by
  simp only [fourierCoeff, chi_singleton, oddLift]
  have hpt (y : Option ι → Bool) :
      signVal (y none ^^ f (fun j => y none ^^ y (some j))) * signVal (y (some i)) =
        signVal (f (fun j => y none ^^ y (some j))) * signVal (y none ^^ y (some i)) := by
    rw [signVal_xor, signVal_xor]
    ring
  simp only [hpt]
  rw [expect_option_fun]
  have hinner (b : Bool) :
      𝔼 z : ι → Bool,
          signVal (f (fun j => Option.elim' b z none ^^ Option.elim' b z (some j))) *
            signVal (Option.elim' b z none ^^ Option.elim' b z (some i)) =
        𝔼 x : ι → Bool, signVal (f x) * signVal (x i) := by
    simpa only [Option.elim'_none, Option.elim'_some] using
      expect_xor_const b (fun x => signVal (f x) * signVal (x i))
  simp only [hinner, Fintype.expect_const]

/-- The degree-one Fourier weight of `oddLift f` equals `W⁰[F] + W¹[F] = 1 - W_{>1}[F]`. -/
private theorem levelWeight_one_oddLift (f : (ι → Bool) → Bool) :
    levelWeight 1 (fun y => signVal (oddLift f y)) =
      1 - fourierTailWeight 1 (fun x => signVal (f x)) := by
  rw [levelWeight_one, Fintype.sum_option, fourierCoeff_oddLift_none]
  simp only [fourierCoeff_oddLift_some]
  rw [fourierTailWeight_one_signVal, levelWeight_zero, levelWeight_one, fourierCoeff_empty]
  ring

/-- **Friedgut–Kalai–Naor degree-`≤ 1` stability, coefficient form**: if a Boolean function `f`,
read as signs, satisfies `W_{>1}[F] ≤ δ` with `δ ≤ 1 / 1600`, then either `|F̂(∅)| ≥ 1 - 3202 δ`
or `|F̂({i})| ≥ 1 - 3202 δ` for some coordinate `i`. -/
theorem exists_abs_fourierCoeff_le_one_of_fourierTailWeight_one_le
    {f : (ι → Bool) → Bool} {δ : ℝ} (hδ : δ ≤ 1 / 1600)
    (hW : fourierTailWeight 1 (fun x => signVal (f x)) ≤ δ) :
    1 - 3202 * δ ≤ |fourierCoeff (fun x => signVal (f x)) ∅| ∨
      ∃ i : ι, 1 - 3202 * δ ≤ |fourierCoeff (fun x => signVal (f x)) {i}| := by
  have hlift : 1 - δ ≤ levelWeight 1 (fun y => signVal (oddLift f y)) := by
    rw [levelWeight_one_oddLift]
    linarith
  obtain ⟨j, hj⟩ := exists_one_sub_le_abs_fourierCoeff_singleton hδ hlift
  cases j with
  | none =>
    rw [fourierCoeff_oddLift_none] at hj
    exact Or.inl hj
  | some i =>
    rw [fourierCoeff_oddLift_some] at hj
    exact Or.inr ⟨i, hj⟩

/-- **Friedgut–Kalai–Naor degree-`≤ 1` stability, Hamming distance form**: if a Boolean function
`f`, read as signs, satisfies `W_{>1}[F] ≤ δ`, then `f` is `1601 δ`-close in relative Hamming
distance either to a constant function `x ↦ b` or to a dictator / negated dictator `x ↦ b ⊕ x_i`.
No nonemptiness assumption on `ι` is required. -/
theorem exists_const_or_xor_hammingDist_div_le_of_fourierTailWeight_one_le
    {f : (ι → Bool) → Bool} {δ : ℝ}
    (hW : fourierTailWeight 1 (fun x => signVal (f x)) ≤ δ) :
    (∃ b : Bool, (hammingDist f (fun _ => b) : ℝ) / 2 ^ Fintype.card ι ≤ 1601 * δ) ∨
      ∃ (i : ι) (b : Bool),
        (hammingDist f (fun x => b ^^ x i) : ℝ) / 2 ^ Fintype.card ι ≤ 1601 * δ := by
  classical
  rcases le_or_gt δ (1 / 1600) with hδ | hδ
  · rcases exists_abs_fourierCoeff_le_one_of_fourierTailWeight_one_le hδ hW with h0 | ⟨i, hi⟩
    · left
      set a := fourierCoeff (fun x => signVal (f x)) ∅
      refine ⟨decide (a < 0), ?_⟩
      have hcorr := expect_signVal_mul_signVal f (fun _ => decide (a < 0))
      have hcorr' : 𝔼 x, signVal (f x) * signVal (decide (a < 0)) = |a| := by
        rw [← expect_mul, show 𝔼 x, signVal (f x) = a from (fourierCoeff_empty _).symm]
        by_cases ha : a < 0
        · rw [decide_eq_true ha, signVal_true, abs_of_neg ha]; ring
        · rw [decide_eq_false ha, signVal_false, abs_of_nonneg (not_lt.mp ha), mul_one]
      rw [hcorr', mul_div_assoc] at hcorr
      linarith only [h0, hcorr]
    · right
      set a := fourierCoeff (fun x => signVal (f x)) {i}
      refine ⟨i, decide (a < 0), ?_⟩
      have hcorr := expect_signVal_mul_signVal f (fun x => decide (a < 0) ^^ x i)
      have hcorr' : 𝔼 x, signVal (f x) * signVal (decide (a < 0) ^^ x i) = |a| := by
        have hmul : 𝔼 x, signVal (f x) * signVal (decide (a < 0) ^^ x i) =
            signVal (decide (a < 0)) * a := by
          rw [show a = 𝔼 x, signVal (f x) * chi ℝ {i} x from rfl, mul_expect]
          exact expect_congr rfl fun _ _ => by rw [signVal_xor, chi_singleton]; ring
        by_cases ha : a < 0
        · rw [hmul, decide_eq_true ha, signVal_true, abs_of_neg ha]; ring
        · rw [hmul, decide_eq_false ha, signVal_false, abs_of_nonneg (not_lt.mp ha), one_mul]
      rw [hcorr', mul_div_assoc] at hcorr
      linarith only [hi, hcorr]
  · left
    refine ⟨false, ?_⟩
    have h1 : (hammingDist f (fun _ => false) : ℝ) ≤ 2 ^ Fintype.card ι := by
      have := hammingDist_le_card_fintype (x := f) (y := fun _ => false)
      rw [Fintype.card_fun, Fintype.card_bool] at this
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hδ, h1, pow_pos (by norm_num : (0 : ℝ) < 2) (Fintype.card ι)]

/-- **Exact degree-`≤ 1` Boolean functions**: a Boolean function `f`, read as signs, has zero
Fourier tail weight above degree one if and only if `f` is a constant or a signed dictator
`x ↦ b ⊕ x_i`. -/
theorem fourierTailWeight_one_signVal_eq_zero_iff (f : (ι → Bool) → Bool) :
    fourierTailWeight 1 (fun x => signVal (f x)) = 0 ↔
      (∃ b : Bool, f = fun _ => b) ∨ ∃ (i : ι) (b : Bool), f = fun x => b ^^ x i := by
  constructor
  · intro hW
    rcases exists_const_or_xor_hammingDist_div_le_of_fourierTailWeight_one_le (f := f) (δ := 0)
        (by linarith) with ⟨b, hb⟩ | ⟨i, b, hib⟩
    · left
      refine ⟨b, hammingDist_eq_zero.mp ?_⟩
      rw [mul_zero, div_le_iff₀ (by positivity), zero_mul] at hb
      exact_mod_cast le_antisymm hb (Nat.cast_nonneg _)
    · right
      refine ⟨i, b, hammingDist_eq_zero.mp ?_⟩
      rw [mul_zero, div_le_iff₀ (by positivity), zero_mul] at hib
      exact_mod_cast le_antisymm hib (Nat.cast_nonneg _)
  · rintro (⟨b, rfl⟩ | ⟨i, b, rfl⟩)
    · rw [fourierTailWeight_one_signVal, levelWeight_zero, levelWeight_one]
      have h0 : (𝔼 _x : ι → Bool, signVal b) ^ 2 = 1 := by
        rw [Fintype.expect_const, sq, signVal_mul_self]
      have h1 : ∀ i : ι, fourierCoeff (fun _ : ι → Bool => signVal b) {i} = 0 := fun i => by
        rw [fourierCoeff_const, ite_eq_right_iff]
        exact fun h => absurd h (singleton_ne_empty i)
      simp only [h0, h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sum_const_zero, sub_self]
    · rw [fourierTailWeight_one_signVal, levelWeight_zero, levelWeight_one]
      have h0 : (𝔼 x : ι → Bool, signVal (b ^^ x i)) = 0 := by
        rw [show (fun x : ι → Bool => signVal (b ^^ x i)) =
            fun x => signVal b * chi ℝ {i} x from
            funext fun x => by rw [signVal_xor, chi_singleton],
          ← mul_expect, expect_chi, ite_eq_right (singleton_ne_empty i), mul_zero]
      have h1 : ∑ j : ι, fourierCoeff (fun x : ι → Bool => signVal (b ^^ x i)) {j} ^ 2 = 1 := by
        have hval (j : ι) : fourierCoeff (fun x : ι → Bool => signVal (b ^^ x i)) {j} =
            if j = i then signVal b else 0 := by
          rw [fourierCoeff,
            show (fun x : ι → Bool => signVal (b ^^ x i) * chi ℝ {j} x) =
              fun x => signVal b * (chi ℝ {i} x * chi ℝ {j} x) from
              funext fun x => by rw [signVal_xor, ← chi_singleton, mul_assoc],
            ← mul_expect, expect_chi_mul_chi]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, Ne.symm hji]
        simp only [hval, ite_pow, zero_pow two_ne_zero, sum_ite_eq', mem_univ, ↓reduceIte, sq,
          signVal_mul_self]
      rw [h0, zero_pow two_ne_zero, h1]
      ring

/-! ### Friedgut's junta theorem in Fourier-tail form -/

/-- **Friedgut's junta theorem from total influence and Fourier tail weight**: if a Boolean
function `f`, read as signs, has `I[F] ≤ K` and `W_{>k}[F] ≤ ε` with `0 < ε`, then there is a
coordinate set `J` of size at most `K ^ 3 * 9 ^ k / ε ^ 2` and a Boolean `J`-junta `g` at
relative Hamming distance at most `ε` from `f`. -/
theorem exists_dependsOn_hammingDist_div_le_of_fourierTailWeight_le
    (f : (ι → Bool) → Bool) {K ε : ℝ} (hε : 0 < ε)
    (hI : totalInfluence (fun x => signVal (f x)) ≤ K) (k : ℕ)
    (hW : fourierTailWeight k (fun x => signVal (f x)) ≤ ε) :
    ∃ (J : Finset ι) (g : (ι → Bool) → Bool),
      (#J : ℝ) ≤ K ^ 3 * 9 ^ k / ε ^ 2 ∧ DependsOn g (J : Set ι) ∧
        (hammingDist f g : ℝ) / 2 ^ Fintype.card ι ≤ ε := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  rcases ((totalInfluence_nonneg F).trans hI).lt_or_eq with hK | hK0
  · set τ : ℝ := ε ^ 2 / (K ^ 2 * 9 ^ k)
    have hτ : 0 < τ := by positivity
    set J : Finset ι := {i | τ ≤ influence i F}
    have hcard : (#J : ℝ) ≤ K ^ 3 * 9 ^ k / ε ^ 2 := by
      refine (card_filter_le_influence_le_div_of_totalInfluence_le F hτ hI).trans_eq ?_
      simp only [τ]
      field_simp
    have hJ : ∀ i ∉ J, influence i F ≤ τ := fun i hi =>
      (not_le.1 fun h => hi (mem_filter.2 ⟨mem_univ i, h⟩)).le
    obtain ⟨g, hg, hfg⟩ :=
      exists_dependsOn_hammingDist_div_le_of_sum_lt_card_fourierCoeff_sq_le f hI k hJ hW
    exact ⟨J, g, hcard, hg, hfg⟩
  · have hI0 : totalInfluence F = 0 := le_antisymm (hK0 ▸ hI) (totalInfluence_nonneg F)
    have hJ : ∀ i ∉ (∅ : Finset ι), influence i F ≤ ε ^ 2 / (K ^ 2 * 9 ^ k) := fun i _ => by
      have hi0 : influence i F = 0 :=
        le_antisymm ((influence_le_totalInfluence i F).trans_eq hI0) (influence_nonneg i F)
      rw [hi0]
      positivity
    obtain ⟨g, hg, hfg⟩ :=
      exists_dependsOn_hammingDist_div_le_of_sum_lt_card_fourierCoeff_sq_le f hI k hJ hW
    refine ⟨∅, g, ?_, hg, hfg⟩
    simp [← hK0]

/-! ### Discrete cube `L¹`-gradient isoperimetry -/

/-- Two-dimensional Euclidean Minkowski inequality for finite uniform averages:
`√((𝔼 P) ^ 2 + (𝔼 Q) ^ 2) ≤ 𝔼 √(P ^ 2 + Q ^ 2)`. -/
private theorem sqrt_expect_sq_add_expect_sq_le {α : Type*} [Fintype α] [Nonempty α]
    (P Q : α → ℝ) :
    √((𝔼 a, P a) ^ 2 + (𝔼 a, Q a) ^ 2) ≤ 𝔼 a, √(P a ^ 2 + Q a ^ 2) := by
  set U := 𝔼 a, P a
  set V := 𝔼 a, Q a
  set R := √(U ^ 2 + V ^ 2)
  rcases (Real.sqrt_nonneg (U ^ 2 + V ^ 2)).eq_or_lt with hR0 | hRpos
  · rw [show R = 0 from hR0.symm]
    exact expect_nonneg fun _ _ => Real.sqrt_nonneg _
  · refine le_of_mul_le_mul_right ?_ hRpos
    have hRsq : R * R = U ^ 2 + V ^ 2 := Real.mul_self_sqrt (by positivity)
    have hpt (a : α) : P a * U + Q a * V ≤ √(P a ^ 2 + Q a ^ 2) * R := by
      have hsq : (P a * U + Q a * V) ^ 2 ≤ (√(P a ^ 2 + Q a ^ 2) * R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (P a * V - Q a * U)]
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hRpos.le)
    calc R * R = U ^ 2 + V ^ 2 := hRsq
      _ = 𝔼 a, (P a * U + Q a * V) := by
          rw [expect_add_distrib, ← expect_mul, ← expect_mul]
          ring
      _ ≤ 𝔼 a, (√(P a ^ 2 + Q a ^ 2) * R) := expect_le_expect fun a _ => hpt a
      _ = (𝔼 a, √(P a ^ 2 + Q a ^ 2)) * R := (expect_mul _ _ _).symm

/-- Two-point step for the `L¹`-gradient isoperimetric inequality with profile `ψ(t) = t (1 - t)`:
for `a, b ∈ [0, 1]`, the average of `√(ψ(a)^2 + d^2 / 2)` and `√(ψ(b)^2 + d^2 / 2)` (with
`d = (a - b) / 2`) is at least `ψ((a + b) / 2)`. -/
private theorem isoperimetric_two_point {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ((a + b) / 2) * (1 - (a + b) / 2) ≤
      (√((a * (1 - a)) ^ 2 + ((a - b) / 2) ^ 2 / 2) +
        √((b * (1 - b)) ^ 2 + ((a - b) / 2) ^ 2 / 2)) / 2 := by
  set A := a * (1 - a)
  set B := b * (1 - b)
  set m := (a + b) / 2
  set d := (a - b) / 2
  have hA : 0 ≤ A := mul_nonneg ha0 (by linarith)
  have hB : 0 ≤ B := mul_nonneg hb0 (by linarith)
  have hm0 : 0 ≤ m := by dsimp only [m]; linarith
  have hm1 : m ≤ 1 := by dsimp only [m]; linarith
  have hψm0 : 0 ≤ m * (1 - m) := mul_nonneg hm0 (by linarith)
  have hψm4 : m * (1 - m) ≤ 1 / 4 := by nlinarith [sq_nonneg (m - 1 / 2)]
  -- Step 1: `m (1 - m) ≤ √(((A + B) / 2)^2 + d^2 / 2)`
  have hstep1 : m * (1 - m) ≤ √(((A + B) / 2) ^ 2 + d ^ 2 / 2) := by
    have havg : (A + B) / 2 = m * (1 - m) - d ^ 2 := by
      simp only [A, B, m, d]
      ring
    rw [havg]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg d, sq_nonneg (d ^ 2)]
  -- Step 2: `√(((A + B) / 2)^2 + d^2 / 2) ≤ (√(A^2 + d^2 / 2) + √(B^2 + d^2 / 2)) / 2`
  have hstep2 : √(((A + B) / 2) ^ 2 + d ^ 2 / 2) ≤
      (√(A ^ 2 + d ^ 2 / 2) + √(B ^ 2 + d ^ 2 / 2)) / 2 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [Real.sq_sqrt (by positivity), div_pow (√(A ^ 2 + d ^ 2 / 2) + √(B ^ 2 + d ^ 2 / 2)) 2 2,
      add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hprod : A * B + d ^ 2 / 2 ≤ √(A ^ 2 + d ^ 2 / 2) * √(B ^ 2 + d ^ 2 / 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg ((A - B) * d)]
    nlinarith
  exact hstep1.trans hstep2

/-- Inductive core on `Fin n` of the discrete cube `L¹`-gradient isoperimetric inequality. -/
private theorem expect_mul_one_sub_le_expect_sqrt_gradient_sq_fin :
    ∀ (n : ℕ) (h : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
      (𝔼 x, h x) * (1 - 𝔼 x, h x) ≤
        𝔼 x, √((h x * (1 - h x)) ^ 2 + (1 / 2) * ∑ i, derivative i h x ^ 2)
  | 0, h, hh => by
    rw [Fintype.expect_unique, Fintype.expect_unique]
    simp only [Finset.univ_eq_empty, sum_empty, mul_zero, add_zero]
    exact (Real.sqrt_sq (mul_nonneg (hh _).1 (sub_nonneg.2 (hh _).2))).ge
  | n + 1, h, hh => by
    let consB : Bool → (Fin n → Bool) → (Fin (n + 1) → Bool) :=
      fun b y => Fin.cons (α := fun _ => Bool) b y
    let h₀ : (Fin n → Bool) → ℝ := fun y => h (consB false y)
    let h₁ : (Fin n → Bool) → ℝ := fun y => h (consB true y)
    have hh₀ : ∀ y, 0 ≤ h₀ y ∧ h₀ y ≤ 1 := fun y => hh (consB false y)
    have hh₁ : ∀ y, 0 ≤ h₁ y ∧ h₁ y ≤ 1 := fun y => hh (consB true y)
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun p => consB p.1 p.2
        left_inv := fun x => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨b, y⟩ => by simp [consB] }
    have hexp (φ : (Fin (n + 1) → Bool) → ℝ) :
        𝔼 x, φ x = (𝔼 y, φ (consB false y) + 𝔼 y, φ (consB true y)) / 2 := by
      have h1 : 𝔼 x, φ x = 𝔼 p : Bool × (Fin n → Bool), φ (consB p.1 p.2) :=
        Fintype.expect_equiv e _ _ fun x => congrArg φ (e.left_inv x).symm
      rw [h1, Fintype.expect_prod_type, Fintype.expect_bool]
    -- Compute derivatives of `h` at `consB b y`
    have hd0 (b : Bool) (y : Fin n → Bool) :
        derivative 0 h (consB b y) = (h₀ y - h₁ y) / 2 := by
      simp only [derivative, h₀, h₁]
      have hf : Function.update (consB b y) 0 false = consB false y := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [consB]
      have ht : Function.update (consB b y) 0 true = consB true y := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [consB]
      rw [hf, ht]
    have hds_false (i : Fin n) (y : Fin n → Bool) :
        derivative i.succ h (consB false y) = derivative i h₀ y := by
      simp only [derivative, h₀]
      have hu (c : Bool) : Function.update (consB false y) i.succ c =
          consB false (Function.update y i c) := by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp [consB, (Fin.succ_ne_zero i).symm]
        · intro k
          by_cases hki : k = i
          · subst hki; simp [consB]
          · simp [consB, hki]
      rw [hu false, hu true]
    have hds_true (i : Fin n) (y : Fin n → Bool) :
        derivative i.succ h (consB true y) = derivative i h₁ y := by
      simp only [derivative, h₁]
      have hu (c : Bool) : Function.update (consB true y) i.succ c =
          consB true (Function.update y i c) := by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp [consB, (Fin.succ_ne_zero i).symm]
        · intro k
          by_cases hki : k = i
          · subst hki; simp [consB]
          · simp [consB, hki]
      rw [hu false, hu true]
    -- Apply Minkowski + IH to each half
    let P₀ : (Fin n → Bool) → ℝ := fun y =>
      √((h₀ y * (1 - h₀ y)) ^ 2 + (1 / 2) * ∑ i, derivative i h₀ y ^ 2)
    let P₁ : (Fin n → Bool) → ℝ := fun y =>
      √((h₁ y * (1 - h₁ y)) ^ 2 + (1 / 2) * ∑ i, derivative i h₁ y ^ 2)
    let Q : (Fin n → Bool) → ℝ := fun y => |h₀ y - h₁ y| / (2 * √2)
    have hQ : |𝔼 y, h₀ y - 𝔼 y, h₁ y| / (2 * √2) ≤ 𝔼 y, Q y := by
      have hcard : (0 : ℝ) < #(univ : Finset (Fin n → Bool)) :=
        Nat.cast_pos.2 univ_nonempty.card_pos
      have habs : |𝔼 y, (h₀ y - h₁ y)| ≤ 𝔼 y, |h₀ y - h₁ y| := by
        rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, abs_div,
          abs_of_pos hcard]
        exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hcard.le
      rw [expect_sub_distrib] at habs
      have hdiv : 𝔼 y, Q y = (𝔼 y, |h₀ y - h₁ y|) / (2 * √2) := by
        simp only [Q, expect_div]
      rw [hdiv]
      exact div_le_div_of_nonneg_right habs (by positivity)
    have hQsq : (|𝔼 y, h₀ y - 𝔼 y, h₁ y| / (2 * √2)) ^ 2 =
        ((𝔼 y, h₀ y - 𝔼 y, h₁ y) / 2) ^ 2 / 2 := by
      rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    have hIH₀ := expect_mul_one_sub_le_expect_sqrt_gradient_sq_fin n h₀ hh₀
    have hIH₁ := expect_mul_one_sub_le_expect_sqrt_gradient_sq_fin n h₁ hh₁
    have ha0 : 0 ≤ 𝔼 y, h₀ y := expect_nonneg fun y _ => (hh₀ y).1
    have ha1 : 𝔼 y, h₀ y ≤ 1 := expect_le univ_nonempty fun y _ => (hh₀ y).2
    have hb0 : 0 ≤ 𝔼 y, h₁ y := expect_nonneg fun y _ => (hh₁ y).1
    have hb1 : 𝔼 y, h₁ y ≤ 1 := expect_le univ_nonempty fun y _ => (hh₁ y).2
    have hQpt (y : Fin n → Bool) : Q y ^ 2 = ((h₀ y - h₁ y) / 2) ^ 2 / 2 := by
      dsimp only [Q]
      rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    have hhalf₀ :
        √(((𝔼 y, h₀ y) * (1 - 𝔼 y, h₀ y)) ^ 2 + ((𝔼 y, h₀ y - 𝔼 y, h₁ y) / 2) ^ 2 / 2) ≤
          𝔼 y, √((h (consB false y) * (1 - h (consB false y))) ^ 2 +
            (1 / 2) * ∑ i, derivative i h (consB false y) ^ 2) := by
      calc √(((𝔼 y, h₀ y) * (1 - 𝔼 y, h₀ y)) ^ 2 + ((𝔼 y, h₀ y - 𝔼 y, h₁ y) / 2) ^ 2 / 2)
          = √(((𝔼 y, h₀ y) * (1 - 𝔼 y, h₀ y)) ^ 2 + (|𝔼 y, h₀ y - 𝔼 y, h₁ y| / (2 * √2)) ^ 2) := by
            rw [hQsq]
        _ ≤ √((𝔼 y, P₀ y) ^ 2 + (𝔼 y, Q y) ^ 2) := by
            refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
            · exact pow_le_pow_left₀ (mul_nonneg ha0 (by linarith)) hIH₀ 2
            · exact pow_le_pow_left₀ (by positivity) hQ 2
        _ ≤ 𝔼 y, √(P₀ y ^ 2 + Q y ^ 2) := sqrt_expect_sq_add_expect_sq_le P₀ Q
        _ = 𝔼 y, √((h (consB false y) * (1 - h (consB false y))) ^ 2 +
              (1 / 2) * ∑ i, derivative i h (consB false y) ^ 2) := by
            refine expect_congr rfl fun y _ => congrArg Real.sqrt ?_
            have hP0sq : P₀ y ^ 2 =
                (h₀ y * (1 - h₀ y)) ^ 2 + (1 / 2) * ∑ i, derivative i h₀ y ^ 2 :=
              Real.sq_sqrt (add_nonneg (sq_nonneg _)
                (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)))
            rw [hP0sq, hQpt, Fin.sum_univ_succ, hd0]
            simp only [hds_false, h₀]
            ring
    have hhalf₁ :
        √(((𝔼 y, h₁ y) * (1 - 𝔼 y, h₁ y)) ^ 2 + ((𝔼 y, h₀ y - 𝔼 y, h₁ y) / 2) ^ 2 / 2) ≤
          𝔼 y, √((h (consB true y) * (1 - h (consB true y))) ^ 2 +
            (1 / 2) * ∑ i, derivative i h (consB true y) ^ 2) := by
      calc √(((𝔼 y, h₁ y) * (1 - 𝔼 y, h₁ y)) ^ 2 + ((𝔼 y, h₀ y - 𝔼 y, h₁ y) / 2) ^ 2 / 2)
          = √(((𝔼 y, h₁ y) * (1 - 𝔼 y, h₁ y)) ^ 2 + (|𝔼 y, h₀ y - 𝔼 y, h₁ y| / (2 * √2)) ^ 2) := by
            rw [hQsq]
        _ ≤ √((𝔼 y, P₁ y) ^ 2 + (𝔼 y, Q y) ^ 2) := by
            refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
            · exact pow_le_pow_left₀ (mul_nonneg hb0 (by linarith)) hIH₁ 2
            · exact pow_le_pow_left₀ (by positivity) hQ 2
        _ ≤ 𝔼 y, √(P₁ y ^ 2 + Q y ^ 2) := sqrt_expect_sq_add_expect_sq_le P₁ Q
        _ = 𝔼 y, √((h (consB true y) * (1 - h (consB true y))) ^ 2 +
              (1 / 2) * ∑ i, derivative i h (consB true y) ^ 2) := by
            refine expect_congr rfl fun y _ => congrArg Real.sqrt ?_
            have hP1sq : P₁ y ^ 2 =
                (h₁ y * (1 - h₁ y)) ^ 2 + (1 / 2) * ∑ i, derivative i h₁ y ^ 2 :=
              Real.sq_sqrt (add_nonneg (sq_nonneg _)
                (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)))
            rw [hP1sq, hQpt, Fin.sum_univ_succ, hd0]
            simp only [hds_true, h₁]
            ring
    rw [hexp h, hexp]
    calc ((𝔼 y, h₀ y + 𝔼 y, h₁ y) / 2) * (1 - (𝔼 y, h₀ y + 𝔼 y, h₁ y) / 2)
        ≤ (√(((𝔼 y, h₀ y) * (1 - 𝔼 y, h₀ y)) ^ 2 + ((𝔼 y, h₀ y - 𝔼 y, h₁ y) / 2) ^ 2 / 2) +
            √(((𝔼 y, h₁ y) * (1 - 𝔼 y, h₁ y)) ^ 2 + ((𝔼 y, h₀ y - 𝔼 y, h₁ y) / 2) ^ 2 / 2)) / 2 :=
          isoperimetric_two_point ha0 ha1 hb0 hb1
      _ ≤ _ := by linarith

/-- **Discrete cube `L¹`-gradient isoperimetric inequality**: for every function
`h : (ι → Bool) → ℝ` with values in `[0, 1]`,
`(𝔼 h)(1 - 𝔼 h) ≤ 𝔼 √((h (1 - h)) ^ 2 + (1 / 2) ∑ᵢ (Dᵢ h) ^ 2)`. -/
theorem expect_mul_one_sub_le_expect_sqrt_gradient_sq (h : (ι → Bool) → ℝ)
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    (𝔼 x, h x) * (1 - 𝔼 x, h x) ≤
      𝔼 x, √((h x * (1 - h x)) ^ 2 + (1 / 2) * ∑ i, derivative i h x ^ 2) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let h' : (Fin (Fintype.card ι) → Bool) → ℝ := fun y => h (fun i => y (e i))
  have hh' : ∀ y, 0 ≤ h' y ∧ h' y ≤ 1 := fun y => hh _
  have hbase := expect_mul_one_sub_le_expect_sqrt_gradient_sq_fin (Fintype.card ι) h' hh'
  have hexp_h : 𝔼 y, h' y = 𝔼 x, h x := by
    have := Fintype.expect_comp_arrowCongr e.symm h
    simpa only [Equiv.symm_symm, h'] using this
  have hsum (y : Fin (Fintype.card ι) → Bool) :
      ∑ j : Fin (Fintype.card ι), derivative j h' y ^ 2 =
        ∑ i : ι, derivative i h (fun i => y (e i)) ^ 2 := by
    rw [← e.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    have hd := derivative_comp_arrowCongr e.symm (e i) h y
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply] at hd
    exact congrArg (· ^ 2) hd
  have hexp_rhs :
      𝔼 y, √((h' y * (1 - h' y)) ^ 2 + (1 / 2) * ∑ j, derivative j h' y ^ 2) =
        𝔼 x, √((h x * (1 - h x)) ^ 2 + (1 / 2) * ∑ i, derivative i h x ^ 2) := by
    simp only [hsum]
    have := Fintype.expect_comp_arrowCongr e.symm
      (fun x => √((h x * (1 - h x)) ^ 2 + (1 / 2) * ∑ i, derivative i h x ^ 2))
    simpa only [Equiv.symm_symm, h'] using this
  rwa [hexp_h, hexp_rhs] at hbase

/-- **Talagrand's `√`-sensitivity boundary inequality**: for every Boolean function `f`, read as
signs `F`, `Var[F] ≤ √2 · 𝔼 √(s_f(x))`, where `s_f(x)` is the sensitivity of `f` at `x`. -/
theorem expect_sub_expect_sq_signVal_le_sqrt_two_mul_expect_sqrt_sensitivity
    (f : (ι → Bool) → Bool) :
    𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 ≤
      √2 * 𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) := by
  let h : (ι → Bool) → ℝ := fun x => (1 - signVal (f x)) / 2
  have hh (x : ι → Bool) : 0 ≤ h x ∧ h x ≤ 1 := by
    simp only [h]; cases f x <;> norm_num
  have h01 (x : ι → Bool) : h x * (1 - h x) = 0 := by
    simp only [h]; cases f x <;> norm_num
  have hd (i : ι) (x : ι → Bool) :
      derivative i h x ^ 2 = derivative i (fun z => signVal (f z)) x ^ 2 / 4 := by
    simp only [derivative, h]
    ring
  have hvar : 4 * ((𝔼 x, h x) * (1 - 𝔼 x, h x)) =
      𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 := by
    have hEh : 𝔼 x, h x = (1 - 𝔼 x, signVal (f x)) / 2 := by
      dsimp only [h]
      rw [← expect_div, expect_sub_distrib, Fintype.expect_const]
    rw [expect_sub_expect_sq_signVal, hEh]
    ring
  have hiso := expect_mul_one_sub_le_expect_sqrt_gradient_sq h hh
  have hrhs (x : ι → Bool) :
      4 * √((h x * (1 - h x)) ^ 2 + (1 / 2) * ∑ i, derivative i h x ^ 2) =
        √2 * √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) := by
    simp only [h01, hd, zero_pow two_ne_zero, zero_add]
    rw [← sum_div]
    have hsens : ∑ i, derivative i (fun z => signVal (f z)) x ^ 2 =
        (#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) :=
      sum_gradient_signVal_sq f x
    rw [hsens]
    have hs0 : (0 : ℝ) ≤ #{i | f (Function.update x i (!x i)) ≠ f x} := Nat.cast_nonneg _
    rw [show (1 / 2 : ℝ) * ((#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) / 4) =
        (1 / 8) * (#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) by ring,
      Real.sqrt_mul (by norm_num)]
    have h4 : 4 * √(1 / 8 : ℝ) = √2 := by
      refine le_antisymm ?_ ?_ <;>
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_ <;>
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] <;>
        norm_num
    rw [← mul_assoc, h4]
  rw [← hvar]
  calc 4 * ((𝔼 x, h x) * (1 - 𝔼 x, h x))
      ≤ 4 * 𝔼 x, √((h x * (1 - h x)) ^ 2 + (1 / 2) * ∑ i, derivative i h x ^ 2) := by linarith
    _ = 𝔼 x, (4 * √((h x * (1 - h x)) ^ 2 + (1 / 2) * ∑ i, derivative i h x ^ 2)) := by
        rw [mul_expect]
    _ = 𝔼 x, (√2 * √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ)) :=
        expect_congr rfl fun x _ => hrhs x
    _ = √2 * 𝔼 x, √(#{i | f (Function.update x i (!x i)) ≠ f x} : ℝ) := by rw [mul_expect]

/-! ### Random-restriction low-degree influence bound -/

/-- If a Boolean function `h` read as signs `H` has small variance `Var[H] ≤ 1 / 128`, then the
sharp level-one inequality forces `W¹[H] ≤ W_{>1}[H]`. -/
private theorem levelWeight_one_le_fourierTailWeight_one_of_variance_le
    (h : (ι → Bool) → Bool)
    (hvar : 𝔼 x, (signVal (h x) - 𝔼 y, signVal (h y)) ^ 2 ≤ 1 / 128) :
    levelWeight 1 (fun x => signVal (h x)) ≤ fourierTailWeight 1 (fun x => signVal (h x)) := by
  set H : (ι → Bool) → ℝ := fun x => signVal (h x)
  set d₀ : ℝ := (hammingDist h (fun _ => false) : ℝ) / 2 ^ Fintype.card ι
  set d₁ : ℝ := (hammingDist h (fun _ => true) : ℝ) / 2 ^ Fintype.card ι
  set μ : ℝ := min d₀ d₁
  have h2μ : 2 * μ ≤ 𝔼 x, (H x - 𝔼 y, H y) ^ 2 :=
    two_mul_min_le_expect_sub_expect_sq_signVal h
  have hμ0 : 0 ≤ μ := le_min (by positivity) (by positivity)
  have hμ256 : μ ≤ 1 / 256 := by linarith
  -- Choose the smaller of `{h = true}` and `{h = false}` so its volume is `μ`.
  have hW1 : levelWeight 1 H ≤ 8 * μ ^ 2 * Real.log μ⁻¹ := by
    have hind (b : Bool) :
        levelWeight 1 H = 4 * levelWeight 1 ({x | h x = b}.indicator (1 : (ι → Bool) → ℝ)) := by
      rw [levelWeight_one, levelWeight_one, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hsign (x : ι → Bool) :
          H x = signVal (!b) + (signVal b - signVal (!b)) *
            ({x | h x = b}.indicator (1 : (ι → Bool) → ℝ) x) := by
        simp only [H, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        cases b <;> cases h x <;> norm_num
      have hfc : fourierCoeff H {i} = (signVal b - signVal (!b)) *
          fourierCoeff ({x | h x = b}.indicator (1 : (ι → Bool) → ℝ)) {i} := by
        rw [funext hsign, fourierCoeff_add, fourierCoeff_const,
          ite_eq_right (singleton_ne_empty i), zero_add, fourierCoeff_const_mul]
      rw [hfc, mul_pow]
      have hsq : (signVal b - signVal (!b)) ^ 2 = 4 := by cases b <;> norm_num
      rw [hsq]
    have hvol_true : 𝔼 x, ({x | h x = true}.indicator (1 : (ι → Bool) → ℝ) x) = d₀ := by
      have hpt (x : ι → Bool) :
          ({x | h x = true}.indicator (1 : (ι → Bool) → ℝ) x) = (1 - H x) / 2 := by
        simp only [H, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        cases h x <;> norm_num
      simp only [hpt, ← expect_div, expect_sub_distrib, Fintype.expect_const]
      have he := expect_signVal h
      dsimp only [H, d₀]
      rw [he]
      ring
    have hvol_false : 𝔼 x, ({x | h x = false}.indicator (1 : (ι → Bool) → ℝ) x) = d₁ := by
      have hpt (x : ι → Bool) :
          ({x | h x = false}.indicator (1 : (ι → Bool) → ℝ) x) = (1 + H x) / 2 := by
        simp only [H, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        cases h x <;> norm_num
      simp only [hpt, ← expect_div, expect_add_distrib, Fintype.expect_const]
      have he := expect_signVal h
      have hsum := hammingDist_false_div_add_hammingDist_true_div h
      dsimp only [H, d₀, d₁] at he hsum ⊢
      rw [he, mul_div_assoc]
      linarith
    rcases le_total d₀ d₁ with hle | hle
    · have hμeq : μ = d₀ := min_eq_left hle
      have hlev := levelWeight_one_indicator_le {x : ι → Bool | h x = true}
      rw [hvol_true, ← hμeq] at hlev
      rw [hind true]
      linarith
    · have hμeq : μ = d₁ := min_eq_right hle
      have hlev := levelWeight_one_indicator_le {x : ι → Bool | h x = false}
      rw [hvol_false, ← hμeq] at hlev
      rw [hind false]
      linarith
  -- Bound `8 μ² log(1/μ) ≤ μ ≤ Var[H] / 2` for `μ ≤ 1 / 256`.
  have hle_half : levelWeight 1 H ≤ (𝔼 x, (H x - 𝔼 y, H y) ^ 2) / 2 := by
    rcases hμ0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_pow two_ne_zero, mul_zero, zero_mul] at hW1
      have hv0 : 0 ≤ 𝔼 x, (H x - 𝔼 y, H y) ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
      linarith
    · have hlog : Real.log μ⁻¹ ≤ 2 * √μ⁻¹ := by
        have hsq : μ⁻¹ = (√μ⁻¹) ^ 2 := (Real.sq_sqrt (inv_nonneg.2 hpos.le)).symm
        conv_lhs => rw [hsq]
        rw [Real.log_pow]
        push_cast
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (inv_pos.2 hpos))]
      have hmul : μ ^ 2 * √μ⁻¹ = μ * √μ := by
        rw [Real.sqrt_inv, sq]
        have hsq : √μ * √μ = μ := Real.mul_self_sqrt hpos.le
        have hne : √μ ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
        calc μ * μ * (√μ)⁻¹ = μ * (√μ * √μ) * (√μ)⁻¹ := by rw [hsq]
          _ = μ * √μ := by field_simp
      have hsqrt : √μ ≤ 1 / 16 :=
        Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      have h8 : 8 * μ ^ 2 * Real.log μ⁻¹ ≤ μ := by
        calc 8 * μ ^ 2 * Real.log μ⁻¹
            ≤ 8 * μ ^ 2 * (2 * √μ⁻¹) :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = 16 * (μ ^ 2 * √μ⁻¹) := by ring
          _ = 16 * (μ * √μ) := by rw [hmul]
          _ ≤ 16 * (μ * (1 / 16)) := by gcongr
          _ = μ := by ring
      linarith
  have hsplit := variance_signVal_eq_levelWeight_one_add_tail h
  dsimp only [H] at hle_half ⊢
  linarith

/-- Pointwise comparison of `W¹[H]` against `W_{>1}[H]` and a low/high decomposition `H = L' + H'`
for any Boolean function `h` read as signs `H`. -/
private theorem levelWeight_one_signVal_le_pointwise (h : (ι → Bool) → Bool)
    (L' H' : (ι → Bool) → ℝ) (hsum : ∀ x, signVal (h x) = L' x + H' x) :
    levelWeight 1 (fun x => signVal (h x)) ≤
      2 ^ 20 * fourierTailWeight 1 (fun x => signVal (h x)) +
        256 * ∑ i, fourierCoeff L' {i} ^ 4 + 16 * ∑ i, fourierCoeff H' {i} ^ 2 := by
  set H : (ι → Bool) → ℝ := fun x => signVal (h x)
  have hL4 : 0 ≤ ∑ i, fourierCoeff L' {i} ^ 4 := sum_nonneg fun _ _ => by positivity
  have hH2 : 0 ≤ ∑ i, fourierCoeff H' {i} ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hT0 : 0 ≤ fourierTailWeight 1 H := fourierTailWeight_nonneg 1 H
  have hW1_le : levelWeight 1 H ≤ 1 := sum_fourierCoeff_sq_signVal_le_one h _
  rcases le_or_gt (𝔼 x, (H x - 𝔼 y, H y) ^ 2) (1 / 128) with hvar | hvar
  · have h1 := levelWeight_one_le_fourierTailWeight_one_of_variance_le h hvar
    dsimp only [H] at hT0 ⊢
    nlinarith
  · rcases le_or_gt (1 / (2 ^ 20 : ℝ)) (fourierTailWeight 1 H) with hbig | hsmall
    · nlinarith
    · -- Small tail and non-tiny variance: FKN forces a large degree-one coefficient.
      have hδ1600 : fourierTailWeight 1 H ≤ 1 / 1600 := by linarith
      rcases exists_abs_fourierCoeff_le_one_of_fourierTailWeight_one_le hδ1600 le_rfl with
        hconst | ⟨i, hi⟩
      · -- Cannot be close to constant because `Var[H] > 1 / 128`.
        have hvar_eq : 𝔼 x, (H x - 𝔼 y, H y) ^ 2 = 1 - |fourierCoeff H ∅| ^ 2 := by
          rw [expect_sub_expect_sq_signVal, fourierCoeff_empty, sq_abs]
        have habs1 : |fourierCoeff H ∅| ≤ 1 := abs_fourierCoeff_signVal_le_one h ∅
        nlinarith [abs_nonneg (fourierCoeff H ∅)]
      · -- Some coordinate `i` has `|Ĥ({i})| ≥ 1 / 2`.
        have hhalf : (1 / 2 : ℝ) ≤ |fourierCoeff H {i}| := by linarith
        have hfc : fourierCoeff H {i} = fourierCoeff L' {i} + fourierCoeff H' {i} := by
          have : H = fun x => L' x + H' x := funext hsum
          rw [this, fourierCoeff_add]
        have htri : |fourierCoeff H {i}| ≤ |fourierCoeff L' {i}| + |fourierCoeff H' {i}| := by
          rw [hfc]; exact abs_add_le _ _
        rcases le_or_gt (1 / 4 : ℝ) |fourierCoeff L' {i}| with hL | hL
        · have hi4 : 1 ≤ 256 * fourierCoeff L' {i} ^ 4 := by
            have h4 : (1 / 4 : ℝ) ^ 4 ≤ |fourierCoeff L' {i}| ^ 4 :=
              pow_le_pow_left₀ (by norm_num) hL 4
            rw [Even.pow_abs (by decide : Even 4)] at h4
            linarith
          have hsum4 : fourierCoeff L' {i} ^ 4 ≤ ∑ j, fourierCoeff L' {j} ^ 4 :=
            single_le_sum (f := fun j => fourierCoeff L' {j} ^ 4) (fun _ _ => by positivity)
              (mem_univ i)
          nlinarith
        · have hH : (1 / 4 : ℝ) ≤ |fourierCoeff H' {i}| := by linarith
          have hi2 : 1 ≤ 16 * fourierCoeff H' {i} ^ 2 := by
            have h2 : (1 / 4 : ℝ) ^ 2 ≤ |fourierCoeff H' {i}| ^ 2 :=
              pow_le_pow_left₀ (by norm_num) hH 2
            rw [sq_abs] at h2
            linarith
          have hsum2 : fourierCoeff H' {i} ^ 2 ≤ ∑ j, fourierCoeff H' {j} ^ 2 :=
            single_le_sum (f := fun j => fourierCoeff H' {j} ^ 2) (fun _ _ => sq_nonneg _)
              (mem_univ i)
          nlinarith

/-- Averaged over the fixed coordinates outside `R`, the degree-one Fourier weight of a restriction
to `R` equals the weight of `F` on sets meeting `R` in a single coordinate. -/
private theorem expect_levelWeight_one_piecewise (F : (ι → Bool) → ℝ) (R : Finset ι) :
    𝔼 z, levelWeight 1 (fun x => F (R.piecewise x z)) =
      ∑ U with #(U ∩ R) = 1, fourierCoeff F U ^ 2 := by
  simp only [levelWeight_one, expect_sum_comm, expect_fourierCoeff_piecewise_sq]
  calc ∑ i : ι, ∑ U with U ∩ R = {i}, fourierCoeff F U ^ 2
      = ∑ i : ι, ∑ U, if U ∩ R = {i} then fourierCoeff F U ^ 2 else 0 := by
        simp only [sum_filter]
    _ = ∑ U, ∑ i : ι, if U ∩ R = {i} then fourierCoeff F U ^ 2 else 0 := sum_comm
    _ = ∑ U with #(U ∩ R) = 1, fourierCoeff F U ^ 2 := by
        rw [sum_filter]
        refine sum_congr rfl fun U _ => ?_
        by_cases h1 : #(U ∩ R) = 1
        · obtain ⟨i, hi⟩ := card_eq_one.1 h1
          simp only [hi, card_singleton, ↓reduceIte, singleton_inj, sum_ite_eq, mem_univ]
        · rw [ite_eq_right h1]
          refine sum_eq_zero fun i _ => ?_
          rw [ite_eq_right_iff]
          intro hEq
          exact absurd (by rw [hEq, card_singleton]) h1

/-- Expected fourth power of degree-one coefficients of `lowDegreePart k F` restricted to `R ⊆ Jᶜ`,
bounded via the Bonami lemma and the coordinate influence threshold `τ`. -/
private theorem expect_sum_fourierCoeff_lowDegree_piecewise_pow_four_le
    (F : (ι → Bool) → ℝ) {k : ℕ} (hk : 1 ≤ k) {J R : Finset ι} (hdisj : Disjoint R J)
    {τ : ℝ} (hτ : 0 ≤ τ) (hJ : ∀ i ∉ J, influence i (lowDegreePart k F) ≤ τ) :
    𝔼 z, ∑ i, fourierCoeff (fun x => lowDegreePart k F (R.piecewise x z)) {i} ^ 4 ≤
      9 ^ (k - 1) * τ * ∑ U with #U ≤ k ∧ #(U ∩ R) = 1, fourierCoeff F U ^ 2 := by
  set L : (ι → Bool) → ℝ := lowDegreePart k F
  rw [expect_sum_comm]
  have hterm (i : ι) :
      𝔼 z, fourierCoeff (fun x => L (R.piecewise x z)) {i} ^ 4 ≤
        9 ^ (k - 1) * τ * ∑ U with U ∩ R = {i}, fourierCoeff L U ^ 2 := by
    set φ : (ι → Bool) → ℝ := fun z => fourierCoeff (fun x => L (R.piecewise x z)) {i}
    have hdeg : φ ∈ lowDegree ℝ ι (k - 1) := by
      have hφ : φ = ∑ U with U ∩ R = {i}, fourierCoeff L U • chi ℝ (U \ R) := by
        funext z
        simp only [φ, fourierCoeff_piecewise, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hφ]
      refine Submodule.sum_mem _ fun U hU => ?_
      by_cases hUk : #U ≤ k
      · refine Submodule.smul_mem _ _ ?_
        have hUR : U ∩ R = {i} := (mem_filter.1 hU).2
        have hsdiff : #(U \ R) ≤ k - 1 := by
          have hcard := card_sdiff_add_card_inter U R
          rw [hUR, card_singleton] at hcard
          omega
        exact lowDegree_mono hsdiff (chi_mem_lowDegree (U \ R))
      · have h0 : fourierCoeff L U = 0 := by
          simp only [L, fourierCoeff_lowDegreePart, hUk, ↓reduceIte]
        rw [h0, zero_smul]
        exact Submodule.zero_mem _
    have hbon := expect_pow_four_le hdeg
    have h2 : 𝔼 z, φ z ^ 2 = ∑ U with U ∩ R = {i}, fourierCoeff L U ^ 2 :=
      expect_fourierCoeff_piecewise_sq L R {i}
    have h2le : 𝔼 z, φ z ^ 2 ≤ τ := by
      rw [h2]
      by_cases hiR : i ∈ R
      · have hiJ : i ∉ J := Finset.disjoint_left.1 hdisj hiR
        calc ∑ U with U ∩ R = {i}, fourierCoeff L U ^ 2
            ≤ ∑ U with i ∈ U, fourierCoeff L U ^ 2 :=
              sum_le_sum_of_subset_of_nonneg
                (fun U hU => mem_filter.2 ⟨mem_univ U,
                  (mem_inter.1 ((mem_filter.1 hU).2 ▸ mem_singleton_self i)).1⟩)
                fun _ _ _ => sq_nonneg _
          _ = influence i L := (influence_eq_sum_fourierCoeff_sq i L).symm
          _ ≤ τ := hJ i hiJ
      · have hempty : (univ.filter fun U : Finset ι => U ∩ R = {i}) = ∅ := by
          ext U
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          intro hEq
          exact hiR (mem_inter.1 (hEq ▸ mem_singleton_self i)).2
        rw [hempty, sum_empty]
        exact hτ
    have h2nonneg : 0 ≤ 𝔼 z, φ z ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
    calc 𝔼 z, φ z ^ 4 ≤ 9 ^ (k - 1) * (𝔼 z, φ z ^ 2) ^ 2 := hbon
      _ ≤ 9 ^ (k - 1) * (τ * 𝔼 z, φ z ^ 2) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2le h2nonneg) (by positivity)
      _ = 9 ^ (k - 1) * τ * ∑ U with U ∩ R = {i}, fourierCoeff L U ^ 2 := by
          rw [h2]; ring
  calc ∑ i, 𝔼 z, fourierCoeff (fun x => L (R.piecewise x z)) {i} ^ 4
      ≤ ∑ i, 9 ^ (k - 1) * τ * ∑ U with U ∩ R = {i}, fourierCoeff L U ^ 2 :=
        sum_le_sum fun i _ => hterm i
    _ = 9 ^ (k - 1) * τ * ∑ i, ∑ U with U ∩ R = {i}, fourierCoeff L U ^ 2 := by
        rw [mul_sum]
    _ = 9 ^ (k - 1) * τ * ∑ U with #(U ∩ R) = 1, fourierCoeff L U ^ 2 := by
        congr 1
        have h := expect_levelWeight_one_piecewise L R
        simp only [levelWeight_one, expect_sum_comm, expect_fourierCoeff_piecewise_sq] at h
        exact h
    _ = 9 ^ (k - 1) * τ * ∑ U with #U ≤ k ∧ #(U ∩ R) = 1, fourierCoeff F U ^ 2 := by
        congr 1
        rw [sum_filter, sum_filter]
        refine sum_congr rfl fun U _ => ?_
        simp only [L, fourierCoeff_lowDegreePart]
        by_cases hUk : #U ≤ k <;> by_cases h1 : #(U ∩ R) = 1 <;> simp [hUk, h1]

/-- Under an independent `p`-Bernoulli mask, the probability that a fixed subset `A` hits the mask
in exactly one coordinate is `|A| p (1 - p) ^ (|A| - 1)`. -/
private theorem bernoulliAverage_card_filter_eq_one (A : Finset ι) (p : ℝ) :
    bernoulliAverage p
        (fun sel : ι → Bool => if #(A.filter (fun i => sel i = true)) = 1 then (1 : ℝ) else 0) =
      (#A : ℝ) * p * (1 - p) ^ (#A - 1) := by
  have hpt (sel : ι → Bool) :
      (if #(A.filter (fun i => sel i = true)) = 1 then (1 : ℝ) else 0) =
        ∑ i ∈ A, ∏ j : ι,
          if j ∈ A then (if j = i then (if sel j then 1 else 0) else (if sel j then 0 else 1))
          else 1 := by
    have hprod (i : ι) (hi : i ∈ A) :
        (∏ j : ι, if j ∈ A then
            (if j = i then (if sel j then (1 : ℝ) else 0) else (if sel j then 0 else 1))
          else 1) = if A.filter (fun j => sel j = true) = {i} then 1 else 0 := by
      rw [← prod_filter (p := (· ∈ A)), filter_mem_eq_inter, univ_inter]
      by_cases hEq : A.filter (fun j => sel j = true) = {i}
      · simp only [hEq, ↓reduceIte]
        refine prod_eq_one fun j hj => ?_
        by_cases hji : j = i
        · subst hji
          have hmem : j ∈ A.filter (fun k => sel k = true) := hEq ▸ mem_singleton_self j
          have hsel : sel j = true := (mem_filter.1 hmem).2
          simp [hsel]
        · have hsel : sel j = false := by
            cases hs : sel j
            · rfl
            · exfalso
              have hmem : j ∈ A.filter (fun k => sel k = true) := mem_filter.2 ⟨hj, hs⟩
              rw [hEq, mem_singleton] at hmem
              exact hji hmem
          simp [hji, hsel]
      · rw [ite_eq_right hEq]
        by_cases hsi : sel i = true
        · have hne : ∃ j ∈ A, j ≠ i ∧ sel j = true := by
            by_contra hall
            push Not at hall
            apply hEq
            ext j
            simp only [mem_filter, mem_singleton]
            exact ⟨fun ⟨hjA, hjs⟩ => by_contra fun hji => (hall j hjA hji) hjs,
              fun hji => hji ▸ ⟨hi, hsi⟩⟩
          obtain ⟨j, hjA, hji, hsj⟩ := hne
          refine prod_eq_zero hjA ?_
          simp [hji, hsj]
        · refine prod_eq_zero hi ?_
          simp [hsi]
    rw [sum_congr rfl hprod]
    by_cases h1 : #(A.filter (fun i => sel i = true)) = 1
    · obtain ⟨i, hi⟩ := card_eq_one.1 h1
      have hiA : i ∈ A := (mem_filter.1 (hi ▸ mem_singleton_self i)).1
      simp only [hi, card_singleton, ↓reduceIte, singleton_inj, sum_ite_eq, hiA]
    · rw [ite_eq_right h1]
      symm
      refine sum_eq_zero fun i _ => ?_
      rw [ite_eq_right_iff]
      intro hEq
      exact absurd (by rw [hEq, card_singleton]) h1
  simp only [hpt, bernoulliAverage_sum]
  have hterm (i : ι) (hi : i ∈ A) :
      bernoulliAverage p (fun sel : ι → Bool =>
        ∏ j : ι, if j ∈ A then
            (if j = i then (if sel j then (1 : ℝ) else 0) else (if sel j then 0 else 1))
          else 1) = p * (1 - p) ^ (#A - 1) := by
    rw [bernoulliAverage_prod p (fun j b =>
      if j ∈ A then (if j = i then (if b then (1 : ℝ) else 0) else (if b then 0 else 1)) else 1)]
    have hprod_eq :
        (∏ j : ι,
          ((1 - p) * (if j ∈ A then (if j = i then (if false = true then (1 : ℝ) else 0)
              else (if false = true then 0 else 1)) else 1) +
            p * (if j ∈ A then (if j = i then (if true = true then (1 : ℝ) else 0)
              else (if true = true then 0 else 1)) else 1))) =
          ∏ j : ι, if j ∈ A then (if j = i then p else 1 - p) else 1 := by
      refine prod_congr rfl fun j _ => ?_
      by_cases hjA : j ∈ A
      · by_cases hji : j = i
        · subst hji; simp [hjA]
        · simp [hjA, hji]
      · simp only [hjA, ↓reduceIte, mul_one]; ring
    rw [show (∏ j : ι, ((1 - p) * _ + p * _)) =
        ∏ j : ι, if j ∈ A then (if j = i then p else 1 - p) else 1 from hprod_eq]
    rw [← prod_filter (p := (· ∈ A)), filter_mem_eq_inter, univ_inter]
    rw [← mul_prod_erase A _ hi]
    simp only [↓reduceIte]
    congr 1
    calc ∏ j ∈ A.erase i, (if j = i then p else 1 - p)
        = ∏ _j ∈ A.erase i, (1 - p) :=
          prod_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj)
      _ = (1 - p) ^ #(A.erase i) := prod_const _
      _ = (1 - p) ^ (#A - 1) := by rw [card_erase_of_mem hi]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  ring

/-- Under an independent `p`-Bernoulli mask with `0 ≤ p ≤ 1`, the probability that a fixed subset
`A` hits the mask in at least two coordinates is at most `|A| (|A| - 1) p² / 2`. -/
private theorem bernoulliAverage_two_le_card_filter_le (A : Finset ι) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliAverage p
        (fun sel : ι → Bool => if 2 ≤ #(A.filter (fun i => sel i = true)) then (1 : ℝ) else 0) ≤
      (#A : ℝ) * ((#A : ℝ) - 1) / 2 * p ^ 2 := by
  have hpt (sel : ι → Bool) :
      (if 2 ≤ #(A.filter (fun i => sel i = true)) then (1 : ℝ) else 0) ≤
        (1 / 2 : ℝ) * ∑ i ∈ A, ∑ j ∈ A.erase i,
          ∏ r : ι, if r = i ∨ r = j then (if sel r then (1 : ℝ) else 0) else 1 := by
    set B := A.filter (fun i => sel i = true)
    have hprod (i j : ι) :
        (∏ r : ι, if r = i ∨ r = j then (if sel r then (1 : ℝ) else 0) else 1) =
          if sel i = true ∧ sel j = true then 1 else 0 := by
      by_cases h : sel i = true ∧ sel j = true
      · simp only [h.1, h.2, and_self, ↓reduceIte]
        refine prod_eq_one fun r _ => ?_
        by_cases hr : r = i ∨ r = j
        · rcases hr with rfl | rfl
          · simp [h.1]
          · simp [h.2]
        · simp [hr]
      · rw [ite_eq_right h]
        rw [not_and_or] at h
        rcases h with hi | hj
        · refine prod_eq_zero (mem_univ i) ?_
          simp [hi]
        · refine prod_eq_zero (mem_univ j) ?_
          simp [hj]
    have hsum : (∑ i ∈ A, ∑ j ∈ A.erase i,
        ∏ r : ι, if r = i ∨ r = j then (if sel r then (1 : ℝ) else 0) else 1) =
        (#B : ℝ) * ((#B : ℝ) - 1) := by
      simp only [hprod]
      have hinner (i : ι) (hi : i ∈ A) :
          (∑ j ∈ A.erase i, if sel i = true ∧ sel j = true then (1 : ℝ) else 0) =
            if sel i = true then (#(B.erase i) : ℝ) else 0 := by
        by_cases hsi : sel i = true
        · simp only [hsi, true_and, ↓reduceIte]
          rw [← sum_filter, sum_const, nsmul_one]
          congr 2
          ext j
          simp only [B, mem_filter, mem_erase]
          tauto
        · simp [hsi]
      rw [sum_congr rfl hinner, ← sum_filter]
      have hB : A.filter (fun i => sel i = true) = B := rfl
      rw [hB]
      have hcard (i : ι) (hi : i ∈ B) : (#(B.erase i) : ℝ) = (#B : ℝ) - 1 := by
        rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.2 ⟨i, hi⟩), Nat.cast_one]
      rw [sum_congr rfl hcard, sum_const, nsmul_eq_mul]
    rw [hsum]
    split_ifs with h2
    · have h2r : (2 : ℝ) ≤ #B := by exact_mod_cast h2
      nlinarith
    · have h01 : #B = 0 ∨ #B = 1 := by omega
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]
  have hmono := bernoulliAverage_mono hp0 hp1 hpt
  rw [bernoulliAverage_const_mul, bernoulliAverage_sum] at hmono
  refine hmono.trans_eq ?_
  have hterm (i : ι) (hi : i ∈ A) :
      bernoulliAverage p (fun sel : ι → Bool => ∑ j ∈ A.erase i,
        ∏ r : ι, if r = i ∨ r = j then (if sel r then (1 : ℝ) else 0) else 1) =
        ((#A : ℝ) - 1) * p ^ 2 := by
    rw [bernoulliAverage_sum]
    have hpair (j : ι) (hj : j ∈ A.erase i) :
        bernoulliAverage p (fun sel : ι → Bool =>
          ∏ r : ι, if r = i ∨ r = j then (if sel r then (1 : ℝ) else 0) else 1) = p ^ 2 := by
      have hji : j ≠ i := ne_of_mem_erase hj
      rw [bernoulliAverage_prod p (fun r b =>
        if r = i ∨ r = j then (if b then (1 : ℝ) else 0) else 1)]
      have hprod_eq :
          (∏ r : ι,
            ((1 - p) * (if r = i ∨ r = j then (if false = true then (1 : ℝ) else 0) else 1) +
              p * (if r = i ∨ r = j then (if true = true then (1 : ℝ) else 0) else 1))) =
            ∏ r : ι, if r = i ∨ r = j then p else 1 := by
        refine prod_congr rfl fun r _ => ?_
        by_cases hr : r = i ∨ r = j
        · simp [hr]
        · simp only [hr, ↓reduceIte, mul_one]; ring
      rw [show (∏ r : ι, ((1 - p) * _ + p * _)) =
          ∏ r : ι, if r = i ∨ r = j then p else 1 from hprod_eq]
      rw [← prod_filter (p := fun r => r = i ∨ r = j)]
      have hfilt : (univ.filter fun r : ι => r = i ∨ r = j) = {i, j} := by
        ext r; simp
      rw [hfilt, prod_pair hji.symm, sq]
    rw [sum_congr rfl hpair, sum_const, nsmul_eq_mul, card_erase_of_mem hi,
      Nat.cast_sub (card_pos.2 ⟨i, hi⟩), Nat.cast_one]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  ring

/-- **Low-degree influence bound from the Fourier tail**: if every coordinate outside `J` has
degree-`≤ k` influence at most `τ` on `F = signVal ∘ f` with `256 * 9 ^ (k - 1) * τ ≤ 1 / 8` and
`k ≥ 1`, then the weighted low-degree mass outside `J` is controlled by `O(k)` times the tail mass
outside `J`:
`∑_{S ⊄ J, |S| ≤ k} |S \ J| F̂(S)² ≤ 2 ^ 46 * k * ∑_{S ⊄ J, |S| > k} F̂(S)²`. -/
private theorem bourgain_lowDegree_influence_le_tail (f : (ι → Bool) → Bool) {k : ℕ}
    (hk : 1 ≤ k) {J : Finset ι} {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : 256 * 9 ^ (k - 1) * τ ≤ 1 / 8)
    (hJ : ∀ i ∉ J, influence i (lowDegreePart k (fun x => signVal (f x))) ≤ τ) :
    ∑ U with ¬U ⊆ J ∧ #U ≤ k, (#(U \ J) : ℝ) * fourierCoeff (fun x => signVal (f x)) U ^ 2 ≤
      2 ^ 46 * k *
        ∑ U with ¬U ⊆ J ∧ k < #U, fourierCoeff (fun x => signVal (f x)) U ^ 2 := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set L : (ι → Bool) → ℝ := lowDegreePart k F
  set H : (ι → Bool) → ℝ := fun x => F x - L x
  set γ₁ : ℝ := ∑ U with ¬U ⊆ J ∧ #U ≤ k, (#(U \ J) : ℝ) * fourierCoeff F U ^ 2
  set T : ℝ := ∑ U with ¬U ⊆ J ∧ k < #U, fourierCoeff F U ^ 2
  have hγ0 : 0 ≤ γ₁ := sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  -- Sampling rate `p = 1 / (4 * 2^20 * k)`.
  set p : ℝ := 1 / (4 * 2 ^ 20 * (k : ℝ))
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity)]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  -- For a random mask `sel`, take `R sel = {i ∉ J | sel i = true}`.
  let R : (ι → Bool) → Finset ι := fun sel => univ.filter fun i => i ∉ J ∧ sel i = true
  have hRdisj (sel : ι → Bool) : Disjoint (R sel) J := by
    rw [Finset.disjoint_left]
    intro i hi
    exact (mem_filter.1 hi).2.1
  have hRinter (U : Finset ι) (sel : ι → Bool) :
      U ∩ R sel = (U \ J).filter (fun i => sel i = true) := by
    ext i
    simp only [R, mem_inter, mem_filter, mem_univ, true_and, mem_sdiff]
    tauto
  -- Step 1: For fixed `sel`, average the pointwise Boolean inequality over `z`.
  have hfixed (sel : ι → Bool) :
      ∑ U with #(U ∩ R sel) = 1, fourierCoeff F U ^ 2 ≤
        2 ^ 20 * ∑ U with 2 ≤ #(U ∩ R sel), fourierCoeff F U ^ 2 +
          256 * 9 ^ (k - 1) * τ * ∑ U with #U ≤ k ∧ #(U ∩ R sel) = 1, fourierCoeff F U ^ 2 +
          16 * ∑ U with k < #U ∧ #(U ∩ R sel) = 1, fourierCoeff F U ^ 2 := by
    have hpt (z : ι → Bool) :=
      levelWeight_one_signVal_le_pointwise (fun x => f ((R sel).piecewise x z))
        (fun x => L ((R sel).piecewise x z)) (fun x => H ((R sel).piecewise x z))
        (fun x => by simp only [H]; ring)
    have hexp := expect_le_expect (s := (univ : Finset (ι → Bool))) fun z _ => hpt z
    rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, ← mul_expect] at hexp
    have hLHS : 𝔼 z, levelWeight 1 (fun x => F ((R sel).piecewise x z)) =
        ∑ U with #(U ∩ R sel) = 1, fourierCoeff F U ^ 2 :=
      expect_levelWeight_one_piecewise F (R sel)
    have hT1 : 𝔼 z, fourierTailWeight 1 (fun x => F ((R sel).piecewise x z)) =
        ∑ U with 2 ≤ #(U ∩ R sel), fourierCoeff F U ^ 2 := by
      have h1 : ∀ z, fourierTailWeight 1 (fun x => F ((R sel).piecewise x z)) =
          ∑ S with 2 ≤ #S, fourierCoeff (fun x => F ((R sel).piecewise x z)) S ^ 2 := fun z =>
        sum_congr (filter_congr fun _ _ => Nat.succ_le_iff.symm) fun _ _ => rfl
      simp only [h1]
      exact expect_sum_fourierCoeff_piecewise_sq F (R sel) 2
    have hL4 := expect_sum_fourierCoeff_lowDegree_piecewise_pow_four_le F hk (hRdisj sel) hτ0 hJ
    have hH2 : 𝔼 z, ∑ i, fourierCoeff (fun x => H ((R sel).piecewise x z)) {i} ^ 2 =
        ∑ U with k < #U ∧ #(U ∩ R sel) = 1, fourierCoeff F U ^ 2 := by
      have h := expect_levelWeight_one_piecewise H (R sel)
      simp only [levelWeight_one] at h
      rw [h, sum_filter, sum_filter]
      refine sum_congr rfl fun U _ => ?_
      have hfc : fourierCoeff H U = if k < #U then fourierCoeff F U else 0 := by
        simp only [H, L, fourierCoeff_sub, fourierCoeff_lowDegreePart]
        by_cases hUk : #U ≤ k
        · simp [hUk, not_lt.2 hUk]
        · simp [hUk, lt_of_not_ge hUk]
      rw [hfc]
      by_cases hUk : k < #U <;> by_cases h1 : #(U ∩ R sel) = 1 <;> simp [hUk, h1]
    dsimp only [F] at hLHS hT1
    linarith
  -- Step 2: Take the `p`-Bernoulli average over `sel`.
  have havg := bernoulliAverage_mono hp0.le hp1 hfixed
  rw [bernoulliAverage_add, bernoulliAverage_add, bernoulliAverage_const_mul,
    bernoulliAverage_const_mul, bernoulliAverage_const_mul] at havg
  -- Lower bound on the LHS average.
  have hLHS_lb : p / 2 * γ₁ ≤
      bernoulliAverage p (fun sel => ∑ U with #(U ∩ R sel) = 1, fourierCoeff F U ^ 2) := by
    have hrew : bernoulliAverage p (fun sel => ∑ U with #(U ∩ R sel) = 1, fourierCoeff F U ^ 2) =
        ∑ U, ((#(U \ J) : ℝ) * p * (1 - p) ^ (#(U \ J) - 1)) * fourierCoeff F U ^ 2 := by
      simp only [sum_filter, bernoulliAverage_sum]
      refine sum_congr rfl fun U _ => ?_
      have hfactor (sel : ι → Bool) :
          (if #(U ∩ R sel) = 1 then fourierCoeff F U ^ 2 else 0) =
            fourierCoeff F U ^ 2 *
              (if #((U \ J).filter (fun i => sel i = true)) = 1 then (1 : ℝ) else 0) := by
        rw [hRinter]; split_ifs <;> ring
      simp only [hfactor, bernoulliAverage_const_mul, bernoulliAverage_card_filter_eq_one]
      ring
    rw [hrew]
    calc p / 2 * γ₁
        = ∑ U with ¬U ⊆ J ∧ #U ≤ k, (p / 2 * (#(U \ J) : ℝ)) * fourierCoeff F U ^ 2 := by
          simp only [γ₁, mul_sum, mul_assoc]
      _ ≤ ∑ U with ¬U ⊆ J ∧ #U ≤ k,
            ((#(U \ J) : ℝ) * p * (1 - p) ^ (#(U \ J) - 1)) * fourierCoeff F U ^ 2 := by
          refine sum_le_sum fun U hU => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hUk : #U ≤ k := (mem_filter.1 hU).2.2
          have hm : #(U \ J) ≤ k := (card_le_card sdiff_subset).trans hUk
          have hbern : 1 - (#(U \ J) - 1 : ℕ) * p ≤ (1 - p) ^ (#(U \ J) - 1) := by
            have h1 := one_add_mul_le_pow (a := -p) (by linarith) (#(U \ J) - 1)
            rw [show 1 - p = 1 + -p by ring]
            linarith
          have hkp : ((#(U \ J) - 1 : ℕ) : ℝ) * p ≤ 1 / 2 := by
            have hle : ((#(U \ J) - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le _ 1).trans hm
            have hkp' : (k : ℝ) * p ≤ 1 / 2 := by
              dsimp only [p]
              have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
              field_simp
              norm_num
            nlinarith
          have hhalf : (1 / 2 : ℝ) ≤ (1 - p) ^ (#(U \ J) - 1) := by linarith
          have hm0 : (0 : ℝ) ≤ #(U \ J) := Nat.cast_nonneg _
          have hmp : 0 ≤ (#(U \ J) : ℝ) * p := mul_nonneg hm0 hp0.le
          nlinarith
      _ ≤ ∑ U, ((#(U \ J) : ℝ) * p * (1 - p) ^ (#(U \ J) - 1)) * fourierCoeff F U ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp0.le)
              (pow_nonneg (by linarith) _)) (sq_nonneg _)
  -- Upper bound on Term 1 (`#(U ∩ R sel) ≥ 2`).
  have hT1_ub :
      bernoulliAverage p (fun sel => ∑ U with 2 ≤ #(U ∩ R sel), fourierCoeff F U ^ 2) ≤
        k * p ^ 2 / 2 * γ₁ + T := by
    have hrew : bernoulliAverage p (fun sel => ∑ U with 2 ≤ #(U ∩ R sel), fourierCoeff F U ^ 2) =
        ∑ U, fourierCoeff F U ^ 2 * bernoulliAverage p (fun sel =>
          if 2 ≤ #((U \ J).filter (fun i => sel i = true)) then (1 : ℝ) else 0) := by
      simp only [sum_filter, bernoulliAverage_sum]
      refine sum_congr rfl fun U _ => ?_
      have hfactor (sel : ι → Bool) :
          (if 2 ≤ #(U ∩ R sel) then fourierCoeff F U ^ 2 else 0) =
            fourierCoeff F U ^ 2 *
              (if 2 ≤ #((U \ J).filter (fun i => sel i = true)) then (1 : ℝ) else 0) := by
        rw [hRinter]; split_ifs <;> ring
      simp only [hfactor, bernoulliAverage_const_mul]
    rw [hrew]
    have hterm (U : Finset ι) :
        fourierCoeff F U ^ 2 * bernoulliAverage p (fun sel =>
          if 2 ≤ #((U \ J).filter (fun i => sel i = true)) then (1 : ℝ) else 0) ≤
          (if ¬U ⊆ J ∧ #U ≤ k then (k * p ^ 2 / 2) * ((#(U \ J) : ℝ) * fourierCoeff F U ^ 2)
            else 0) +
          (if ¬U ⊆ J ∧ k < #U then fourierCoeff F U ^ 2 else 0) := by
      by_cases hUJ : U ⊆ J
      · have hempty : U \ J = ∅ := sdiff_eq_empty_iff_subset.2 hUJ
        simp only [hempty, filter_empty, card_empty, show ¬(2 ≤ 0) by decide, ↓reduceIte,
          bernoulliAverage_const, mul_zero, hUJ, not_true_eq_false, false_and, add_zero, le_refl]
      · by_cases hUk : #U ≤ k
        · simp only [hUJ, not_false_eq_true, hUk, and_self, ↓reduceIte, not_lt.2 hUk, and_false,
            add_zero]
          have hub := bernoulliAverage_two_le_card_filter_le (U \ J) hp0.le hp1
          have hm : (#(U \ J) : ℝ) ≤ k := by exact_mod_cast (card_le_card sdiff_subset).trans hUk
          have hcoeff : (#(U \ J) : ℝ) * ((#(U \ J) : ℝ) - 1) / 2 * p ^ 2 ≤
              k * p ^ 2 / 2 * (#(U \ J) : ℝ) := by
            have hm0 : (0 : ℝ) ≤ #(U \ J) := Nat.cast_nonneg _
            have h1 : (#(U \ J) : ℝ) * ((#(U \ J) : ℝ) - 1) / 2 ≤
                (k : ℝ) * (#(U \ J) : ℝ) / 2 := by nlinarith
            have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg p)
            linarith
          have h1 := mul_le_mul_of_nonneg_left (hub.trans hcoeff) (sq_nonneg (fourierCoeff F U))
          linarith
        · have hgt : k < #U := lt_of_not_ge hUk
          simp only [hUJ, not_false_eq_true, hUk, and_false, ↓reduceIte, hgt, and_self, zero_add]
          have hle1 : bernoulliAverage p (fun sel =>
              if 2 ≤ #((U \ J).filter (fun i => sel i = true)) then (1 : ℝ) else 0) ≤ 1 := by
            simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1
              (g := fun _ => (1 : ℝ)) fun sel => by split_ifs <;> norm_num
          nlinarith [sq_nonneg (fourierCoeff F U)]
    calc ∑ U, fourierCoeff F U ^ 2 * bernoulliAverage p (fun sel =>
            if 2 ≤ #((U \ J).filter (fun i => sel i = true)) then (1 : ℝ) else 0)
        ≤ ∑ U, ((if ¬U ⊆ J ∧ #U ≤ k then (k * p ^ 2 / 2) * ((#(U \ J) : ℝ) * fourierCoeff F U ^ 2)
            else 0) + (if ¬U ⊆ J ∧ k < #U then fourierCoeff F U ^ 2 else 0)) :=
          sum_le_sum fun U _ => hterm U
      _ = k * p ^ 2 / 2 * γ₁ + T := by
          rw [sum_add_distrib, ← sum_filter, ← sum_filter, ← mul_sum]
  -- Upper bound on Term 2 (`#U ≤ k ∧ #(U ∩ R sel) = 1`).
  have hT2_ub :
      bernoulliAverage p (fun sel => ∑ U with #U ≤ k ∧ #(U ∩ R sel) = 1, fourierCoeff F U ^ 2) ≤
        p * γ₁ := by
    have hrew :
        bernoulliAverage p
          (fun sel => ∑ U with #U ≤ k ∧ #(U ∩ R sel) = 1, fourierCoeff F U ^ 2) =
          ∑ U with #U ≤ k,
            ((#(U \ J) : ℝ) * p * (1 - p) ^ (#(U \ J) - 1)) * fourierCoeff F U ^ 2 := by
      simp only [sum_filter, bernoulliAverage_sum]
      refine sum_congr rfl fun U _ => ?_
      by_cases hUk : #U ≤ k
      · simp only [hUk, true_and, ↓reduceIte]
        have hfactor (sel : ι → Bool) :
            (if #(U ∩ R sel) = 1 then fourierCoeff F U ^ 2 else 0) =
              fourierCoeff F U ^ 2 *
                (if #((U \ J).filter (fun i => sel i = true)) = 1 then (1 : ℝ) else 0) := by
          rw [hRinter]; split_ifs <;> ring
        simp only [hfactor, bernoulliAverage_const_mul, bernoulliAverage_card_filter_eq_one]
        ring
      · simp only [hUk, false_and, ↓reduceIte, bernoulliAverage_const]
    rw [hrew, show p * γ₁ = ∑ U with ¬U ⊆ J ∧ #U ≤ k, (p * (#(U \ J) : ℝ)) * fourierCoeff F U ^ 2
        by simp only [γ₁, mul_sum, mul_assoc]]
    rw [sum_filter, sum_filter]
    refine sum_le_sum fun U _ => ?_
    by_cases hUk : #U ≤ k
    · by_cases hUJ : U ⊆ J
      · have hempty : U \ J = ∅ := sdiff_eq_empty_iff_subset.2 hUJ
        simp [hUk, hUJ, hempty]
      · simp only [hUk, hUJ, not_false_eq_true, and_self, ↓reduceIte]
        have hpow : (1 - p) ^ (#(U \ J) - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hm0 : (0 : ℝ) ≤ #(U \ J) := Nat.cast_nonneg _
        have hmp : 0 ≤ (#(U \ J) : ℝ) * p := mul_nonneg hm0 hp0.le
        have hle : (#(U \ J) : ℝ) * p * (1 - p) ^ (#(U \ J) - 1) ≤ p * (#(U \ J) : ℝ) := by
          nlinarith
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    · simp [hUk]
  -- Upper bound on Term 3 (`k < #U ∧ #(U ∩ R sel) = 1`).
  have hT3_ub :
      bernoulliAverage p (fun sel => ∑ U with k < #U ∧ #(U ∩ R sel) = 1, fourierCoeff F U ^ 2) ≤
        T := by
    have hpt (sel : ι → Bool) :
        ∑ U with k < #U ∧ #(U ∩ R sel) = 1, fourierCoeff F U ^ 2 ≤ T := by
      refine sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun _ _ _ => sq_nonneg _
      obtain ⟨hUk, h1⟩ := (mem_filter.1 hU).2
      have hnot : ¬U ⊆ J := fun hsub => by
        have h0 : U ∩ R sel = ∅ := by
          rw [hRinter, sdiff_eq_empty_iff_subset.2 hsub, filter_empty]
        rw [h0, card_empty] at h1
        omega
      exact mem_filter.2 ⟨mem_univ U, hnot, hUk⟩
    simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1 hpt
  -- Step 3: Combine all bounds and solve for `γ₁`.
  have hcomb : p / 2 * γ₁ ≤
      2 ^ 20 * (k * p ^ 2 / 2 * γ₁ + T) + 256 * 9 ^ (k - 1) * τ * (p * γ₁) + 16 * T := by
    have h1 := mul_le_mul_of_nonneg_left hT1_ub (by positivity : (0 : ℝ) ≤ 2 ^ 20)
    have h2 := mul_le_mul_of_nonneg_left hT2_ub (by positivity : (0 : ℝ) ≤ 256 * 9 ^ (k - 1) * τ)
    have h3 := mul_le_mul_of_nonneg_left hT3_ub (by norm_num : (0 : ℝ) ≤ 16)
    linarith
  have hcoeff1 : (2 ^ 20 : ℝ) * (k * p ^ 2 / 2) = p / 8 := by
    dsimp only [p]
    have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
    field_simp
    ring
  have hcoeff2 : 256 * 9 ^ (k - 1) * τ * (p * γ₁) ≤ p / 8 * γ₁ := by
    nlinarith [mul_nonneg hp0.le hγ0]
  have hquarter : p / 4 * γ₁ ≤ (2 ^ 20 + 16) * T := by
    rw [mul_add, ← mul_assoc, hcoeff1] at hcomb
    linarith
  have hsolve : γ₁ ≤ (4 / p) * ((2 ^ 20 + 16) * T) := by
    have := mul_le_mul_of_nonneg_left hquarter
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hp0.le)
    have hcancel : 4 / p * (p / 4 * γ₁) = γ₁ := by
      have hpne : p ≠ 0 := hp0.ne'
      field_simp
    rwa [hcancel] at this
  have hconst : (4 / p) * (2 ^ 20 + 16) ≤ 2 ^ 46 * (k : ℝ) := by
    have h4p : 4 / p = 16 * 2 ^ 20 * (k : ℝ) := by
      dsimp only [p]
      have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
      field_simp
      ring
    rw [h4p]
    nlinarith
  calc γ₁ ≤ (4 / p) * ((2 ^ 20 + 16) * T) := hsolve
    _ = ((4 / p) * (2 ^ 20 + 16)) * T := by ring
    _ ≤ (2 ^ 46 * (k : ℝ)) * T := mul_le_mul_of_nonneg_right hconst hT0

/-! ### Bourgain's sharp Fourier tail and junta bounds -/

/-- Subadditivity of square root on two nonnegative reals. -/
private theorem sqrt_add_le_sqrt_add_sqrt {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    √(u + v) ≤ √u + √v := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [Real.sq_sqrt (add_nonneg hu hv), add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]

/-- Subadditivity of square root over a finite sum of nonnegative reals. -/
private theorem sqrt_sum_le_sum_sqrt {α : Type*} (s : Finset α) (c : α → ℝ)
    (hc : ∀ a ∈ s, 0 ≤ c a) : √(∑ a ∈ s, c a) ≤ ∑ a ∈ s, √(c a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hca : 0 ≤ c a := hc a (mem_insert_self a s)
    have hcs : ∀ b ∈ s, 0 ≤ c b := fun b hb => hc b (mem_insert_of_mem hb)
    exact (sqrt_add_le_sqrt_add_sqrt hca (sum_nonneg hcs)).trans (add_le_add le_rfl (ih hcs))

/-- Resampling the coordinates outside `J` of a uniform string preserves the uniform average. -/
private theorem expect_expect_piecewise (J : Finset ι) (φ : (ι → Bool) → ℝ) :
    𝔼 z, 𝔼 x, φ (J.piecewise z x) = 𝔼 w, φ w := by
  let σ : (ι → Bool) × (ι → Bool) → (ι → Bool) × (ι → Bool) :=
    fun p => (J.piecewise p.1 p.2, J.piecewise p.2 p.1)
  have hinv : Function.Involutive σ := by
    rintro ⟨z, x⟩
    ext i
    · dsimp only [σ]; by_cases hi : i ∈ J <;> simp [hi]
    · dsimp only [σ]; by_cases hi : i ∈ J <;> simp [hi]
  calc 𝔼 z, 𝔼 x, φ (J.piecewise z x)
      = 𝔼 p : (ι → Bool) × (ι → Bool), φ (σ p).1 :=
        (Fintype.expect_prod_type (fun p : (ι → Bool) × (ι → Bool) => φ (σ p).1)).symm
    _ = 𝔼 p : (ι → Bool) × (ι → Bool), φ p.1 :=
        Fintype.expect_equiv hinv.toPerm _ _ fun _ => rfl
    _ = 𝔼 w, φ w := Fintype.expect_comp_fst φ

/-- The `1`-Lipschitz unit clamping map `t ↦ max 0 (min 1 (t + 1 / 2))`, sending `(-∞, -1/2]`
to `0`, `[1/2, ∞)` to `1`, and `[-1/2, 1/2]` affinely onto `[0, 1]`. -/
private noncomputable def clampUnit (t : ℝ) : ℝ := max 0 (min 1 (t + 1 / 2))

private theorem clampUnit_mem_Icc (t : ℝ) : 0 ≤ clampUnit t ∧ clampUnit t ≤ 1 := by
  simp only [clampUnit]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem abs_clampUnit_sub_le (a b : ℝ) : |clampUnit a - clampUnit b| ≤ |a - b| := by
  simp only [clampUnit]
  rw [abs_le]
  constructor
  · have h1 : min 1 (b + 1 / 2) - min 1 (a + 1 / 2) ≤ |a - b| := by
      rcases le_total (a + 1 / 2) 1 with ha | ha <;> rcases le_total (b + 1 / 2) 1 with hb | hb
      · rw [min_eq_right ha, min_eq_right hb]
        linarith [neg_abs_le (a - b)]
      · rw [min_eq_right ha, min_eq_left hb]
        linarith [neg_abs_le (a - b)]
      · rw [min_eq_left ha, min_eq_right hb]
        linarith [abs_nonneg (a - b)]
      · rw [min_eq_left ha, min_eq_left hb, sub_self]
        exact abs_nonneg _
    rcases le_total (min 1 (a + 1 / 2)) 0 with ha | ha <;>
      rcases le_total (min 1 (b + 1 / 2)) 0 with hb | hb
    · rw [max_eq_left ha, max_eq_left hb, sub_self]; linarith [abs_nonneg (a - b)]
    · rw [max_eq_left ha, max_eq_right hb]; linarith
    · rw [max_eq_right ha, max_eq_left hb]; linarith [abs_nonneg (a - b)]
    · rw [max_eq_right ha, max_eq_right hb]; linarith
  · have h2 : min 1 (a + 1 / 2) - min 1 (b + 1 / 2) ≤ |a - b| := by
      rcases le_total (a + 1 / 2) 1 with ha | ha <;> rcases le_total (b + 1 / 2) 1 with hb | hb
      · rw [min_eq_right ha, min_eq_right hb]
        linarith [le_abs_self (a - b)]
      · rw [min_eq_right ha, min_eq_left hb]
        linarith [abs_nonneg (a - b)]
      · rw [min_eq_left ha, min_eq_right hb]
        linarith [le_abs_self (a - b)]
      · rw [min_eq_left ha, min_eq_left hb, sub_self]
        exact abs_nonneg _
    rcases le_total (min 1 (a + 1 / 2)) 0 with ha | ha <;>
      rcases le_total (min 1 (b + 1 / 2)) 0 with hb | hb
    · rw [max_eq_left ha, max_eq_left hb, sub_self]; exact abs_nonneg _
    · rw [max_eq_left ha, max_eq_right hb]; linarith [abs_nonneg (a - b)]
    · rw [max_eq_right ha, max_eq_left hb]; linarith
    · rw [max_eq_right ha, max_eq_right hb]; linarith

private theorem abs_two_mul_clampUnit_sub_one_sub_le {t s : ℝ} (hs : s ^ 2 = 1) :
    |2 * clampUnit t - 1 - s| ≤ 8 * (t - s) ^ 2 := by
  have hIcc := clampUnit_mem_Icc t
  rcases sq_eq_one_iff.1 hs with rfl | rfl
  · rcases le_or_gt (1 / 2 : ℝ) t with ht | ht
    · have hc : clampUnit t = 1 := by
        simp only [clampUnit, min_eq_left (by linarith : (1 : ℝ) ≤ t + 1 / 2),
          max_eq_right zero_le_one]
      rw [hc]
      norm_num
      positivity
    · have hbound : |2 * clampUnit t - 1 - 1| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
  · rcases le_or_gt t (-1 / 2 : ℝ) with ht | ht
    · have hc : clampUnit t = 0 := by
        simp only [clampUnit, min_eq_right (by linarith : t + 1 / 2 ≤ 1),
          max_eq_left (by linarith : t + 1 / 2 ≤ 0)]
      rw [hc]
      norm_num
      positivity
    · have hbound : |2 * clampUnit t - 1 - (-1)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith

private theorem clampUnit_mul_one_sub_le {t s : ℝ} (hs : s ^ 2 = 1) :
    clampUnit t * (1 - clampUnit t) ≤ (t - s) ^ 2 := by
  have h4 : clampUnit t * (1 - clampUnit t) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (clampUnit t - 1 / 2)]
  rcases le_or_gt (1 / 2 : ℝ) t with ht1 | ht1
  · have hc : clampUnit t = 1 := by
      simp only [clampUnit, min_eq_left (by linarith : (1 : ℝ) ≤ t + 1 / 2),
        max_eq_right zero_le_one]
    rw [hc]; norm_num; positivity
  · rcases le_or_gt t (-1 / 2 : ℝ) with ht2 | ht2
    · have hc : clampUnit t = 0 := by
        simp only [clampUnit, min_eq_right (by linarith : t + 1 / 2 ≤ 1),
          max_eq_left (by linarith : t + 1 / 2 ≤ 0)]
      rw [hc]; norm_num; positivity
    · rcases sq_eq_one_iff.1 hs with rfl | rfl <;> nlinarith

private theorem ite_abs_le_three_quarters_le {t s : ℝ} (hs : s ^ 2 = 1) :
    (if |t| ≤ 3 / 4 then (1 : ℝ) else 0) ≤ 16 * (t - s) ^ 2 := by
  split_ifs with ht
  · rcases abs_le.1 ht with ⟨h1, h2⟩
    rcases sq_eq_one_iff.1 hs with rfl | rfl <;> nlinarith
  · positivity

private theorem clampUnit_eq_of_abs_gt_three_quarters {a b : ℝ} (ha : 3 / 4 < |a|)
    (hab : |a - b| ≤ 1 / 4) : clampUnit a = clampUnit b := by
  have hdiff := abs_le.1 hab
  rcases lt_or_ge a 0 with hneg | hnonneg
  · rw [abs_of_neg hneg] at ha
    have ha' : a + 1 / 2 ≤ 0 := by linarith
    have hb' : b + 1 / 2 ≤ 0 := by linarith
    simp only [clampUnit, min_eq_right (by linarith : a + 1 / 2 ≤ 1), max_eq_left ha',
      min_eq_right (by linarith : b + 1 / 2 ≤ 1), max_eq_left hb']
  · rw [abs_of_nonneg hnonneg] at ha
    have ha' : 1 ≤ a + 1 / 2 := by linarith
    have hb' : 1 ≤ b + 1 / 2 := by linarith
    simp only [clampUnit, min_eq_left ha', max_eq_right zero_le_one, min_eq_left hb']

/-- **Sharp Fourier weight bound outside low-influence coordinates**: if `k ≥ 1` and every
coordinate outside `J` has degree-`≤ k` influence at most `τ` on `F = signVal ∘ f` with
`2 ^ 57 * k * 9 ^ k * τ ≤ 1`, then the total Fourier weight outside `J` is bounded by
`2 ^ 27 * √k` times the tail weight outside `J` above degree `k`. -/
theorem bourgain_sum_not_subset_le_sqrt_mul_tail (f : (ι → Bool) → Bool) {k : ℕ} (hk : 1 ≤ k)
    {J : Finset ι} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : 2 ^ 57 * (k : ℝ) * 9 ^ k * τ ≤ 1)
    (hJ : ∀ i ∉ J, influence i (lowDegreePart k (fun x => signVal (f x))) ≤ τ) :
    ∑ U with ¬U ⊆ J, fourierCoeff (fun x => signVal (f x)) U ^ 2 ≤
      2 ^ 27 * √k *
        ∑ U with ¬U ⊆ J ∧ k < #U, fourierCoeff (fun x => signVal (f x)) U ^ 2 := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set L : (ι → Bool) → ℝ := lowDegreePart k F
  set γ₁ : ℝ := ∑ U with ¬U ⊆ J ∧ #U ≤ k, (#(U \ J) : ℝ) * fourierCoeff F U ^ 2
  set T : ℝ := ∑ U with ¬U ⊆ J ∧ k < #U, fourierCoeff F U ^ 2
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsqrt_k1 : (1 : ℝ) ≤ √k := Real.one_le_sqrt.2 hk1
  have h9k : (9 : ℝ) ^ (k - 1) ≤ 9 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
  have hτ_small : 256 * 9 ^ (k - 1) * τ ≤ 1 / 8 := by
    have h1 : 256 * 9 ^ (k - 1) * τ ≤ 256 * 9 ^ k * τ := by gcongr
    have h2 : 256 * 9 ^ k * τ ≤ 2 ^ 57 * (k : ℝ) * 9 ^ k * τ / (2 ^ 49 : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have h90 : (0 : ℝ) ≤ 9 ^ k * τ := by positivity
      nlinarith
    linarith
  have hγ₁_le : γ₁ ≤ 2 ^ 46 * (k : ℝ) * T :=
    bourgain_lowDegree_influence_le_tail f hk hτ0 hτ_small hJ
  -- Truncation `gTilde` keeping `U ⊆ J ∨ #U ≤ k`, so `‖gTilde - F‖₂² = T`
  -- and `D_i gTilde = D_i L` for `i ∉ J`.
  set gTilde : (ι → Bool) → ℝ :=
    fun w => ∑ U with U ⊆ J ∨ #U ≤ k, fourierCoeff F U * chi ℝ U w
  have hgTilde_fc (U : Finset ι) :
      fourierCoeff gTilde U = if U ⊆ J ∨ #U ≤ k then fourierCoeff F U else 0 := by
    have hrew : gTilde = fun w =>
        ∑ S, (if S ⊆ J ∨ #S ≤ k then fourierCoeff F S else 0) * chi ℝ S w := by
      funext w
      simp only [gTilde, sum_filter, ite_mul, zero_mul]
    rw [hrew, fourierCoeff_sum_mul_chi]
  have hdist : 𝔼 w, (gTilde w - F w) ^ 2 = T := by
    dsimp only [T]
    rw [expect_sq_eq_sum_fourierCoeff_sq, sum_filter]
    refine sum_congr rfl fun U _ => ?_
    rw [fourierCoeff_sub, hgTilde_fc]
    by_cases hUJ : U ⊆ J
    · simp [hUJ]
    · by_cases hUk : #U ≤ k
      · simp [hUJ, hUk, not_lt.2 hUk]
      · simp [hUJ, hUk, lt_of_not_ge hUk]
  have hderiv_gTilde {i : ι} (hi : i ∉ J) : derivative i gTilde = derivative i L := by
    refine fourierCoeff_injective (funext fun S => ?_)
    rw [fourierCoeff_derivative, fourierCoeff_derivative]
    split_ifs with hiS
    · rfl
    · rw [hgTilde_fc, fourierCoeff_lowDegreePart]
      have hnotSub : ¬insert i S ⊆ J := fun hsub => hi (hsub (mem_insert_self i S))
      simp [hnotSub]
  -- For each fiber `z` on `J`, define `F_z`, `gTilde_z`, and `h_z = clampUnit ∘ gTilde_z`.
  let Fz : (ι → Bool) → (ι → Bool) → ℝ := fun z x => F (J.piecewise z x)
  let gz : (ι → Bool) → (ι → Bool) → ℝ := fun z x => gTilde (J.piecewise z x)
  let hz : (ι → Bool) → (ι → Bool) → ℝ := fun z x => clampUnit (gz z x)
  have hFsq (w : ι → Bool) : F w ^ 2 = 1 := by simp only [F, sq, signVal_mul_self]
  have hdg_in {i : ι} (hi : i ∈ J) (z x : ι → Bool) : derivative i (gz z) x = 0 := by
    simp only [derivative, gz]
    have h1 : J.piecewise z (Function.update x i false) = J.piecewise z x := by
      ext j; by_cases hj : j ∈ J
      · simp [hj]
      · simp [hj, ne_of_mem_of_not_mem hi hj |>.symm]
    have h2 : J.piecewise z (Function.update x i true) = J.piecewise z x := by
      ext j; by_cases hj : j ∈ J
      · simp [hj]
      · simp [hj, ne_of_mem_of_not_mem hi hj |>.symm]
    rw [h1, h2, sub_self, zero_div]
  have hdh_in {i : ι} (hi : i ∈ J) (z x : ι → Bool) : derivative i (hz z) x = 0 := by
    simp only [derivative, hz, gz]
    have h1 : J.piecewise z (Function.update x i false) = J.piecewise z x := by
      ext j; by_cases hj : j ∈ J
      · simp [hj]
      · simp [hj, (ne_of_mem_of_not_mem hi hj).symm]
    have h2 : J.piecewise z (Function.update x i true) = J.piecewise z x := by
      ext j; by_cases hj : j ∈ J
      · simp [hj]
      · simp [hj, (ne_of_mem_of_not_mem hi hj).symm]
    rw [h1, h2, sub_self, zero_div]
  have hdg_out {i : ι} (hi : i ∉ J) (z x : ι → Bool) :
      derivative i (gz z) x = derivative i L (J.piecewise z x) := by
    rw [← hderiv_gTilde hi]
    simp only [derivative, gz]
    have hu (b : Bool) :
        J.piecewise z (Function.update x i b) = Function.update (J.piecewise z x) i b := by
      ext j
      by_cases hj : j ∈ J
      · have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
        simp [hj, hji]
      · by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [hj, hji]
    rw [hu false, hu true]
  -- Pointwise bound on `√(∑ i, derivative i (hz z) x ^ 2)`.
  have hgrad_pt (z x : ι → Bool) :
      √(∑ i, derivative i (hz z) x ^ 2) ≤
        (if |gTilde (J.piecewise z x)| ≤ 3 / 4 then (1 : ℝ) else 0) *
            √(∑ i with i ∉ J, derivative i L (J.piecewise z x) ^ 2) +
          (1 / 2) * ∑ i with i ∉ J,
            (if 1 / 8 < |derivative i L (J.piecewise z x)| then (1 : ℝ) else 0) := by
    have hterm (i : ι) :
        derivative i (hz z) x ^ 2 ≤
          (if i ∉ J ∧ |gTilde (J.piecewise z x)| ≤ 3 / 4 then derivative i L (J.piecewise z x) ^ 2
            else 0) +
          (if i ∉ J ∧ 1 / 8 < |derivative i L (J.piecewise z x)| then (1 / 4 : ℝ) else 0) := by
      by_cases hiJ : i ∈ J
      · rw [hdh_in hiJ, zero_pow two_ne_zero]
        simp [hiJ]
      · have hdg : derivative i (gz z) x = derivative i L (J.piecewise z x) := hdg_out hiJ z x
        have hlip : |derivative i (hz z) x| ≤ |derivative i (gz z) x| := by
          have h2 : (0 : ℝ) < 2 := by norm_num
          simp only [derivative, hz, abs_div, abs_of_pos h2]
          exact div_le_div_of_nonneg_right (abs_clampUnit_sub_le _ _) h2.le
        have hhalf : |derivative i (hz z) x| ≤ 1 / 2 := by
          have h2 : (0 : ℝ) < 2 := by norm_num
          simp only [derivative, hz, abs_div, abs_of_pos h2]
          have h0 := clampUnit_mem_Icc (gz z (Function.update x i false))
          have h1 := clampUnit_mem_Icc (gz z (Function.update x i true))
          rw [div_le_div_iff_of_pos_right h2, abs_le]
          constructor <;> linarith
        by_cases hB : |gTilde (J.piecewise z x)| ≤ 3 / 4
        · simp only [hiJ, not_false_eq_true, hB, and_self, true_and, ↓reduceIte]
          have hsq : derivative i (hz z) x ^ 2 ≤ derivative i L (J.piecewise z x) ^ 2 := by
            rw [← sq_abs, ← sq_abs (derivative i L _), ← hdg]
            exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
          have hnn : 0 ≤ (if 1 / 8 < |derivative i L (J.piecewise z x)| then
              (1 / 4 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
        · by_cases hbig : 1 / 8 < |derivative i L (J.piecewise z x)|
          · simp only [hiJ, not_false_eq_true, hB, and_false, ↓reduceIte, hbig, and_self, zero_add]
            have hsq : derivative i (hz z) x ^ 2 ≤ (1 / 2) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hhalf 2
            linarith
          · -- Outside `B` and small derivative: `hz z` is constant across the flip of `i`.
            have ha : 3 / 4 < |gz z x| := not_le.1 hB
            have hdle : |derivative i (gz z) x| ≤ 1 / 8 := by
              rw [hdg]; exact not_lt.1 hbig
            have hdiff : |gz z (Function.update x i false) - gz z (Function.update x i true)| ≤
                1 / 4 := by
              have h2 : (0 : ℝ) < 2 := by norm_num
              simp only [derivative, abs_div, abs_of_pos h2] at hdle
              linarith
            have hceq : clampUnit (gz z (Function.update x i false)) =
                clampUnit (gz z (Function.update x i true)) := by
              cases hx : x i
              · have hx0 : Function.update x i false = x := by
                  ext j; by_cases hji : j = i
                  · subst hji; simp [hx]
                  · simp [hji]
                rw [hx0] at hdiff ⊢
                exact clampUnit_eq_of_abs_gt_three_quarters ha hdiff
              · have hx1 : Function.update x i true = x := by
                  ext j; by_cases hji : j = i
                  · subst hji; simp [hx]
                  · simp [hji]
                rw [hx1] at hdiff ⊢
                rw [abs_sub_comm] at hdiff
                exact (clampUnit_eq_of_abs_gt_three_quarters ha hdiff).symm
            have hdh0 : derivative i (hz z) x = 0 := by
              simp only [derivative, hz, hceq, sub_self, zero_div]
            rw [hdh0, zero_pow two_ne_zero]
            simp only [hiJ, not_false_eq_true, hB, hbig, and_false, ↓reduceIte, add_zero, le_refl]
    have hsum := sum_le_sum fun i (_ : i ∈ univ) => hterm i
    rw [sum_add_distrib] at hsum
    have h1 : ∑ i, (if i ∉ J ∧ |gTilde (J.piecewise z x)| ≤ 3 / 4 then
        derivative i L (J.piecewise z x) ^ 2 else 0) =
        (if |gTilde (J.piecewise z x)| ≤ 3 / 4 then (1 : ℝ) else 0) ^ 2 *
          ∑ i with i ∉ J, derivative i L (J.piecewise z x) ^ 2 := by
      split_ifs with hB
      · simp only [one_pow, one_mul, sum_filter, hB, and_true]
      · simp [hB]
    have h2 : √(∑ i, if i ∉ J ∧ 1 / 8 < |derivative i L (J.piecewise z x)| then
        (1 / 4 : ℝ) else 0) ≤
        (1 / 2) * ∑ i with i ∉ J,
          (if 1 / 8 < |derivative i L (J.piecewise z x)| then (1 : ℝ) else 0) := by
      refine (sqrt_sum_le_sum_sqrt univ _ fun _ _ => by split_ifs <;> norm_num).trans_eq ?_
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hiJ : i ∈ J
      · simp [hiJ]
      · by_cases hbig : 1 / 8 < |derivative i L (J.piecewise z x)|
        · simp only [hiJ, not_false_eq_true, hbig, and_self, ↓reduceIte, mul_one]
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        · simp only [hiJ, not_false_eq_true, hbig, and_false, ↓reduceIte, Real.sqrt_zero,
            mul_zero]
    have hsqrt1 : √((if |gTilde (J.piecewise z x)| ≤ 3 / 4 then (1 : ℝ) else 0) ^ 2 *
        ∑ i with i ∉ J, derivative i L (J.piecewise z x) ^ 2) =
        (if |gTilde (J.piecewise z x)| ≤ 3 / 4 then (1 : ℝ) else 0) *
          √(∑ i with i ∉ J, derivative i L (J.piecewise z x) ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by split_ifs <;> norm_num)]
    calc √(∑ i, derivative i (hz z) x ^ 2)
        ≤ √((∑ i, if i ∉ J ∧ |gTilde (J.piecewise z x)| ≤ 3 / 4 then
              derivative i L (J.piecewise z x) ^ 2 else 0) +
            (∑ i, if i ∉ J ∧ 1 / 8 < |derivative i L (J.piecewise z x)| then
              (1 / 4 : ℝ) else 0)) := Real.sqrt_le_sqrt hsum
      _ ≤ √(∑ i, if i ∉ J ∧ |gTilde (J.piecewise z x)| ≤ 3 / 4 then
              derivative i L (J.piecewise z x) ^ 2 else 0) +
            √(∑ i, if i ∉ J ∧ 1 / 8 < |derivative i L (J.piecewise z x)| then
              (1 / 4 : ℝ) else 0) :=
          sqrt_add_le_sqrt_add_sqrt
            (sum_nonneg fun _ _ => by split_ifs <;> positivity)
            (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      _ ≤ _ := by rw [h1, hsqrt1]; linarith
  -- Fiber-wise isoperimetric inequality on `hz z`, combined with `Var[Fz z]` comparison.
  have hfiber (z : ι → Bool) :
      𝔼 x, (Fz z x - 𝔼 y, Fz z y) ^ 2 ≤
        20 * 𝔼 x, (gz z x - Fz z x) ^ 2 +
          (4 / √2) * 𝔼 x, √(∑ i, derivative i (hz z) x ^ 2) := by
    have hvar_cmp : 𝔼 x, (Fz z x - 𝔼 y, Fz z y) ^ 2 ≤
        4 * ((𝔼 x, hz z x) * (1 - 𝔼 x, hz z x)) + 16 * 𝔼 x, (gz z x - Fz z x) ^ 2 := by
      set μF := 𝔼 x, Fz z x
      set μh := 𝔼 x, hz z x
      have hμF_var : 𝔼 x, (Fz z x - μF) ^ 2 = 1 - μF ^ 2 := by
        simpa only [Fz, F] using expect_sub_expect_sq_signVal (fun x => f (J.piecewise z x))
      have hμF_abs : |μF| ≤ 1 := by
        have h1 : |𝔼 x, Fz z x| ≤ 𝔼 x, |Fz z x| := by
          have hcard : (0 : ℝ) < #(univ : Finset (ι → Bool)) :=
            Nat.cast_pos.2 univ_nonempty.card_pos
          rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, abs_div,
            abs_of_pos hcard]
          exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hcard.le
        refine h1.trans_eq ?_
        simp only [Fz, F, abs_signVal, Fintype.expect_const]
      have hμh0 : 0 ≤ μh := expect_nonneg fun x _ => (clampUnit_mem_Icc _).1
      have hμh1 : μh ≤ 1 := expect_le univ_nonempty fun x _ => (clampUnit_mem_Icc _).2
      have hdiff : |(2 * μh - 1) - μF| ≤ 8 * 𝔼 x, (gz z x - Fz z x) ^ 2 := by
        have hrew : (2 * μh - 1) - μF = 𝔼 x, (2 * hz z x - 1 - Fz z x) := by
          simp only [μh, μF, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
        rw [hrew]
        have habs : |𝔼 x, (2 * hz z x - 1 - Fz z x)| ≤ 𝔼 x, |2 * hz z x - 1 - Fz z x| := by
          have hcard : (0 : ℝ) < #(univ : Finset (ι → Bool)) :=
            Nat.cast_pos.2 univ_nonempty.card_pos
          rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, abs_div,
            abs_of_pos hcard]
          exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hcard.le
        refine habs.trans ?_
        rw [mul_expect]
        exact expect_le_expect fun x _ => abs_two_mul_clampUnit_sub_one_sub_le (hFsq _)
      have hsq_diff : (2 * μh - 1) ^ 2 - μF ^ 2 ≤ 2 * |(2 * μh - 1) - μF| := by
        have hsum_abs : |(2 * μh - 1) + μF| ≤ 2 := by
          have := abs_le.1 hμF_abs
          rw [abs_le]; constructor <;> linarith
        calc (2 * μh - 1) ^ 2 - μF ^ 2
            = ((2 * μh - 1) + μF) * ((2 * μh - 1) - μF) := by ring
          _ ≤ |((2 * μh - 1) + μF) * ((2 * μh - 1) - μF)| := le_abs_self _
          _ = |(2 * μh - 1) + μF| * |(2 * μh - 1) - μF| := abs_mul _ _
          _ ≤ 2 * |(2 * μh - 1) - μF| :=
              mul_le_mul_of_nonneg_right hsum_abs (abs_nonneg _)
      rw [hμF_var]
      have h4 : 4 * (μh * (1 - μh)) = 1 - (2 * μh - 1) ^ 2 := by ring
      linarith
    have hiso := expect_mul_one_sub_le_expect_sqrt_gradient_sq (hz z)
      fun x => clampUnit_mem_Icc _
    have hiso_split :
        𝔼 x, √((hz z x * (1 - hz z x)) ^ 2 + (1 / 2) * ∑ i, derivative i (hz z) x ^ 2) ≤
          𝔼 x, (gz z x - Fz z x) ^ 2 +
            (1 / √2) * 𝔼 x, √(∑ i, derivative i (hz z) x ^ 2) := by
      rw [mul_expect, ← expect_add_distrib]
      refine expect_le_expect fun x _ => ?_
      have h01 := clampUnit_mem_Icc (gz z x)
      have hpsi0 : 0 ≤ hz z x * (1 - hz z x) := mul_nonneg h01.1 (by linarith)
      have hsum0 : 0 ≤ ∑ i, derivative i (hz z) x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have h1 := sqrt_add_le_sqrt_add_sqrt (sq_nonneg (hz z x * (1 - hz z x)))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hsum0)
      rw [Real.sqrt_sq hpsi0, Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one,
        Real.sqrt_one] at h1
      have h2 : hz z x * (1 - hz z x) ≤ (gz z x - Fz z x) ^ 2 :=
        clampUnit_mul_one_sub_le (hFsq _)
      linarith
    have h42 : 4 * (1 / √2 * 𝔼 x, √(∑ i, derivative i (hz z) x ^ 2)) =
        (4 / √2) * 𝔼 x, √(∑ i, derivative i (hz z) x ^ 2) := by ring
    linarith
  -- Average over `z` and translate to `𝔼 w` via `expect_expect_piecewise`.
  have havg_var :
      𝔼 z, 𝔼 x, (Fz z x - 𝔼 y, Fz z y) ^ 2 = ∑ U with ¬U ⊆ J, fourierCoeff F U ^ 2 := by
    have hpt (z x : ι → Bool) :
        (Fz z x - 𝔼 y, Fz z y) ^ 2 =
          (F (J.piecewise z x) - 𝔼 y, F (J.piecewise (J.piecewise z x) y)) ^ 2 := by
      congr 2
      refine expect_congr rfl fun y _ => congrArg F ?_
      ext j; by_cases hj : j ∈ J <;> simp [hj]
    simp only [hpt]
    rw [expect_expect_piecewise J (fun w => (F w - 𝔼 y, F (J.piecewise w y)) ^ 2)]
    exact expect_sub_expect_piecewise_sq F J
  have hsum_inf : ∑ i with i ∉ J, influence i L = γ₁ := by
    simp only [influence_eq_sum_fourierCoeff_sq, sum_filter]
    have hpush : (∑ i : ι, if i ∉ J then
          ∑ U : Finset ι, if i ∈ U then fourierCoeff L U ^ 2 else 0 else 0) =
        ∑ i : ι, ∑ U : Finset ι,
          if i ∉ J then (if i ∈ U then fourierCoeff L U ^ 2 else 0) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hpush, sum_comm]
    dsimp only [γ₁]
    rw [sum_filter]
    refine sum_congr rfl fun U _ => ?_
    have hinner :
        (∑ i : ι, if i ∉ J then (if i ∈ U then fourierCoeff L U ^ 2 else 0) else 0) =
          (#(U \ J) : ℝ) * fourierCoeff L U ^ 2 := by
      have hrew : (∑ i : ι, if i ∉ J then (if i ∈ U then fourierCoeff L U ^ 2 else 0) else 0) =
          ∑ i ∈ U \ J, fourierCoeff L U ^ 2 := by
        rw [show U \ J = univ.filter (fun i => i ∈ U ∧ i ∉ J) by ext i; simp [mem_sdiff],
          sum_filter]
        refine sum_congr rfl fun i _ => ?_
        by_cases hiJ : i ∈ J <;> by_cases hiU : i ∈ U <;> simp [hiJ, hiU]
      rw [hrew, sum_const, nsmul_eq_mul]
    rw [hinner]
    simp only [L, fourierCoeff_lowDegreePart]
    by_cases hUJ : U ⊆ J
    · have hempty : U \ J = ∅ := sdiff_eq_empty_iff_subset.2 hUJ
      simp [hUJ, hempty]
    · by_cases hUk : #U ≤ k
      · simp [hUJ, hUk]
      · simp [hUJ, hUk]
  -- Bound the two gradient expectation terms over `w`.
  have hterm1 :
      𝔼 w, (if |gTilde w| ≤ 3 / 4 then (1 : ℝ) else 0) *
          √(∑ i with i ∉ J, derivative i L w ^ 2) ≤ 4 * 2 ^ 23 * √k * T := by
    have hcs := Real.expect_mul_le_sqrt_mul_sqrt (univ : Finset (ι → Bool))
      (fun w => if |gTilde w| ≤ 3 / 4 then (1 : ℝ) else 0)
      (fun w => √(∑ i with i ∉ J, derivative i L w ^ 2))
    have hA : 𝔼 w, (if |gTilde w| ≤ 3 / 4 then (1 : ℝ) else 0) ^ 2 ≤ 16 * T := by
      rw [← hdist, mul_expect]
      refine expect_le_expect fun w _ => ?_
      have hsq : (if |gTilde w| ≤ 3 / 4 then (1 : ℝ) else 0) ^ 2 =
          if |gTilde w| ≤ 3 / 4 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      rw [hsq]
      exact ite_abs_le_three_quarters_le (hFsq w)
    have hB : 𝔼 w, (√(∑ i with i ∉ J, derivative i L w ^ 2)) ^ 2 ≤ 2 ^ 46 * (k : ℝ) * T := by
      have hsq (w : ι → Bool) :
          (√(∑ i with i ∉ J, derivative i L w ^ 2)) ^ 2 =
            ∑ i with i ∉ J, derivative i L w ^ 2 :=
        Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
      simp only [hsq, expect_sum_comm]
      change ∑ i with i ∉ J, influence i L ≤ 2 ^ 46 * (k : ℝ) * T
      rw [hsum_inf]
      exact hγ₁_le
    calc 𝔼 w, (if |gTilde w| ≤ 3 / 4 then (1 : ℝ) else 0) *
            √(∑ i with i ∉ J, derivative i L w ^ 2)
        ≤ √(𝔼 w, (if |gTilde w| ≤ 3 / 4 then (1 : ℝ) else 0) ^ 2) *
            √(𝔼 w, (√(∑ i with i ∉ J, derivative i L w ^ 2)) ^ 2) := hcs
      _ ≤ √(16 * T) * √(2 ^ 46 * (k : ℝ) * T) :=
          mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = 4 * 2 ^ 23 * √k * T := by
          rw [← Real.sqrt_mul (by positivity),
            show 16 * T * (2 ^ 46 * (k : ℝ) * T) = (4 * 2 ^ 23 * T) ^ 2 * (k : ℝ) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          ring
  have hterm2 :
      (1 / 2) * 𝔼 w, ∑ i with i ∉ J,
          (if 1 / 8 < |derivative i L w| then (1 : ℝ) else 0) ≤ T := by
    rw [expect_sum_comm]
    have hcoord (i : ι) (hi : i ∉ J) :
        𝔼 w, (if 1 / 8 < |derivative i L w| then (1 : ℝ) else 0) ≤
          4096 * 9 ^ (k - 1) * τ * influence i L := by
      have hdeg : derivative i L ∈ lowDegree ℝ ι (k - 1) := by
        refine mem_lowDegree_iff_fourierCoeff_eq_zero.2 fun S hS => ?_
        rw [fourierCoeff_derivative]
        split_ifs with hiS
        · rfl
        · rw [fourierCoeff_lowDegreePart, ite_eq_right_iff]
          intro hle
          rw [card_insert_of_notMem hiS] at hle
          omega
      have hbon := expect_pow_four_le hdeg
      have hmarkov : 𝔼 w, (if 1 / 8 < |derivative i L w| then (1 : ℝ) else 0) ≤
          4096 * 𝔼 w, derivative i L w ^ 4 := by
        rw [mul_expect]
        refine expect_le_expect fun w _ => ?_
        split_ifs with hbig
        · have h4 : (1 / 8 : ℝ) ^ 4 ≤ |derivative i L w| ^ 4 :=
            pow_le_pow_left₀ (by norm_num) hbig.le 4
          rw [Even.pow_abs (by decide : Even 4)] at h4
          linarith
        · positivity
      have hinf_le : influence i L ≤ τ := hJ i hi
      have hinf0 : 0 ≤ influence i L := influence_nonneg i L
      calc 𝔼 w, (if 1 / 8 < |derivative i L w| then (1 : ℝ) else 0)
          ≤ 4096 * 𝔼 w, derivative i L w ^ 4 := hmarkov
        _ ≤ 4096 * (9 ^ (k - 1) * influence i L ^ 2) :=
            mul_le_mul_of_nonneg_left hbon (by norm_num)
        _ ≤ 4096 * (9 ^ (k - 1) * (τ * influence i L)) := by
            rw [sq]
            gcongr
        _ = 4096 * 9 ^ (k - 1) * τ * influence i L := by ring
    have hsum_le :
        (∑ i with i ∉ J, 𝔼 w, (if 1 / 8 < |derivative i L w| then (1 : ℝ) else 0)) ≤
          4096 * 9 ^ (k - 1) * τ * γ₁ := by
      rw [← hsum_inf, mul_sum]
      exact sum_le_sum fun i hi => hcoord i (mem_filter.1 hi).2
    have hcoeff : 2048 * 9 ^ (k - 1) * τ * (2 ^ 46 * (k : ℝ)) ≤ 1 := by
      have h1 : 2048 * 9 ^ (k - 1) * τ * (2 ^ 46 * (k : ℝ)) ≤
          2048 * 9 ^ k * τ * (2 ^ 46 * (k : ℝ)) := by gcongr
      linarith
    calc (1 / 2) * ∑ i with i ∉ J,
            𝔼 w, (if 1 / 8 < |derivative i L w| then (1 : ℝ) else 0)
        ≤ (1 / 2) * (4096 * 9 ^ (k - 1) * τ * γ₁) := by linarith
      _ = (2048 * 9 ^ (k - 1) * τ) * γ₁ := by ring
      _ ≤ (2048 * 9 ^ (k - 1) * τ) * (2 ^ 46 * (k : ℝ) * T) :=
          mul_le_mul_of_nonneg_left hγ₁_le (by positivity)
      _ = (2048 * 9 ^ (k - 1) * τ * (2 ^ 46 * (k : ℝ))) * T := by ring
      _ ≤ 1 * T := mul_le_mul_of_nonneg_right hcoeff hT0
      _ = T := one_mul T
  -- Combine fiber averages and conclude.
  have hgrad_avg :
      𝔼 z, 𝔼 x, √(∑ i, derivative i (hz z) x ^ 2) ≤ (4 * 2 ^ 23 * √k + 1) * T := by
    have h1 := expect_le_expect (s := (univ : Finset (ι → Bool))) fun z _ =>
      expect_le_expect (s := (univ : Finset (ι → Bool))) fun x _ => hgrad_pt z x
    simp only [expect_add_distrib, ← mul_expect] at h1
    rw [expect_expect_piecewise J (fun w =>
        (if |gTilde w| ≤ 3 / 4 then (1 : ℝ) else 0) *
          √(∑ i with i ∉ J, derivative i L w ^ 2)),
      expect_expect_piecewise J (fun w =>
        ∑ i with i ∉ J, if 1 / 8 < |derivative i L w| then (1 : ℝ) else 0)] at h1
    linarith
  have h4div : (4 : ℝ) / √2 ≤ 3 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 two_pos)]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have htotal :
      ∑ U with ¬U ⊆ J, fourierCoeff F U ^ 2 ≤
        20 * T + 3 * ((4 * 2 ^ 23 * √k + 1) * T) := by
    have h1 := expect_le_expect (s := (univ : Finset (ι → Bool))) fun z _ => hfiber z
    rw [havg_var, expect_add_distrib, ← mul_expect, ← mul_expect,
      expect_expect_piecewise J (fun w => (gTilde w - F w) ^ 2), hdist] at h1
    have h2 : (4 / √2) * 𝔼 z, 𝔼 x, √(∑ i, derivative i (hz z) x ^ 2) ≤
        3 * ((4 * 2 ^ 23 * √k + 1) * T) :=
      mul_le_mul h4div hgrad_avg
        (expect_nonneg fun _ _ => expect_nonneg fun _ _ => Real.sqrt_nonneg _) (by norm_num)
    linarith
  calc ∑ U with ¬U ⊆ J, fourierCoeff F U ^ 2
      ≤ 20 * T + 3 * ((4 * 2 ^ 23 * √k + 1) * T) := htotal
    _ = (23 + 12 * 2 ^ 23 * √k) * T := by ring
    _ ≤ (2 ^ 27 * √k) * T := by
        refine mul_le_mul_of_nonneg_right ?_ hT0
        nlinarith

/-- **Bourgain's sharp Fourier tail junta theorem**: for every Boolean function `f` and every
`k ≥ 1`, there exist a coordinate set `J` of size at most `2 ^ 57 * k ^ 2 * 9 ^ k` and a Boolean
`J`-junta `g` such that the Fourier weight outside `J` is at most `2 ^ 27 * √k * W_{>k}[F]` and
`f` is at relative Hamming distance at most `2 ^ 26 * √k * W_{>k}[F]` from `g`. -/
theorem bourgain_fourierTail_junta (f : (ι → Bool) → Bool) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (J : Finset ι) (g : (ι → Bool) → Bool),
      (#J : ℝ) ≤ 2 ^ 57 * (k : ℝ) ^ 2 * 9 ^ k ∧
      DependsOn g (J : Set ι) ∧
      ∑ U with ¬U ⊆ J, fourierCoeff (fun x => signVal (f x)) U ^ 2 ≤
        2 ^ 27 * √k * fourierTailWeight k (fun x => signVal (f x)) ∧
      (hammingDist f g : ℝ) / 2 ^ Fintype.card ι ≤
        2 ^ 26 * √k * fourierTailWeight k (fun x => signVal (f x)) := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set L : (ι → Bool) → ℝ := lowDegreePart k F
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set τ : ℝ := 1 / (2 ^ 57 * (k : ℝ) * 9 ^ k)
  have hτpos : 0 < τ := by positivity
  set J : Finset ι := {i | τ ≤ influence i L}
  have hI_le : totalInfluence L ≤ k := by
    rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
    calc ∑ S, (#S : ℝ) * fourierCoeff L S ^ 2
        ≤ ∑ S, (k : ℝ) * fourierCoeff F S ^ 2 := by
          refine sum_le_sum fun S _ => ?_
          simp only [L, fourierCoeff_lowDegreePart]
          by_cases hSk : #S ≤ k
          · simp only [hSk, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSk) (sq_nonneg _)
          · simp only [hSk, ↓reduceIte, zero_pow two_ne_zero, mul_zero]
            exact mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)
      _ = (k : ℝ) * ∑ S, fourierCoeff F S ^ 2 := by rw [← mul_sum]
      _ = k := by rw [sum_fourierCoeff_sq_signVal f, mul_one]
  have hcard : (#J : ℝ) ≤ 2 ^ 57 * (k : ℝ) ^ 2 * 9 ^ k := by
    refine (card_filter_le_influence_le_div_of_totalInfluence_le L hτpos hI_le).trans_eq ?_
    dsimp only [τ]
    have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
    field_simp
  have hJ : ∀ i ∉ J, influence i L ≤ τ := fun i hi =>
    (not_le.1 fun h => hi (mem_filter.2 ⟨mem_univ i, h⟩)).le
  have hτ_eq : 2 ^ 57 * (k : ℝ) * 9 ^ k * τ ≤ 1 := by
    dsimp only [τ]
    have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
    have h9 : (9 : ℝ) ^ k ≠ 0 := by positivity
    rw [mul_one_div_cancel (by positivity)]
  have hspec := bourgain_sum_not_subset_le_sqrt_mul_tail f hk hτpos.le hτ_eq hJ
  have htail_le :
      ∑ U with ¬U ⊆ J ∧ k < #U, fourierCoeff F U ^ 2 ≤ fourierTailWeight k F :=
    sum_le_sum_of_subset_of_nonneg
      (fun U hU => mem_filter.2 ⟨mem_univ U, (mem_filter.1 hU).2.2⟩)
      fun _ _ _ => sq_nonneg _
  have hspec' :
      ∑ U with ¬U ⊆ J, fourierCoeff F U ^ 2 ≤ 2 ^ 27 * √k * fourierTailWeight k F :=
    hspec.trans (mul_le_mul_of_nonneg_left htail_le (by positivity))
  obtain ⟨g, hg, hfg⟩ :=
    exists_dependsOn_two_mul_hammingDist_div_le_sum_not_subset_fourierCoeff_sq f J
  refine ⟨J, g, hcard, hg, hspec', ?_⟩
  linarith

/-- **Bourgain's sharp Fourier tail lower bound (low-influence form)**: if a Boolean function `f`,
read as signs `F`, has every degree-`≤ k` coordinate influence at most
`1 / (2 ^ 57 * k * 9 ^ k)` for `k ≥ 1`, then
`W_{>k}[F] ≥ Var[F] / (2 ^ 27 * √k)`. -/
theorem bourgain_tail_lower_bound (f : (ι → Bool) → Bool) {k : ℕ} (hk : 1 ≤ k)
    (hinf : ∀ i : ι,
      influence i (lowDegreePart k (fun x => signVal (f x))) ≤ 1 / (2 ^ 57 * (k : ℝ) * 9 ^ k)) :
    (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) / (2 ^ 27 * √k) ≤
      fourierTailWeight k (fun x => signVal (f x)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hτ0 : 0 ≤ 1 / (2 ^ 57 * (k : ℝ) * 9 ^ k) := by positivity
  have hτ_eq : 2 ^ 57 * (k : ℝ) * 9 ^ k * (1 / (2 ^ 57 * (k : ℝ) * 9 ^ k)) ≤ 1 := by
    rw [mul_one_div_cancel (by positivity)]
  have h := bourgain_sum_not_subset_le_sqrt_mul_tail f hk (J := ∅) hτ0 hτ_eq fun i _ => hinf i
  have hvar : ∑ U with ¬U ⊆ (∅ : Finset ι), fourierCoeff (fun x => signVal (f x)) U ^ 2 =
      𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 := by
    rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
    refine sum_congr (filter_congr fun U _ => ?_) fun _ _ => rfl
    simp
  have htail : ∑ U with ¬U ⊆ (∅ : Finset ι) ∧ k < #U,
      fourierCoeff (fun x => signVal (f x)) U ^ 2 ≤
      fourierTailWeight k (fun x => signVal (f x)) :=
    sum_le_sum_of_subset_of_nonneg
      (fun U hU => mem_filter.2 ⟨mem_univ U, (mem_filter.1 hU).2.2⟩)
      fun _ _ _ => sq_nonneg _
  rw [hvar] at h
  rw [div_le_iff₀ (by positivity)]
  calc 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2
      ≤ 2 ^ 27 * √k * ∑ U with ¬U ⊆ (∅ : Finset ι) ∧ k < #U,
          fourierCoeff (fun x => signVal (f x)) U ^ 2 := h
    _ ≤ 2 ^ 27 * √k * fourierTailWeight k (fun x => signVal (f x)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = fourierTailWeight k (fun x => signVal (f x)) * (2 ^ 27 * √k) := mul_comm _ _

/-- **Bourgain's sharp Fourier tail lower bound (junta-distance form)**: if a Boolean function `f`
is at relative Hamming distance at least `ε` from every Boolean function depending on at most
`2 ^ 57 * k ^ 2 * 9 ^ k` coordinates (`k ≥ 1`), then `W_{>k}[F] ≥ ε / (2 ^ 26 * √k)`. -/
theorem bourgain_tail_lower_bound_of_far_from_junta (f : (ι → Bool) → Bool) {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ}
    (hfar : ∀ (J : Finset ι) (g : (ι → Bool) → Bool),
      (#J : ℝ) ≤ 2 ^ 57 * (k : ℝ) ^ 2 * 9 ^ k → DependsOn g (J : Set ι) →
        ε ≤ (hammingDist f g : ℝ) / 2 ^ Fintype.card ι) :
    ε / (2 ^ 26 * √k) ≤ fourierTailWeight k (fun x => signVal (f x)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨J, g, hcard, hg, -, hdist⟩ := bourgain_fourierTail_junta f hk
  have hε := (hfar J g hcard hg).trans hdist
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact hε

/-! ### Concrete non-vacuity examples on `Fin n → Bool` -/

/-- The `3`-bit dictator `x ↦ x 0` has zero Fourier tail weight above degree one and total
influence one, witnessing exact degree-`≤ 1` FKN recovery. -/
theorem fourierTailWeight_one_dictator_fin3 :
    fourierTailWeight 1 (fun x : Fin 3 → Bool => signVal (x 0)) = 0 ∧
      totalInfluence (fun x : Fin 3 → Bool => signVal (x 0)) = 1 := by
  have htail : fourierTailWeight 1 (fun x : Fin 3 → Bool => signVal (x 0)) = 0 :=
    (fourierTailWeight_one_signVal_eq_zero_iff (fun x : Fin 3 → Bool => x 0)).2
      (Or.inr ⟨0, false, funext fun x => by simp⟩)
  have hinf : totalInfluence (fun x : Fin 3 → Bool => signVal (x 0)) = 1 := by
    have hchi : (fun x : Fin 3 → Bool => signVal (x 0)) = chi ℝ ({0} : Finset (Fin 3)) :=
      funext fun x => (chi_singleton 0 x).symm
    rw [hchi, totalInfluence_chi, card_singleton, Nat.cast_one]
  exact ⟨htail, hinf⟩

/-- The `3`-bit parity `x ↦ x 0 ⊕ x 1 ⊕ x 2` has total influence `3`, variance `1`, degree-`1`
Fourier tail weight `1`, and zero degree-`≤ 1` coordinate influences, providing a concrete
non-vacuous instance of `bourgain_tail_lower_bound`. -/
theorem parity_fin3_bourgain_witness :
    let f : (Fin 3 → Bool) → Bool := fun x => x 0 ^^ x 1 ^^ x 2
    let F : (Fin 3 → Bool) → ℝ := fun x => signVal (f x)
    𝔼 x, (F x - 𝔼 y, F y) ^ 2 = 1 ∧
      totalInfluence F = 3 ∧
      fourierTailWeight 1 F = 1 ∧
      (∀ i : Fin 3, influence i (lowDegreePart 1 F) ≤ 1 / (2 ^ 57 * (1 : ℝ) * 9 ^ 1)) ∧
      (1 : ℝ) / (2 ^ 27 * √(1 : ℕ)) ≤ fourierTailWeight 1 F := by
  intro f F
  have hchi : F = chi ℝ (univ : Finset (Fin 3)) := by
    funext x
    simp only [F, f, chi_eq_prod_signVal, Fin.prod_univ_three, signVal_xor]
  have hfc (S : Finset (Fin 3)) : fourierCoeff F S = if S = univ then 1 else 0 := by
    rw [hchi, fourierCoeff_chi]
    by_cases hS : S = univ
    · simp [hS]
    · simp [hS, Ne.symm hS]
  have hvar : 𝔼 x, (F x - 𝔼 y, F y) ^ 2 = 1 := by
    rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, sum_filter]
    have hterm (S : Finset (Fin 3)) :
        (if S ≠ ∅ then fourierCoeff F S ^ 2 else 0) = if S = univ then 1 else 0 := by
      rw [hfc]
      by_cases hS : S = univ
      · subst hS
        simp [show (univ : Finset (Fin 3)) ≠ ∅ by decide]
      · simp [hS]
    simp [hterm]
  have hinf : totalInfluence F = 3 := by
    rw [hchi, totalInfluence_chi, card_univ, Fintype.card_fin]
    norm_num
  have htail : fourierTailWeight 1 F = 1 := by
    rw [fourierTailWeight, sum_filter]
    have hterm (S : Finset (Fin 3)) :
        (if 1 < #S then fourierCoeff F S ^ 2 else 0) = if S = univ then 1 else 0 := by
      rw [hfc]
      by_cases hS : S = univ
      · subst hS; simp
      · simp [hS]
    simp [hterm]
  have hlow0 : lowDegreePart 1 F = 0 := by
    refine fourierCoeff_injective (funext fun S => ?_)
    have hfc0 : fourierCoeff (0 : (Fin 3 → Bool) → ℝ) S = 0 := by
      simp [fourierCoeff]
    rw [fourierCoeff_lowDegreePart, hfc0, hfc]
    by_cases hS : S = univ
    · subst hS; simp
    · simp [hS]
  have hlow_inf (i : Fin 3) :
      influence i (lowDegreePart 1 F) ≤ 1 / (2 ^ 57 * (1 : ℝ) * 9 ^ 1) := by
    rw [hlow0, influence_eq_sum_fourierCoeff_sq]
    have hfc0 (S : Finset (Fin 3)) : fourierCoeff (0 : (Fin 3 → Bool) → ℝ) S = 0 := by
      simp [fourierCoeff]
    simp only [hfc0, zero_pow two_ne_zero, sum_const_zero]
    positivity
  have hbourgain := bourgain_tail_lower_bound f (k := 1) le_rfl (by simpa using hlow_inf)
  rw [hvar] at hbourgain
  exact ⟨hvar, hinf, htail, hlow_inf, hbourgain⟩

/-- The `2`-bit conjunction `x ↦ x 0 && x 1` has variance `3 / 4`, total influence `1`, and
degree-`1` Fourier tail weight `1 / 4`, strictly between the extremes `0` (dictators/constants)
and `1` (higher-degree parities). -/
theorem and_fin2_tail_and_influence :
    let f : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1
    let F : (Fin 2 → Bool) → ℝ := fun x => signVal (f x)
    𝔼 x, (F x - 𝔼 y, F y) ^ 2 = 3 / 4 ∧
      totalInfluence F = 1 ∧
      fourierTailWeight 1 F = 1 / 4 := by
  intro f F
  have hF (x : Fin 2 → Bool) :
      F x = (1 / 2) * chi ℝ ∅ x + (1 / 2) * chi ℝ {0} x +
        (1 / 2) * chi ℝ {1} x + (-1 / 2) * chi ℝ {0, 1} x := by
    simp only [F, f, chi_empty, chi_eq_prod_signVal,
      prod_singleton, prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    cases x 0 <;> cases x 1 <;> simp <;> norm_num
  have huniv : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hfc (S : Finset (Fin 2)) :
      fourierCoeff F S =
        if S = ∅ then 1 / 2 else if S = {0} then 1 / 2
        else if S = {1} then 1 / 2 else -1 / 2 := by
    have hcoeff : F = fun x => ∑ T : Finset (Fin 2),
        (if T = ∅ then (1 / 2 : ℝ) else if T = {0} then 1 / 2
          else if T = {1} then 1 / 2 else -1 / 2) * chi ℝ T x := by
      funext x
      rw [hF x, huniv, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
        sum_singleton]
      simp only [↓reduceIte,
        show ({0} : Finset (Fin 2)) ≠ ∅ by decide,
        show ({1} : Finset (Fin 2)) ≠ ∅ by decide,
        show ({1} : Finset (Fin 2)) ≠ {0} by decide,
        show ({0, 1} : Finset (Fin 2)) ≠ ∅ by decide,
        show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide,
        show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide]
      ring
    rw [hcoeff, fourierCoeff_sum_mul_chi]
  have hvar : 𝔼 x, (F x - 𝔼 y, F y) ^ 2 = 3 / 4 := by
    rw [expect_sub_expect_sq_signVal, ← fourierCoeff_empty, hfc]
    norm_num
  have hinf : totalInfluence F = 1 := by
    rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, huniv, sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [hfc, ↓reduceIte,
      show ({0} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({1} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({1} : Finset (Fin 2)) ≠ {0} by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide,
      card_empty, card_singleton, card_pair (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  have htail : fourierTailWeight 1 F = 1 / 4 := by
    rw [fourierTailWeight, sum_filter, huniv, sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [hfc, ↓reduceIte,
      show ({0} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({1} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({1} : Finset (Fin 2)) ≠ {0} by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide,
      card_empty, card_singleton, card_pair (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  exact ⟨hvar, hinf, htail⟩

end Cslib.BitString
