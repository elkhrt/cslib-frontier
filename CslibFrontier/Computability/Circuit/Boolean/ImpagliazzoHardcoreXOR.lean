/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardCore.Set
public import CslibFrontier.Computability.Circuit.Boolean.XorLemma
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DirectProduct.Density
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DirectProduct.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.GLAmp
public import CslibFrontier.Computability.Circuit.Replication
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.GLAmpDecode
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.RandomFunction
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.Minimax.Value
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Finiteness
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Impagliazzo's hard-core lemma, Yao's XOR lemma, and direct-product amplification

This module develops a unified formalization of `δ`-dense measures, hard-core distributions and
sets, Yao's XOR lemma, and direct-product hardness amplification over finite domains and De Morgan
Boolean circuits.

## Overview

1. **`δ`-dense measures and `δ`-smooth distributions** (`IsDenseMeasure`, `IsSmoothDist`):
   A `δ`-dense measure on a finite domain `X` assigns weights `M x ∈ [0, 1]` with total mass at
   least `δ * |X|`. Normalizing a positive-mass `δ`-dense measure yields a `δ`-smooth probability
   distribution (`p x ≤ 1 / (δ * |X|)`), and rescaling a `δ`-smooth distribution by `δ * |X|`
   recovers a `δ`-dense measure (`IsDenseMeasure.isSmoothDist_measureToDist`,
   `IsSmoothDist.isDenseMeasure_distToMeasure`). Hard-core measures (`IsHardCoreMeasureOn`) and
   hard-core sets (`IsHardCoreSetOn`) generalize `IsHardCoreMeasure` and `IsHardCoreSet` to
   arbitrary finite domains and arbitrary predictor classes.

2. **Impagliazzo's hard-core lemma via KL-projected multiplicative-weights boosting**
   (`exists_isHardCoreMeasureOn_mwu`, `exists_isHardCoreMeasure_mwu`, `exists_isHardCoreSet_mwu`):
   Iteratively updating a distribution on `X` by exponential weights (`exp (-ε * 1[g_t x = f x])`)
   followed by cap-and-scale KL projection onto the polytope of `δ`-smooth distributions yields a
   `δ`-dense hard-core measure whenever `f` is `δ`-hard against strict majorities of `T` predictors
   with `2 * log (1 / δ) ≤ T * ε ^ 2` — improving the round count from `O(1 / (ε² δ²))` to
   `O(log (1 / δ) / ε²)`.

3. **Optimal-density (`2 δ`) hard-core lemma via von Neumann minimax**
   (`exists_isHardCoreMeasureOn_minimax`, `exists_isHardCoreMeasure_two_mul_minimax`,
   `exists_isHardCoreSet_two_mul_minimax`):
   Playing a finite zero-sum game between predictors in `C` and extreme `(2 δ)`-dense measures on
   `X`, von Neumann's minimax theorem produces a mixture `p` over `C` whose correlation exceeds
   `2 ε` on every extreme `(2 δ)`-dense measure. Sampling `2 M` predictors from `p` and averaging
   over a uniform band of threshold cutoffs around the `(2 δ |X|)`-th order statistic yields a
   deterministic threshold circuit of `2 M` predictors with error strictly below `δ`, achieving the
   optimal density `2 δ` with `O(log (1 / (ε δ)) / ε²)` predictors.

4. **Randomized rounding on finite domains** (`exists_finset_card_agree_lt_on`,
   `IsHardCoreMeasureOn.exists_isHardCoreSetOn`):
   Independent Bernoulli rounding via Hoeffding's inequality converts any `δ`-dense hard-core
   measure on a finite domain `X` into a `δ`-dense hard-core subset `H : Finset X`.

5. **Yao's XOR lemma in correlation form and exponential amplification**
   (`abs_signCorr_xorTuple_le_of_isDenseMeasure`, `abs_signCorr_xorPower_le_mwu`,
   `abs_signCorr_xorPower_le_minimax`, `abs_signCorr_xorPower_exp_le_of_inv_poly`):
   Composing hard-core measures with the combinatorial XOR bound yields two-sided correlation
   bounds `|Cor(f^{⊕k}, g)| ≤ 2 ε + (1 - 2 ε) (1 - δ) ^ k` (and `(1 - 2 δ) ^ k` under the optimal
   `2 δ` minimax hard-core lemma), boosting `1 / poly` average-case hardness to exponentially small
   correlation `≤ exp (-r)`.

6. **Direct-product and Goldreich–Levin hardness amplification**
   (`directProduct_hardness_amplification`, `directProduct_exp_hardness_of_inv_poly`,
   `glAmp_abs_signCorr_lt_of_mild_hardness`):
   Combining direct-product list decoding with circuit-size bounds amplifies mild `δ₀`-hardness
   of `f` to exponentially small agreement `η` for `directProduct f k`, and composing with
   Goldreich–Levin decoding boosts mild hardness to exponentially small single-bit correlation for
   `glAmp f k`.

7. **Concrete non-vacuity examples** (`isHardCoreSet_parity_two_zero_gates`,
   `exists_nonvacuous_amplification_witness`):
   Explicit witnesses verify non-vacuity on concrete Boolean functions (including `parity 2` and a
   hard function on `400` bits satisfying all hypotheses of the MWU, minimax `2 δ`, XOR, and
   direct-product amplification theorems simultaneously).

## Main definitions

* `Cslib.Circuits.Boolean.IsDenseMeasure`, `Cslib.Circuits.Boolean.IsSmoothDist`: `δ`-dense
  measures and `δ`-smooth probability distributions on a finite domain.
* `Cslib.Circuits.Boolean.signCorr`: signed correlation `2 Pr[g = f] - 1` on a finite domain.
* `Cslib.Circuits.Boolean.IsHardCoreMeasureOn`, `Cslib.Circuits.Boolean.IsHardCoreSetOn`:
  hard-core measures and hard-core sets for an arbitrary predictor class on a finite domain.
* `Cslib.Circuits.Boolean.thresholdClass`, `Cslib.Circuits.Boolean.strictMajorityClass`:
  threshold and strict-majority combinations of `T` predictors from a base class.

## Main results

* `Cslib.Circuits.Boolean.IsDenseMeasure.isSmoothDist_measureToDist`,
  `Cslib.Circuits.Boolean.IsSmoothDist.isDenseMeasure_distToMeasure`: equivalence of `δ`-dense
  measures and `δ`-smooth distributions.
* `Cslib.Circuits.Boolean.exists_isHardCoreMeasureOn_mwu`,
  `Cslib.Circuits.Boolean.exists_isHardCoreMeasure_mwu`,
  `Cslib.Circuits.Boolean.exists_isHardCoreSet_mwu`: Impagliazzo's hard-core lemma via
  KL-projected multiplicative-weights boosting with `O(log (1 / δ) / ε²)` rounds.
* `Cslib.Circuits.Boolean.exists_isHardCoreMeasureOn_minimax`,
  `Cslib.Circuits.Boolean.exists_isHardCoreMeasure_two_mul_minimax`,
  `Cslib.Circuits.Boolean.exists_isHardCoreSet_two_mul_minimax`: optimal-density `2 δ` hard-core
  lemma via von Neumann minimax with `O(log (1 / (ε δ)) / ε²)` predictors.
* `Cslib.Circuits.Boolean.IsHardCoreMeasureOn.exists_isHardCoreSetOn`: randomized rounding from
  hard-core measures to hard-core sets on arbitrary finite domains.
* `Cslib.Circuits.Boolean.abs_signCorr_xorPower_le_mwu`,
  `Cslib.Circuits.Boolean.abs_signCorr_xorPower_le_minimax`,
  `Cslib.Circuits.Boolean.abs_signCorr_xorPower_exp_le_of_inv_poly`: Yao's XOR lemma in
  correlation form and exponential amplification from `1 / poly` hardness.
* `Cslib.Circuits.Boolean.directProduct_hardness_amplification`,
  `Cslib.Circuits.Boolean.directProduct_exp_hardness_of_inv_poly`,
  `Cslib.Circuits.Boolean.glAmp_abs_signCorr_lt_of_mild_hardness`: direct-product and
  Goldreich–Levin hardness amplification for De Morgan circuits.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Finset Real

/-! ### : `δ`-dense measures, `δ`-smooth distributions, and correlation -/

section DenseMeasures

variable {X : Type*} [Fintype X]

/-- A `δ`-dense measure on a finite domain `X`: weights `M x ∈ [0, 1]` whose total mass is at
least `δ * |X|`. -/
structure IsDenseMeasure (δ : ℝ) (M : X → ℝ) : Prop where
  /-- Every point receives a weight in `[0, 1]`. -/
  mem_Icc : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1
  /-- The total mass is at least `δ` times the cardinality of the domain. -/
  density_ge : δ * Fintype.card X ≤ ∑ x, M x

/-- The density `(∑ x, M x) / |X|` of a weight function on a finite domain. -/
noncomputable def measureDensity (M : X → ℝ) : ℝ :=
  (∑ x, M x) / Fintype.card X

/-- A `δ`-smooth probability distribution on a finite domain `X`: nonnegative weights summing to
`1` with every point mass bounded by `1 / (δ * |X|)`, written multiplicatively as
`δ * |X| * p x ≤ 1`. -/
structure IsSmoothDist (δ : ℝ) (p : X → ℝ) : Prop where
  /-- Every probability is nonnegative. -/
  nonneg : ∀ x, 0 ≤ p x
  /-- The probabilities sum to `1`. -/
  sum_eq_one : ∑ x, p x = 1
  /-- Pointwise smoothness upper bound `p x ≤ 1 / (δ * |X|)`. -/
  le_inv_density : ∀ x, δ * Fintype.card X * p x ≤ 1

/-- The total mass of a `δ`-dense measure is at most `|X|`. -/
theorem IsDenseMeasure.sum_le {δ : ℝ} {M : X → ℝ} (hM : IsDenseMeasure δ M) :
    ∑ x, M x ≤ Fintype.card X := by
  calc ∑ x, M x ≤ ∑ _x : X, (1 : ℝ) := sum_le_sum fun x _ => (hM.mem_Icc x).2
    _ = Fintype.card X := by simp

/-- Every `δ`-dense measure with `δ > 0` on a nonempty domain has positive total mass. -/
theorem IsDenseMeasure.sum_pos [Nonempty X] {δ : ℝ} {M : X → ℝ} (hδ : 0 < δ)
    (hM : IsDenseMeasure δ M) : 0 < ∑ x, M x := by
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  exact (mul_pos hδ hX).trans_le hM.density_ge

/-- Density monotonicity for `δ`-dense measures. -/
theorem IsDenseMeasure.mono {δ δ' : ℝ} {M : X → ℝ} (hM : IsDenseMeasure δ M) (hδ : δ' ≤ δ) :
    IsDenseMeasure δ' M where
  mem_Icc := hM.mem_Icc
  density_ge := (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans hM.density_ge

/-- On a nonempty domain, `IsDenseMeasure δ M` implies `δ ≤ measureDensity M`. -/
theorem IsDenseMeasure.le_measureDensity [Nonempty X] {δ : ℝ} {M : X → ℝ}
    (hM : IsDenseMeasure δ M) : δ ≤ measureDensity M := by
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  rw [measureDensity, le_div_iff₀ hX]
  exact hM.density_ge

/-- The indicator of a subset `H : Finset X` is a `δ`-dense measure iff `δ * |X| ≤ #H`. -/
theorem isDenseMeasure_indicator_iff [DecidableEq X] {δ : ℝ} (H : Finset X) :
    IsDenseMeasure δ (fun x => if x ∈ H then (1 : ℝ) else 0) ↔ δ * Fintype.card X ≤ #H := by
  constructor
  · intro h
    simpa only [sum_boole, filter_mem_eq_inter, univ_inter] using h.density_ge
  · intro h
    refine ⟨fun x => by split_ifs <;> simp, ?_⟩
    simpa only [sum_boole, filter_mem_eq_inter, univ_inter] using h

/-- Convex combinations of `δ`-dense measures are `δ`-dense. -/
theorem IsDenseMeasure.convex {ι : Type*} [Fintype ι] {δ : ℝ} (q : Convexity.StdSimplex ℝ ι)
    (M : ι → X → ℝ) (hM : ∀ i, IsDenseMeasure δ (M i)) :
    IsDenseMeasure δ (fun x => ∑ i, q.weights i * M i x) where
  mem_Icc x := by
    refine ⟨sum_nonneg fun i _ => mul_nonneg (q.weights_nonneg i) (hM i |>.mem_Icc x).1, ?_⟩
    calc ∑ i, q.weights i * M i x
        ≤ ∑ i, q.weights i * 1 :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM i |>.mem_Icc x).2 (q.weights_nonneg i)
      _ = 1 := by simp [q.total_of_fintype]
  density_ge := by
    rw [sum_comm]
    calc δ * Fintype.card X
        = ∑ i, q.weights i * (δ * Fintype.card X) := by
          rw [← sum_mul, q.total_of_fintype, one_mul]
      _ ≤ ∑ i, q.weights i * ∑ x, M i x :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM i).density_ge (q.weights_nonneg i)
      _ = ∑ i, ∑ x, q.weights i * M i x := sum_congr rfl fun i _ => mul_sum ..

/-- Normalize a weight function on `X` to a probability distribution. -/
noncomputable def measureToDist (M : X → ℝ) (x : X) : ℝ :=
  M x / ∑ y, M y

/-- Rescale a probability distribution on `X` to a measure of total mass `δ * |X|`. -/
noncomputable def distToMeasure (δ : ℝ) (p : X → ℝ) (x : X) : ℝ :=
  δ * Fintype.card X * p x

/-- Normalizing a `δ`-dense measure (`δ > 0`) on a nonempty domain produces a `δ`-smooth
probability distribution. -/
theorem IsDenseMeasure.isSmoothDist_measureToDist [Nonempty X] {δ : ℝ} {M : X → ℝ} (hδ : 0 < δ)
    (hM : IsDenseMeasure δ M) : IsSmoothDist δ (measureToDist M) := by
  have hpos : 0 < ∑ y, M y := hM.sum_pos hδ
  refine ⟨fun x => div_nonneg (hM.mem_Icc x).1 hpos.le, ?_, fun x => ?_⟩
  · simp only [measureToDist, ← sum_div, div_self hpos.ne']
  · rw [measureToDist, mul_div_assoc', div_le_one hpos]
    exact (mul_le_of_le_one_right (by positivity) (hM.mem_Icc x).2).trans hM.density_ge

/-- Rescaling a `δ`-smooth distribution (`δ ≥ 0`) by `δ * |X|` produces a `δ`-dense measure of
exact mass `δ * |X|`. -/
theorem IsSmoothDist.isDenseMeasure_distToMeasure {δ : ℝ} {p : X → ℝ} (hδ : 0 ≤ δ)
    (hp : IsSmoothDist δ p) : IsDenseMeasure δ (distToMeasure δ p) where
  mem_Icc x := ⟨mul_nonneg (by positivity) (hp.nonneg x), hp.le_inv_density x⟩
  density_ge := by
    simp only [distToMeasure, ← mul_sum, hp.sum_eq_one, mul_one, le_refl]

/-- The total mass of `distToMeasure δ p` for a probability distribution `p` is `δ * |X|`. -/
theorem IsSmoothDist.sum_distToMeasure {δ : ℝ} {p : X → ℝ} (hp : IsSmoothDist δ p) :
    ∑ x, distToMeasure δ p x = δ * Fintype.card X := by
  simp only [distToMeasure, ← mul_sum, hp.sum_eq_one, mul_one]

/-- Normalizing `distToMeasure δ p` recovers `p` whenever `δ > 0` and `X` is nonempty. -/
theorem IsSmoothDist.measureToDist_distToMeasure [Nonempty X] {δ : ℝ} {p : X → ℝ} (hδ : 0 < δ)
    (hp : IsSmoothDist δ p) : measureToDist (distToMeasure δ p) = p := by
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  funext x
  rw [measureToDist, hp.sum_distToMeasure, distToMeasure,
    mul_div_cancel_left₀ _ (mul_pos hδ hX).ne']

/-- The uniform distribution on a nonempty finite domain is `δ`-smooth for every `δ ≤ 1`. -/
theorem isSmoothDist_uniform [Nonempty X] {δ : ℝ} (hδ : δ ≤ 1) :
    IsSmoothDist δ (fun _ : X => (1 : ℝ) / Fintype.card X) := by
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun _ => by positivity, ?_, fun _ => ?_⟩
  · simp [hX.ne']
  · rw [mul_one_div, mul_div_cancel_right₀ _ hX.ne']
    exact hδ

/-- The signed correlation `𝔼_{x}[(-1)^{g(x) ⊕ f(x)}] = (∑ x, ±1) / |X|` between two Boolean
functions on a finite domain `X`. -/
noncomputable def signCorr (f g : X → Bool) : ℝ :=
  (∑ x : X, if g x = f x then (1 : ℝ) else -1) / Fintype.card X

/-- Signed correlation equals `2 * agreement - 1`. -/
theorem signCorr_eq_two_mul_agree_sub_one [Nonempty X] (f g : X → Bool) :
    signCorr f g = 2 * ((#{x : X | g x = f x} : ℝ) / Fintype.card X) - 1 := by
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset X)) fun x => g x = f x
  rw [card_univ] at hsplit
  have hsplit' : (#{x : X | g x = f x} : ℝ) + #{x : X | ¬g x = f x} = Fintype.card X := by
    exact_mod_cast hsplit
  have hsum : (∑ x : X, if g x = f x then (1 : ℝ) else -1) =
      2 * (#{x : X | g x = f x} : ℝ) - Fintype.card X := by
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    linarith
  rw [signCorr, hsum, sub_div, mul_div_assoc, div_self hX.ne']

/-- Negating the predictor negates the signed correlation. -/
theorem signCorr_not_right (f g : X → Bool) :
    signCorr f (fun x => !g x) = -signCorr f g := by
  rw [signCorr, signCorr, ← neg_div, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  cases g x <;> cases f x <;> norm_num

/-- Two-sided correlation bound `|signCorr f g| ≤ 2 * ε` is equivalent to agreement at most
`1 / 2 + ε` for both `g` and its negation `!g`. -/
theorem abs_signCorr_le_iff [Nonempty X] (f g : X → Bool) (ε : ℝ) :
    |signCorr f g| ≤ 2 * ε ↔
      (#{x : X | g x = f x} : ℝ) / Fintype.card X ≤ 1 / 2 + ε ∧
      (#{x : X | (!g x) = f x} : ℝ) / Fintype.card X ≤ 1 / 2 + ε := by
  rw [abs_le]
  have h1 := signCorr_eq_two_mul_agree_sub_one f g
  have h2 := signCorr_eq_two_mul_agree_sub_one f (fun x => !g x)
  have hneg := signCorr_not_right f g
  constructor <;> intro h <;> constructor <;> linarith

/-- Two-sided strict correlation bound `|signCorr f g| < 2 * ε` is equivalent to strict agreement
less than `1 / 2 + ε` for both `g` and its negation `!g`. -/
theorem abs_signCorr_lt_iff [Nonempty X] (f g : X → Bool) (ε : ℝ) :
    |signCorr f g| < 2 * ε ↔
      (#{x : X | g x = f x} : ℝ) / Fintype.card X < 1 / 2 + ε ∧
      (#{x : X | (!g x) = f x} : ℝ) / Fintype.card X < 1 / 2 + ε := by
  rw [abs_lt]
  have h1 := signCorr_eq_two_mul_agree_sub_one f g
  have h2 := signCorr_eq_two_mul_agree_sub_one f (fun x => !g x)
  have hneg := signCorr_not_right f g
  constructor <;> intro h <;> constructor <;> linarith

/-- A *hard-core measure* of density `δ` for `f : X → Bool` against a predictor class `C` with
advantage `ε`: a `δ`-dense measure `M` on `X` on whose mass every `g ∈ C` agrees with `f` on at
most a `1 / 2 + ε` fraction. -/
structure IsHardCoreMeasureOn (f : X → Bool) (C : Set (X → Bool)) (δ ε : ℝ)
    (M : X → ℝ) : Prop where
  /-- The measure is `δ`-dense. -/
  dense : IsDenseMeasure δ M
  /-- Every predictor in `C` agrees with `f` on at most a `1 / 2 + ε` fraction of the mass. -/
  agree_le : ∀ g ∈ C, ∑ x with g x = f x, M x ≤ (1 / 2 + ε) * ∑ x, M x

/-- A *hard-core set* of density `δ` for `f : X → Bool` against a predictor class `C` with
advantage `ε`: a subset `H : Finset X` with `#H ≥ δ * |X|` on which every `g ∈ C` agrees with `f`
on at most a `1 / 2 + ε` fraction of `H`. -/
structure IsHardCoreSetOn (f : X → Bool) (C : Set (X → Bool)) (δ ε : ℝ)
    (H : Finset X) : Prop where
  /-- The set has density at least `δ`. -/
  card_ge : δ * Fintype.card X ≤ #H
  /-- Every predictor in `C` agrees with `f` on at most a `1 / 2 + ε` fraction of `H`. -/
  agree_le : ∀ g ∈ C, (#{x ∈ H | g x = f x} : ℝ) ≤ (1 / 2 + ε) * #H

/-- Hard-core sets on `X` are precisely hard-core measures taking `0`/`1` values. -/
theorem isHardCoreSetOn_iff_isHardCoreMeasureOn [DecidableEq X] {f : X → Bool}
    {C : Set (X → Bool)} {δ ε : ℝ} {H : Finset X} :
    IsHardCoreSetOn f C δ ε H ↔
      IsHardCoreMeasureOn f C δ ε (fun x => if x ∈ H then 1 else 0) := by
  have hsum : ∑ x : X, (if x ∈ H then (1 : ℝ) else 0) = #H := by simp
  have hagree (g : X → Bool) :
      ∑ x with g x = f x, (if x ∈ H then (1 : ℝ) else 0) = #{x ∈ H | g x = f x} := by
    rw [sum_boole, filter_filter]
    congr 2
    ext x
    simp [and_comm]
  constructor
  · intro h
    refine ⟨(isDenseMeasure_indicator_iff H).2 h.card_ge, fun g hg => ?_⟩
    rw [hsum, hagree]
    exact h.agree_le g hg
  · intro h
    refine ⟨(isDenseMeasure_indicator_iff H).1 h.dense, fun g hg => ?_⟩
    rw [← hsum, ← hagree]
    exact h.agree_le g hg

/-- Monotonicity of `IsHardCoreSetOn` in the class, density, and advantage. -/
theorem IsHardCoreSetOn.mono {f : X → Bool} {C C' : Set (X → Bool)} {δ δ' ε ε' : ℝ}
    {H : Finset X} (hH : IsHardCoreSetOn f C δ ε H) (hC : C' ⊆ C) (hδ : δ' ≤ δ) (hε : ε ≤ ε') :
    IsHardCoreSetOn f C' δ' ε' H where
  card_ge := (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans hH.card_ge
  agree_le g hg := (hH.agree_le g (hC hg)).trans (by gcongr)

/-- Bridge: on `BitString n`, `IsHardCoreMeasureOn` against De Morgan circuits of size `≤ s`
coincides with `Cslib.Circuits.Boolean.IsHardCoreMeasure`. -/
theorem isHardCoreMeasureOn_iff_isHardCoreMeasure {n s : ℕ} {f : BooleanFunction n} {δ ε : ℝ}
    {M : BitString n → ℝ} :
    IsHardCoreMeasureOn f {g | complexity interpretation (single g) ≤ s} δ ε M ↔
      IsHardCoreMeasure f s δ ε M := by
  have hcard : (Fintype.card (BitString n) : ℝ) = 2 ^ n := by
    rw [BitString.card]; push_cast; rfl
  constructor
  · rintro ⟨⟨hm, hd⟩, ha⟩
    exact ⟨hm, hcard ▸ hd, fun g hg => ha g hg⟩
  · rintro ⟨hm, hd, ha⟩
    exact ⟨⟨hm, hcard.symm ▸ hd⟩, fun g hg => ha g hg⟩

/-- Bridge: on `BitString n`, `IsHardCoreSetOn` against De Morgan circuits of size `≤ s`
coincides with `Cslib.Circuits.Boolean.IsHardCoreSet`. -/
theorem isHardCoreSetOn_iff_isHardCoreSet {n s : ℕ} {f : BooleanFunction n} {δ ε : ℝ}
    {H : Finset (BitString n)} :
    IsHardCoreSetOn f {g | complexity interpretation (single g) ≤ s} δ ε H ↔
      IsHardCoreSet f s δ ε H := by
  have hcard : (Fintype.card (BitString n) : ℝ) = 2 ^ n := by
    rw [BitString.card]; push_cast; rfl
  constructor
  · rintro ⟨hd, ha⟩
    exact ⟨hcard ▸ hd, fun g hg => ha g hg⟩
  · rintro ⟨hd, ha⟩
    exact ⟨hcard.symm ▸ hd, fun g hg => ha g hg⟩

/-- The class of threshold combinations `x ↦ threshold T k (g_0 x, ..., g_{T-1} x)` of `T`
predictors drawn from `C`. -/
def thresholdClass (C : Set (X → Bool)) (T : ℕ) : Set (X → Bool) :=
  {h | ∃ (g : Fin T → X → Bool) (k : ℕ), (∀ j, g j ∈ C) ∧
    h = fun x => threshold T k fun j => g j x}

/-- The class of strict-majority combinations `x ↦ strictMajority T (g_0 x, ..., g_{T-1} x)` of `T`
predictors drawn from `C`. -/
def strictMajorityClass (C : Set (X → Bool)) (T : ℕ) : Set (X → Bool) :=
  {h | ∃ g : Fin T → X → Bool, (∀ j, g j ∈ C) ∧
    h = fun x => strictMajority T fun j => g j x}

omit [Fintype X] in
/-- Every strict-majority combination belongs to `thresholdClass`. -/
theorem strictMajorityClass_subset_thresholdClass (C : Set (X → Bool)) (T : ℕ) :
    strictMajorityClass C T ⊆ thresholdClass C T := by
  rintro h ⟨g, hg, rfl⟩
  exact ⟨g, T / 2 + 1, hg, rfl⟩

/-- Every threshold combination of `T` De Morgan circuits of size at most `s` has De Morgan
circuit complexity at most `T * s + (2 + T * (2 * (T + 2)))`. -/
theorem complexity_le_of_mem_thresholdClass {n s T : ℕ} {h : BooleanFunction n}
    (hh : h ∈ thresholdClass {g : BooleanFunction n | complexity interpretation (single g) ≤ s} T) :
    complexity interpretation (single h) ≤ T * s + (2 + T * (2 * (T + 2))) := by
  rcases hh with ⟨g, k, hg, rfl⟩
  exact complexity_threshold_pi_le_of_le (j := k) g hg

end DenseMeasures

/-! ### : Impagliazzo's hard-core lemma via KL-projected multiplicative weights -/

section MWUBoosting

variable {X : Type*} [Fintype X]

/-- Finite Kullback–Leibler divergence `∑ x, u x * log (u x / p x)`, with `0 * log 0 = 0`. -/
private noncomputable def klDiv (u p : X → ℝ) : ℝ :=
  ∑ x : X, if u x = 0 then 0 else u x * Real.log (u x / p x)

/-- Gibbs' inequality: `klDiv u p ≥ 0` for probability distributions `u`, `p` with `p > 0`. -/
private theorem klDiv_nonneg {u p : X → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∑ x, u x = 1)
    (hp0 : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) : 0 ≤ klDiv u p := by
  have hterm (x : X) : u x - p x ≤ if u x = 0 then 0 else u x * Real.log (u x / p x) := by
    by_cases hux : u x = 0
    · simp only [hux, ite_true, zero_sub]
      linarith [hp0 x]
    · simp only [hux, ite_false]
      have hupos : 0 < u x := (hu0 x).lt_of_ne' hux
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hp0 x) hupos)
      have hmul := mul_le_mul_of_nonneg_left hlog hupos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hupos.ne'] at hmul
      have hlog_neg : -Real.log (u x / p x) = Real.log (p x / u x) := by
        rw [← Real.log_inv, inv_div]
      rw [← hlog_neg] at hmul
      linarith
  have hsum := sum_le_sum fun x (_ : x ∈ univ) => hterm x
  rw [sum_sub_distrib, hu1, hp1, sub_self] at hsum
  exact hsum

/-- Cap-and-scale KL projection onto the polytope of `δ`-smooth distributions: given any strictly
positive probability distribution `q` on a nonempty finite domain `X` and `0 < δ ≤ 1`, there
exists a scaling factor `c > 0` such that `p x = min (1 / (δ * |X|)) (c * q x)` is a strictly
positive `δ`-smooth probability distribution. -/
private theorem exists_capScale_projection [Nonempty X] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {q : X → ℝ} (hq0 : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1) :
    ∃ (c : ℝ) (p : X → ℝ), 0 < c ∧ (∀ x, 0 < p x) ∧ IsSmoothDist δ p ∧
      ∀ x, p x = min (1 / (δ * Fintype.card X)) (c * q x) := by
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  set U : ℝ := 1 / (δ * Fintype.card X) with hU_def
  have hU : 0 < U := by positivity
  let F : ℝ → ℝ := fun c => ∑ x : X, min U (c * q x)
  have hcont : Continuous F := by
    classical
    have hsum_cont : ∀ s : Finset X, Continuous fun c : ℝ => ∑ x ∈ s, min U (c * q x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa only [sum_empty] using continuous_const
      | insert a s ha ih =>
        have hstep : (fun c : ℝ => ∑ x ∈ insert a s, min U (c * q x)) =
            fun c : ℝ => min U (c * q a) + ∑ x ∈ s, min U (c * q x) :=
          funext fun c => sum_insert ha
        rw [hstep]
        exact (continuous_const.min (continuous_id.mul continuous_const)).add ih
    exact hsum_cont univ
  have hF1 : F 1 ≤ 1 := by
    calc F 1 = ∑ x : X, min U (1 * q x) := rfl
      _ ≤ ∑ x : X, q x := sum_le_sum fun x _ => by rw [one_mul]; exact min_le_right _ _
      _ = 1 := hq1
  obtain ⟨x₀, -, hx₀⟩ := exists_min_image univ q univ_nonempty
  have hqmin : 0 < q x₀ := hq0 x₀
  set cmax : ℝ := max 1 (U / q x₀)
  have hcmax1 : 1 ≤ cmax := le_max_left _ _
  have hFcmax : 1 ≤ F cmax := by
    have hge (x : X) : U ≤ cmax * q x := by
      have h1 : U / q x₀ ≤ cmax := le_max_right _ _
      calc U = U / q x₀ * q x₀ := (div_mul_cancel₀ U hqmin.ne').symm
        _ ≤ cmax * q x₀ := mul_le_mul_of_nonneg_right h1 hqmin.le
        _ ≤ cmax * q x := mul_le_mul_of_nonneg_left (hx₀ x (mem_univ x)) (by linarith)
    calc (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
      _ = Fintype.card X * U := by rw [hU_def]; field_simp
      _ = ∑ _x : X, U := by simp
      _ = ∑ x : X, min U (cmax * q x) := sum_congr rfl fun x _ => (min_eq_left (hge x)).symm
  obtain ⟨c, ⟨hc1, _⟩, hFc⟩ :=
    intermediate_value_Icc hcmax1 hcont.continuousOn ⟨hF1, hFcmax⟩
  have hcpos : 0 < c := by linarith
  refine ⟨c, fun x => min U (c * q x), hcpos, fun x => lt_min hU (mul_pos hcpos (hq0 x)),
    ⟨fun x => (lt_min hU (mul_pos hcpos (hq0 x))).le, hFc, fun x => ?_⟩, fun _ => rfl⟩
  calc δ * Fintype.card X * min U (c * q x)
      ≤ δ * Fintype.card X * U := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = 1 := by rw [hU_def]; field_simp

/-- Generalized Pythagorean inequality for cap-and-scale KL projection: projecting `q` onto the
`δ`-smooth polytope via `p x = min (1 / (δ * |X|)) (c * q x)` never increases `klDiv u ·` for any
`δ`-smooth distribution `u`. -/
private theorem klDiv_capScale_le [Nonempty X] {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    {u q p : X → ℝ} (hu : IsSmoothDist δ u) (hq0 : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1)
    (hp0 : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    (hcap : ∀ x, p x = min (1 / (δ * Fintype.card X)) (c * q x)) :
    klDiv u p ≤ klDiv u q := by
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  set U : ℝ := 1 / (δ * Fintype.card X) with hU_def
  have huU (x : X) : u x ≤ U := by
    rw [hU_def, le_div_iff₀ (mul_pos hδ hX), mul_comm]
    exact hu.le_inv_density x
  have hdiff : klDiv u q - klDiv u p = ∑ x : X, u x * Real.log (p x / q x) := by
    rw [klDiv, klDiv, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hux : u x = 0
    · simp [hux]
    · simp only [hux, ite_false, ← mul_sub]
      congr 1
      have hupos : 0 < u x := (hu.nonneg x).lt_of_ne' hux
      rw [← Real.log_div (div_pos hupos (hq0 x)).ne' (div_pos hupos (hp0 x)).ne']
      congr 1
      field_simp [hupos.ne', (hq0 x).ne', (hp0 x).ne']
  have hlog_split (x : X) :
      Real.log (p x / q x) = Real.log c - Real.log (c * q x / p x) := by
    have h1 : p x / q x = c / (c * q x / p x) := by
      field_simp [hc.ne', (hq0 x).ne', (hp0 x).ne']
    rw [h1, Real.log_div hc.ne' (div_pos (mul_pos hc (hq0 x)) (hp0 x)).ne']
  have hterm_le (x : X) :
      u x * Real.log (c * q x / p x) ≤ p x * Real.log (c * q x / p x) := by
    by_cases hle : c * q x ≤ U
    · have hpx : p x = c * q x := by rw [hcap x, min_eq_right hle]
      rw [hpx, div_self (mul_pos hc (hq0 x)).ne', Real.log_one, mul_zero, mul_zero]
    · push Not at hle
      have hpx : p x = U := by rw [hcap x, min_eq_left hle.le]
      have hgt : 1 < c * q x / p x := by
        rw [hpx, one_lt_div (by positivity : (0 : ℝ) < U)]
        exact hle
      exact mul_le_mul_of_nonneg_right (hpx ▸ huU x) (Real.log_pos hgt).le
  have hsum_le :
      ∑ x : X, u x * Real.log (c * q x / p x) ≤ ∑ x : X, p x * Real.log (c * q x / p x) :=
    sum_le_sum fun x _ => hterm_le x
  have hrhs : ∑ x : X, p x * Real.log (c * q x / p x) = Real.log c - klDiv p q := by
    have hkl : klDiv p q = ∑ x : X, p x * Real.log (p x / q x) :=
      sum_congr rfl fun x _ => by simp [(hp0 x).ne']
    rw [hkl, ← sub_eq_zero]
    have hcombine :
        (∑ x : X, p x * Real.log (c * q x / p x)) -
          (Real.log c - ∑ x : X, p x * Real.log (p x / q x)) =
        ∑ x : X, p x * (Real.log (c * q x / p x) + Real.log (p x / q x) - Real.log c) := by
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, hp1, one_mul]
      ring
    rw [hcombine]
    refine sum_eq_zero fun x _ => ?_
    have hmul : Real.log (c * q x / p x) + Real.log (p x / q x) = Real.log c := by
      rw [← Real.log_mul (div_pos (mul_pos hc (hq0 x)) (hp0 x)).ne'
        (div_pos (hp0 x) (hq0 x)).ne']
      congr 1
      field_simp [(hp0 x).ne', (hq0 x).ne']
    rw [hmul, sub_self, mul_zero]
  have hkl_pq : 0 ≤ klDiv p q := klDiv_nonneg (fun x => (hp0 x).le) hp1 hq0 hq1
  have hmain : klDiv u q - klDiv u p = Real.log c - ∑ x : X, u x * Real.log (c * q x / p x) := by
    rw [hdiff]
    simp_rw [hlog_split, mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hu.sum_eq_one, one_mul]
  linarith

/-- One multiplicative-weights (Hedge) update step on KL divergence: updating `p` to
`q x = p x * exp (-η * ℓ x) / Z` with `ℓ x ∈ [0, 1]` changes `klDiv u ·` by at most
`η * ⟨u, ℓ⟩ - η * ⟨p, ℓ⟩ + η ^ 2 / 2`. -/
private theorem klDiv_hedge_step_le [Nonempty X] {η : ℝ} (hη : 0 ≤ η)
    {u p ℓ : X → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∑ x, u x = 1)
    (hp0 : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    (hℓ : ∀ x, ℓ x ∈ Set.Icc (0 : ℝ) 1) :
    let Z := ∑ x : X, p x * Real.exp (-(η * ℓ x))
    let q := fun x => p x * Real.exp (-(η * ℓ x)) / Z
    (∀ x, 0 < q x) ∧ (∑ x, q x = 1) ∧
      klDiv u q ≤ klDiv u p + η * (∑ x, u x * ℓ x) - η * (∑ x, p x * ℓ x) + η ^ 2 / 2 := by
  intro Z q
  have hZpos : 0 < Z :=
    sum_pos (fun x _ => mul_pos (hp0 x) (Real.exp_pos _)) univ_nonempty
  have hq0 : ∀ x, 0 < q x := fun x => div_pos (mul_pos (hp0 x) (Real.exp_pos _)) hZpos
  have hq1 : ∑ x, q x = 1 := by
    simp only [q, ← sum_div]
    exact div_self hZpos.ne'
  refine ⟨hq0, hq1, ?_⟩
  have hstep : klDiv u q - klDiv u p = η * (∑ x, u x * ℓ x) + Real.log Z := by
    rw [klDiv, klDiv, ← sum_sub_distrib]
    have hpt (x : X) :
        (if u x = 0 then 0 else u x * Real.log (u x / q x)) -
          (if u x = 0 then 0 else u x * Real.log (u x / p x)) =
        u x * (η * ℓ x + Real.log Z) := by
      by_cases hux : u x = 0
      · simp [hux]
      · simp only [hux, ite_false, ← mul_sub]
        congr 1
        have hupos : 0 < u x := (hu0 x).lt_of_ne' hux
        rw [← Real.log_div (div_pos hupos (hq0 x)).ne' (div_pos hupos (hp0 x)).ne']
        have hratio : u x / q x / (u x / p x) = Z * Real.exp (η * ℓ x) := by
          simp only [q]
          rw [Real.exp_neg]
          field_simp [hupos.ne', (hp0 x).ne', hZpos.ne', (Real.exp_pos (η * ℓ x)).ne']
        rw [hratio, Real.log_mul hZpos.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm]
    rw [sum_congr rfl fun x _ => hpt x]
    simp only [mul_add, sum_add_distrib, ← sum_mul, hu1, one_mul, mul_left_comm _ η, ← mul_sum]
  have hZle : Z ≤ 1 - η * (∑ x, p x * ℓ x) + η ^ 2 / 2 := by
    calc Z = ∑ x : X, p x * Real.exp (-(η * ℓ x)) := rfl
      _ ≤ ∑ x : X, p x * (1 - η * ℓ x + (η * ℓ x) ^ 2 / 2) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (Real.exp_neg_le_one_sub_add_sq_div_two (mul_nonneg hη (hℓ x).1)) (hp0 x).le
      _ ≤ ∑ x : X, p x * (1 - η * ℓ x + η ^ 2 / 2) := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp0 x).le
          have hsq : (η * ℓ x) ^ 2 ≤ η ^ 2 := by
            rw [mul_pow]
            exact mul_le_of_le_one_right (sq_nonneg η) (pow_le_one₀ (hℓ x).1 (hℓ x).2)
          linarith
      _ = 1 - η * (∑ x, p x * ℓ x) + η ^ 2 / 2 := by
          simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, hp1,
            ← sum_mul, mul_left_comm _ η, ← mul_sum]
          ring
  have hlogZ : Real.log Z ≤ -η * (∑ x, p x * ℓ x) + η ^ 2 / 2 := by
    linarith [Real.log_le_sub_one_of_pos hZpos, hZle]
  linarith

/-- **Impagliazzo's hard-core lemma via KL-projected multiplicative weights** (general finite
domain). Let `0 < δ ≤ 1`, `0 < ε`, and `T > 0` with `2 * log (1 / δ) ≤ T * ε ^ 2`. If every
strict-majority combination of `T` predictors from `C` agrees with `f : X → Bool` on at most a
`1 - δ` fraction of `X`, then `f` has a `δ`-dense hard-core measure against `C` with advantage
`ε`. -/
theorem exists_isHardCoreMeasureOn_mwu [Nonempty X] {f : X → Bool} {C : Set (X → Bool)}
    {T : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hTpos : 0 < T)
    (hT : 2 * Real.log (1 / δ) ≤ T * ε ^ 2)
    (hf : ∀ h ∈ strictMajorityClass C T, (#{x : X | h x = f x} : ℝ) / Fintype.card X ≤ 1 - δ) :
    ∃ M : X → ℝ, IsHardCoreMeasureOn f C δ ε M := by
  classical
  by_contra hno
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  -- Maintain a strictly positive `δ`-smooth distribution at each boosting round.
  let State := {p : X → ℝ // (∀ x, 0 < p x) ∧ IsSmoothDist δ p}
  let init : State := ⟨fun _ => 1 / Fintype.card X, fun _ => by positivity,
    isSmoothDist_uniform hδ1⟩
  -- Against every `δ`-smooth distribution `p`, some `g ∈ C` achieves agreement `> 1 / 2 + ε`.
  have hstep_pred (st : State) :
      ∃ g : X → Bool, g ∈ C ∧ 1 / 2 + ε < ∑ x : X, st.1 x * (if g x = f x then (1 : ℝ) else 0) := by
    let M : X → ℝ := distToMeasure δ st.1
    have hMd : IsDenseMeasure δ M := st.2.2.isDenseMeasure_distToMeasure hδ.le
    have hMsum : ∑ x, M x = δ * Fintype.card X := st.2.2.sum_distToMeasure
    by_contra! hall
    refine hno ⟨M, hMd, fun g hg => ?_⟩
    have hle := hall g hg
    have hrew : ∑ x with g x = f x, M x =
        (δ * Fintype.card X) * ∑ x : X, st.1 x * (if g x = f x then (1 : ℝ) else 0) := by
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      simp only [M, distToMeasure, mul_ite, mul_one, mul_zero]
    rw [hrew, hMsum]
    nlinarith [mul_pos hδ hX]
  choose pred hpred_mem hpred_adv using hstep_pred
  -- One step of Hedge + cap-and-scale projection gives strict KL progress against every `u`.
  have hnext_exists (st : State) :
      ∃ st' : State, ∀ u : X → ℝ, IsSmoothDist δ u →
        klDiv u st'.1 - klDiv u st.1 <
          ε * (∑ x, u x * (if pred st x = f x then (1 : ℝ) else 0)) -
          (ε * (1 / 2 + ε) - ε ^ 2 / 2) := by
    let ℓ : X → ℝ := fun x => if pred st x = f x then 1 else 0
    have hℓ (x : X) : ℓ x ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [ℓ]; split_ifs <;> norm_num
    set Z := ∑ x : X, st.1 x * Real.exp (-(ε * ℓ x))
    let q : X → ℝ := fun x => st.1 x * Real.exp (-(ε * ℓ x)) / Z
    have hZpos : 0 < Z :=
      sum_pos (fun y _ => mul_pos (st.2.1 y) (Real.exp_pos _)) univ_nonempty
    have hq0 : ∀ x, 0 < q x := fun x => div_pos (mul_pos (st.2.1 x) (Real.exp_pos _)) hZpos
    have hq1 : ∑ x, q x = 1 := by
      simp only [q, ← sum_div]
      exact div_self hZpos.ne'
    obtain ⟨c, p', hcpos, hp'0, hp's, hp'cap⟩ := exists_capScale_projection hδ hδ1 hq0 hq1
    refine ⟨⟨p', hp'0, hp's⟩, fun u hu => ?_⟩
    have h1 := klDiv_capScale_le hδ hcpos hu hq0 hq1 hp'0 hp's.sum_eq_one hp'cap
    have h2 := (klDiv_hedge_step_le hε.le hu.nonneg hu.sum_eq_one st.2.1 st.2.2.sum_eq_one hℓ).2.2
    have hadv := hpred_adv st
    nlinarith
  choose nextState hnext_kl using hnext_exists
  -- Iterate `T` rounds starting from the uniform distribution.
  let stSeq : ℕ → State := Nat.rec init fun _ s => nextState s
  let gSeq : Fin T → X → Bool := fun t => pred (stSeq t.1)
  let hMaj : X → Bool := fun x => strictMajority T fun t : Fin T => gSeq t x
  have hMaj_mem : hMaj ∈ strictMajorityClass C T := ⟨gSeq, fun t => hpred_mem _, rfl⟩
  -- Let `B` be the error set of `hMaj`; by hardness, `#B ≥ δ * |X|`.
  set B : Finset X := univ.filter fun x => hMaj x ≠ f x with hB_def
  have hB_card : δ * Fintype.card X ≤ #B := by
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset X)) fun x => hMaj x = f x
    rw [card_univ] at hsplit
    have hsplit' : (#{x : X | hMaj x = f x} : ℝ) + #B = Fintype.card X := by
      exact_mod_cast hsplit
    have hbd := hf hMaj hMaj_mem
    rw [div_le_iff₀ hX] at hbd
    linarith
  have hBpos : (0 : ℝ) < #B := (mul_pos hδ hX).trans_le hB_card
  -- The uniform distribution `uB` on `B` is `δ`-smooth.
  let uB : X → ℝ := fun x => if x ∈ B then 1 / (#B : ℝ) else 0
  have huB : IsSmoothDist δ uB := by
    refine ⟨fun x => by dsimp only [uB]; split_ifs <;> positivity, ?_, fun x => ?_⟩
    · simp only [uB, sum_ite, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter,
        mul_one_div, div_self hBpos.ne', mul_zero, add_zero]
    · dsimp only [uB]
      split_ifs
      · rw [mul_one_div, div_le_one hBpos]
        exact hB_card
      · norm_num
  -- Initial KL divergence is at most `log (1 / δ)`.
  have hkl0 : klDiv uB (stSeq 0).1 ≤ Real.log (1 / δ) := by
    have hval : klDiv uB (stSeq 0).1 = Real.log (Fintype.card X / (#B : ℝ)) := by
      rw [klDiv]
      have hterm (x : X) :
          (if uB x = 0 then 0 else uB x * Real.log (uB x / (stSeq 0).1 x)) =
          if x ∈ B then (1 / (#B : ℝ)) * Real.log (Fintype.card X / (#B : ℝ)) else 0 := by
        by_cases hx : x ∈ B
        · have hinit0 : (stSeq 0).1 x = 1 / Fintype.card X := rfl
          have hu_val : uB x = 1 / (#B : ℝ) := by simp [uB, hx]
          have hu_ne : uB x ≠ 0 := by rw [hu_val]; positivity
          rw [ite_eq_right hu_ne, ite_eq_left hx, hu_val, hinit0]
          congr 2
          field_simp [hBpos.ne', hX.ne']
        · simp [uB, hx]
      rw [sum_congr rfl fun x _ => hterm x, sum_ite, sum_const, sum_const_zero, add_zero,
        filter_mem_eq_inter, univ_inter, nsmul_eq_mul, ← mul_assoc, mul_one_div,
        div_self hBpos.ne', one_mul]
    rw [hval]
    refine Real.log_le_log (div_pos hX hBpos) ?_
    rw [div_le_div_iff₀ hBpos hδ, one_mul, mul_comm]
    exact hB_card
  -- Telescope KL divergence strictly over `t ∈ range T`.
  have htelesc : klDiv uB (stSeq T).1 - klDiv uB (stSeq 0).1 <
      ε * (∑ t ∈ range T, ∑ x : X, uB x * (if pred (stSeq t) x = f x then (1 : ℝ) else 0)) -
      T * (ε * (1 / 2 + ε) - ε ^ 2 / 2) := by
    have hsum_lt := sum_lt_sum_of_nonempty (nonempty_range_iff.2 hTpos.ne')
      fun t _ => hnext_kl (stSeq t) uB huB
    rw [sum_range_sub (fun t => klDiv uB (stSeq t).1) T, sum_sub_distrib, ← mul_sum,
      sum_const, card_range, nsmul_eq_mul] at hsum_lt
    exact hsum_lt
  -- On every `x ∈ B`, at most `T / 2` of the `T` predictors agree with `f x`.
  have hvote_le (x : X) (hx : x ∈ B) :
      ∑ t ∈ range T, (if pred (stSeq t) x = f x then (1 : ℝ) else 0) ≤ (T : ℝ) / 2 := by
    have hne : strictMajority T (fun t : Fin T => gSeq t x) ≠ f x := (mem_filter.1 hx).2
    have hbad := le_card_ne_of_strictMajority_ne hne
    simp only [ne_eq] at hbad
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin T)))
      fun t => gSeq t x = f x
    simp only [card_univ, Fintype.card_fin] at hsplit
    have hgood_nat : 2 * #{t : Fin T | gSeq t x = f x} ≤ T := by omega
    have hgood_real : (#{t : Fin T | gSeq t x = f x} : ℝ) ≤ (T : ℝ) / 2 := by
      have : (2 : ℝ) * (#{t : Fin T | gSeq t x = f x} : ℝ) ≤ T := by exact_mod_cast hgood_nat
      linarith
    have hsum_eq : ∑ t ∈ range T, (if pred (stSeq t) x = f x then (1 : ℝ) else 0) =
        (#{t : Fin T | gSeq t x = f x} : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range, sum_boole]
    rw [hsum_eq]
    exact hgood_real
  -- Swap sums and average `hvote_le` over `uB`.
  have hdouble :
      ∑ t ∈ range T, ∑ x : X, uB x * (if pred (stSeq t) x = f x then (1 : ℝ) else 0) ≤
        (T : ℝ) / 2 := by
    rw [sum_comm]
    calc ∑ x : X, ∑ t ∈ range T, uB x * (if pred (stSeq t) x = f x then (1 : ℝ) else 0)
        = ∑ x : X, uB x * ∑ t ∈ range T, (if pred (stSeq t) x = f x then (1 : ℝ) else 0) :=
          sum_congr rfl fun x _ => (mul_sum ..).symm
      _ ≤ ∑ x : X, uB x * ((T : ℝ) / 2) := by
          refine sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ B
          · exact mul_le_mul_of_nonneg_left (hvote_le x hx) (huB.nonneg x)
          · simp [uB, hx]
      _ = (T : ℝ) / 2 := by rw [← sum_mul, huB.sum_eq_one, one_mul]
  have hklT : 0 ≤ klDiv uB (stSeq T).1 :=
    klDiv_nonneg huB.nonneg huB.sum_eq_one (stSeq T).2.1 (stSeq T).2.2.sum_eq_one
  nlinarith

/-- **Impagliazzo's hard-core lemma for De Morgan circuits via KL-projected multiplicative
weights.** If every De Morgan circuit of size at most `T * s + (2 + T * (2 * (T + 2)))` agrees with
`f` on at most a `1 - δ` fraction of `BitString n`, with `0 < δ ≤ 1`, `0 < ε`, `0 < T`, and
`2 * log (1 / δ) ≤ T * ε ^ 2`, then `f` has a `δ`-dense hard-core measure against circuits of size
`s` with advantage `ε`. -/
theorem exists_isHardCoreMeasure_mwu {n s T : ℕ} {f : BooleanFunction n} {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hTpos : 0 < T)
    (hT : 2 * Real.log (1 / δ) ≤ T * ε ^ 2)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ T * s + (2 + T * (2 * (T + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ) :
    ∃ M, IsHardCoreMeasure f s δ ε M := by
  have hcard : (Fintype.card (BitString n) : ℝ) = 2 ^ n := by
    rw [BitString.card]; push_cast; rfl
  obtain ⟨M, hM⟩ := exists_isHardCoreMeasureOn_mwu
    (C := {g : BooleanFunction n | complexity interpretation (single g) ≤ s})
    hδ hδ1 hε hTpos hT fun h hh => by
      rw [hcard]
      exact hf h (complexity_le_of_mem_thresholdClass
        (strictMajorityClass_subset_thresholdClass _ T hh))
  exact ⟨M, isHardCoreMeasureOn_iff_isHardCoreMeasure.1 hM⟩

/-- **Impagliazzo's hard-core lemma in set form via KL-projected multiplicative weights.** -/
theorem exists_isHardCoreSet_mwu {n s T : ℕ} {f : BooleanFunction n} {δ ε γ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hTpos : 0 < T)
    (hT : 2 * Real.log (1 / δ) ≤ T * ε ^ 2)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ T * s + (2 + T * (2 * (T + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ)
    (hcount : ((computableFunctions n s).ncard + 1) *
      Real.exp (-2 * (γ * δ * (1 - δ)) ^ 2 * 2 ^ n) < 1) :
    ∃ H, IsHardCoreSet f s δ (ε + 2 * γ) H := by
  obtain ⟨M, hM⟩ := exists_isHardCoreMeasure_mwu hδ hδ1.le hε hTpos hT hf
  exact hM.exists_isHardCoreSet hδ hδ1 hε.le hγ hγ1 hcount

end MWUBoosting

/-! ### : Optimal-density (`2 δ`) hard-core lemma via von Neumann minimax -/

section MinimaxOptimalDensity

variable {X : Type*} [Fintype X]

/-- Signed agreement vote `±1` of predictor `g` with `f` at `x`. -/
private def hcVote (f g : X → Bool) (x : X) : ℝ :=
  if g x = f x then 1 else -1

/-- Exact error probability of a uniformly random threshold cutoff `k ∈ [M - r + 1, M + r]`
applied to `2 * M` Boolean votes `v` against target bit `b`: it equals the clipped piecewise-linear
ramp `min 1 (max 0 ((r - (a - M)) / (2 * r)))` where `a` is the count of correct votes,
identically for both `b = true` and `b = false`. -/
private theorem avg_threshold_err_eq {M r : ℕ} (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (v : Fin (2 * M) → Bool) (b : Bool) :
    (∑ k ∈ Icc (M - r + 1) (M + r),
        if threshold (2 * M) k v ≠ b then (1 : ℝ) else 0) / (2 * (r : ℝ)) =
      min 1 (max 0 (((r : ℝ) - ((#{j : Fin (2 * M) | v j = b} : ℝ) - M)) / (2 * r))) := by
  set a := #{j : Fin (2 * M) | v j = b}
  have ha_le : a ≤ 2 * M := (card_le_univ _).trans_eq (Fintype.card_fin (2 * M))
  have hcount : #{k ∈ Icc (M - r + 1) (M + r) | threshold (2 * M) k v ≠ b} =
      min (2 * r) (M + r - a) := by
    cases b
    · -- `b = false`: `threshold (2 * M) k v ≠ false ↔ k ≤ weight v = 2 * M - a`
      have hwa : BitString.weight v + a = 2 * M := by
        have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * M))))
          fun j => v j = true
        simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hs
        exact hs
      have hset : (Icc (M - r + 1) (M + r)).filter (fun k => threshold (2 * M) k v ≠ false) =
          Icc (M - r + 1) (min (M + r) (2 * M - a)) := by
        ext k
        simp only [mem_filter, mem_Icc, ne_eq, Bool.not_eq_false, threshold_eq_true_iff, le_min_iff]
        omega
      rw [hset, Nat.card_Icc]
      omega
    · -- `b = true`: `threshold (2 * M) k v ≠ true ↔ a < k`
      have hwa : BitString.weight v = a := rfl
      have hset : (Icc (M - r + 1) (M + r)).filter (fun k => threshold (2 * M) k v ≠ true) =
          Icc (max (M - r + 1) (a + 1)) (M + r) := by
        ext k
        simp only [mem_filter, mem_Icc, ne_eq, threshold_eq_true_iff, hwa, max_le_iff]
        omega
      rw [hset, Nat.card_Icc]
      omega
  have hsum : (∑ k ∈ Icc (M - r + 1) (M + r),
      if threshold (2 * M) k v ≠ b then (1 : ℝ) else 0) = (min (2 * r) (M + r - a) : ℕ) := by
    rw [sum_boole, hcount]
  rw [hsum]
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.2 hr1
  by_cases h1 : M + r ≤ a
  · have hsub : M + r - a = 0 := Nat.sub_eq_zero_of_le h1
    rw [hsub, min_eq_right (Nat.zero_le _), Nat.cast_zero, zero_div]
    have hle : ((r : ℝ) - ((a : ℝ) - M)) / (2 * r) ≤ 0 := by
      have : (M : ℝ) + r ≤ a := by exact_mod_cast h1
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [max_eq_left hle, min_eq_right zero_le_one]
  · by_cases h2 : a ≤ M - r
    · have hge : 2 * r ≤ M + r - a := by omega
      rw [min_eq_left hge, Nat.cast_mul, Nat.cast_ofNat, div_self (by positivity)]
      have hgeR : 1 ≤ ((r : ℝ) - ((a : ℝ) - M)) / (2 * r) := by
        rw [one_le_div (by positivity)]
        have : (a : ℝ) + r ≤ M := by exact_mod_cast (by omega : a + r ≤ M)
        linarith
      rw [max_eq_right (zero_le_one.trans hgeR), min_eq_left hgeR]
    · have hmid : M + r - a ≤ 2 * r := by omega
      have hcast : ((M + r - a : ℕ) : ℝ) = (r : ℝ) - ((a : ℝ) - M) := by
        rw [Nat.cast_sub (by omega : a ≤ M + r), Nat.cast_add]; ring
      rw [min_eq_right hmid, hcast]
      have h0 : 0 ≤ ((r : ℝ) - ((a : ℝ) - M)) / (2 * r) := by
        rw [← hcast]; positivity
      have hle1 : ((r : ℝ) - ((a : ℝ) - M)) / (2 * r) ≤ 1 := by
        rw [div_le_one (by positivity), ← hcast]
        exact_mod_cast hmid
      rw [max_eq_right h0, min_eq_right hle1]

/-- Any real-valued function on a finite type `X` can be sorted in nondecreasing order by a
bijection `Fin |X| ≃ X`. -/
private theorem exists_monotone_equiv (s : X → ℝ) :
    ∃ e : Fin (Fintype.card X) ≃ X, Monotone (s ∘ e) := by
  let e₀ := (Fintype.equivFin X).symm
  let σ := Tuple.sort (s ∘ e₀)
  refine ⟨σ.trans e₀, fun i j hij => ?_⟩
  exact Tuple.monotone_sort (s ∘ e₀) hij

/-- Index type for extreme `μ`-mass measures on `X`, where `μ = m + α` with `m = ⌊μ⌋₊` and
`α ∈ [0, 1)`: each extreme point assigns weight `1` to an `m`-subset `H`, weight `α` to one
optional outside point `y ∉ H` (present iff `α > 0`), and `0` elsewhere. -/
private abbrev ExtremeIdx (X : Type*) (m : ℕ) (α : ℝ) :=
  {Hy : Finset X × Option X //
    #Hy.1 = m ∧ (∀ y, Hy.2 = some y → y ∉ Hy.1) ∧ (0 < α → Hy.2.isSome) ∧ (α = 0 → Hy.2 = none)}

/-- The weight vector of an extreme measure indexed by `(H, y?)`. -/
private def extremeWeight [DecidableEq X] (α : ℝ) (Hy : Finset X × Option X) (x : X) : ℝ :=
  if x ∈ Hy.1 then 1 else if Hy.2 = some x then α else 0

omit [Fintype X] in
private theorem extremeWeight_mem_Icc [DecidableEq X] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (Hy : Finset X × Option X) (x : X) : extremeWeight α Hy x ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [extremeWeight]
  split_ifs <;> constructor <;> linarith

private theorem sum_extremeWeight [DecidableEq X] {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α)
    (j : ExtremeIdx X m α) : ∑ x : X, extremeWeight α j.1 x = m + α := by
  rcases j with ⟨⟨H, opt⟩, hH, hnotmem, hpos, hzero⟩
  cases opt with
  | none =>
    have hα : α = 0 := by
      by_contra hne
      have := hpos (hα0.lt_of_ne' hne)
      simp at this
    simp only [extremeWeight, reduceCtorEq, ite_false, sum_boole, filter_mem_eq_inter, univ_inter,
      hH, hα, add_zero]
  | some y =>
    have hy : y ∉ H := hnotmem y rfl
    have hsplit : ∑ x : X, extremeWeight α (H, some y) x =
        (∑ x : X, if x ∈ H then (1 : ℝ) else 0) +
        (∑ x : X, if x = y then α else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      dsimp only [extremeWeight]
      by_cases hxH : x ∈ H
      · have hxy : x ≠ y := fun h => hy (h ▸ hxH)
        simp [hxH, hxy]
      · by_cases hxy : x = y
        · subst hxy
          simp [hy]
        · have hne : (some y : Option X) ≠ some x := fun h => hxy (Option.some.inj h).symm
          simp [hxH, hxy, hne]
    rw [hsplit, sum_boole, filter_mem_eq_inter, univ_inter, hH, sum_ite_eq' univ y]
    simp

private theorem nonempty_extremeIdx {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α)
    (hm : (m : ℝ) + α ≤ Fintype.card X) : Nonempty (ExtremeIdx X m α) := by
  by_cases hα : α = 0
  · have hm' : m ≤ #(univ : Finset X) := by
      rw [card_univ]
      have : (m : ℝ) ≤ Fintype.card X := by linarith
      exact_mod_cast this
    obtain ⟨H, -, hH⟩ := exists_subset_card_eq hm'
    exact ⟨⟨(H, none), hH, fun _ h => by simp at h, fun h => by linarith, fun _ => rfl⟩⟩
  · have hαpos : 0 < α := hα0.lt_of_ne' hα
    have hm1 : m + 1 ≤ #(univ : Finset X) := by
      rw [card_univ]
      have hlt : (m : ℝ) < Fintype.card X := by linarith
      have : m < Fintype.card X := by exact_mod_cast hlt
      omega
    obtain ⟨H', -, hH'⟩ := exists_subset_card_eq hm1
    have hne : H'.Nonempty := card_pos.1 (by omega)
    obtain ⟨y, hy⟩ := hne
    classical
    refine ⟨⟨(H'.erase y, some y), ?_, fun z hz => ?_, fun _ => rfl, fun h => absurd h hα⟩⟩
    · rw [card_erase_of_mem hy, hH']; omega
    · cases Option.some.inj hz
      exact notMem_erase y H'

/-- Pointwise upper bound on the clipped ramp `φ(y) = min 1 (max 0 ((r - y) / (2 * r)))` for
`y ≤ M`: decomposing by whether `y` exceeds a cutoff `B` with `r ≤ B`. -/
private theorem ramp_le_linear_add_excess {r M B y : ℝ} (hr : 0 < r) (hrB : r ≤ B)
    (hyM : y ≤ M) :
    min 1 (max 0 ((r - y) / (2 * r))) ≤
      (r - y) / (2 * r) + (B - r) / (2 * r) +
        (if B < y then (M - r) / (2 * r) else 0) := by
  have h2r : 0 < 2 * r := by positivity
  by_cases hyr : y ≤ r
  · have h1 : min 1 (max 0 ((r - y) / (2 * r))) ≤ (r - y) / (2 * r) :=
      (min_le_right _ _).trans (max_le (div_nonneg (by linarith) h2r.le) le_rfl)
    have h2 : 0 ≤ (B - r) / (2 * r) := div_nonneg (by linarith) h2r.le
    have h3 : 0 ≤ if B < y then (M - r) / (2 * r) else 0 := by
      split_ifs
      · exact div_nonneg (by linarith) h2r.le
      · exact le_rfl
    linarith
  · push Not at hyr
    have hneg : (r - y) / (2 * r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h2r.le
    rw [max_eq_left hneg, min_eq_right zero_le_one]
    by_cases hyB : B < y
    · rw [ite_eq_left hyB]
      have h1 : 0 ≤ (M - y) / (2 * r) := div_nonneg (by linarith) h2r.le
      have h2 : 0 ≤ (B - r) / (2 * r) := div_nonneg (by linarith) h2r.le
      have heq : (r - y) / (2 * r) + (M - r) / (2 * r) = (M - y) / (2 * r) := by ring
      linarith
    · push Not at hyB
      rw [ite_eq_right (not_lt.2 hyB), add_zero]
      have heq : (r - y) / (2 * r) + (B - r) / (2 * r) = (B - y) / (2 * r) := by ring
      rw [heq]
      exact div_nonneg (by linarith) h2r.le

/-- **Optimal-density (`2 δ`) Impagliazzo hard-core lemma via von Neumann minimax** (general
finite domain). Let `0 < δ ≤ 1 / 2`, `0 < ε < 1 / 2`, and `M : ℕ` satisfy `4 ≤ M * ε` and
`(1 / ε + 1 / (2 * δ)) * exp (-M * ε ^ 2 / 16) ≤ ε / 2`. If every threshold combination of `2 * M`
predictors from `C` agrees with `f : X → Bool` on at most a `1 - δ` fraction of `X`, then `f` has
a `(2 * δ)`-dense hard-core measure against `C` with advantage `ε`. -/
theorem exists_isHardCoreMeasureOn_minimax [Nonempty X] {f : X → Bool} {C : Set (X → Bool)}
    {M : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    (hMε : 4 ≤ (M : ℝ) * ε)
    (hMexp : (1 / ε + 1 / (2 * δ)) * Real.exp (-((M : ℝ) * ε ^ 2 / 16)) ≤ ε / 2)
    (hf : ∀ h ∈ thresholdClass C (2 * M),
      (#{x : X | h x = f x} : ℝ) / Fintype.card X ≤ 1 - δ) :
    ∃ μ : X → ℝ, IsHardCoreMeasureOn f C (2 * δ) ε μ := by
  classical
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hMpos : 0 < M := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hMε; linarith
  have hMR : (0 : ℝ) < M := Nat.cast_pos.2 hMpos
  -- If `C` is empty, the constant-1 measure is trivially `(2 * δ)`-dense and hard-core.
  by_cases hCempty : C = ∅
  · refine ⟨fun _ => 1, ⟨fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩, fun g hg => by simp [hCempty] at hg⟩
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    nlinarith
  obtain ⟨g₀, hg₀⟩ := Set.nonempty_iff_ne_empty.2 hCempty
  by_contra hno
  -- Set up the finite zero-sum game between `I = C` and extreme `(2 * δ)`-dense measures `J`.
  set mass : ℝ := 2 * δ * Fintype.card X with hmass_def
  have hmass_pos : 0 < mass := by positivity
  have hmass_le : mass ≤ Fintype.card X := by nlinarith
  set m : ℕ := ⌊mass⌋₊ with hm_def
  set α : ℝ := mass - m with hα_def
  have hα0 : 0 ≤ α := sub_nonneg.2 (Nat.floor_le hmass_pos.le)
  have hα1 : α < 1 := by
    have := Nat.lt_floor_add_one mass
    linarith
  have hmα : (m : ℝ) + α = mass := by ring
  let I := {g : X → Bool // g ∈ C}
  have : Nonempty I := ⟨⟨g₀, hg₀⟩⟩
  let J := ExtremeIdx X m α
  have : Nonempty J := nonempty_extremeIdx hα0 (hmα.le.trans hmass_le)
  -- Loss matrix `L i j = - (∑ x, extremeWeight α j.1 x * hcVote f i.1 x) / mass`.
  let L : I → J → ℝ := fun i j => -(∑ x : X, extremeWeight α j.1 x * hcVote f i.1 x) / mass
  -- Apply von Neumann's minimax theorem to `L`.
  obtain ⟨v, ⟨p, hp⟩, q, hq⟩ := Cslib.Probability.exists_isMinimaxValue L
  -- The mixed column strategy `q` induces a `(2 * δ)`-dense measure `Mq`.
  let Mq : X → ℝ := fun x => ∑ j : J, q.weights j * extremeWeight α j.1 x
  have hMq_dense : IsDenseMeasure (2 * δ) Mq :=
    IsDenseMeasure.convex q (fun j => extremeWeight α j.1) fun j =>
      ⟨fun x => extremeWeight_mem_Icc hα0 hα1.le j.1 x,
        by rw [sum_extremeWeight hα0 j, hmα, hmass_def]⟩
  have hMq_sum : ∑ x : X, Mq x = mass := by
    dsimp only [Mq]
    rw [sum_comm]
    calc ∑ j : J, ∑ x : X, q.weights j * extremeWeight α j.1 x
        = ∑ j : J, q.weights j * ∑ x : X, extremeWeight α j.1 x :=
          sum_congr rfl fun j _ => (mul_sum ..).symm
      _ = ∑ j : J, q.weights j * mass :=
          sum_congr rfl fun j _ => by rw [sum_extremeWeight hα0 j, hmα]
      _ = mass := by rw [← sum_mul, q.total_of_fintype, one_mul]
  -- Since no `(2 * δ)`-dense measure is hard-core, some `i₀ : I` beats `1 / 2 + ε` on `Mq`.
  have hex_i₀ : ∃ i₀ : I, (1 / 2 + ε) * mass < ∑ x with i₀.1 x = f x, Mq x := by
    by_contra! hall
    exact hno ⟨Mq, hMq_dense, fun g hg => hMq_sum.symm ▸ hall ⟨g, hg⟩⟩
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  -- Convert `hi₀` to `∑ j, q.weights j * L i₀ j < -(2 * ε)`, forcing `v < -(2 * ε)`.
  have hvote_sum (w : X → ℝ) (g : X → Bool) :
      ∑ x : X, w x * hcVote f g x = 2 * ∑ x with g x = f x, w x - ∑ x : X, w x := by
    have hsp := sum_filter_add_sum_filter_not univ (fun x => g x = f x) w
    have hv : ∑ x : X, w x * hcVote f g x =
        ∑ x with g x = f x, w x - ∑ x with ¬g x = f x, w x := by
      simp only [hcVote, mul_ite, mul_one, mul_neg, sum_ite, sum_neg_distrib, sub_eq_add_neg]
    linarith
  have hv_lt : v < -(2 * ε) := by
    have hq_i₀ : ∑ j : J, q.weights j * L i₀ j = -(∑ x : X, Mq x * hcVote f i₀.1 x) / mass := by
      simp only [L, Mq, mul_div_assoc', ← sum_div, mul_neg, sum_neg_distrib, sum_mul]
      congr 2
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    have hcorr_gt : 2 * ε * mass < ∑ x : X, Mq x * hcVote f i₀.1 x := by
      rw [hvote_sum Mq i₀.1, hMq_sum]; linarith
    have hlt : ∑ j : J, q.weights j * L i₀ j < -(2 * ε) := by
      rw [hq_i₀, div_lt_iff₀ hmass_pos]; linarith
    exact (hq i₀).trans_lt hlt
  -- Define pointwise expected vote `s x = ∑ i, p.weights i * hcVote f i.1 x ∈ [-1, 1]`.
  let s : X → ℝ := fun x => ∑ i : I, p.weights i * hcVote f i.1 x
  have hs_le_one (x : X) : s x ≤ 1 := by
    calc s x ≤ ∑ i : I, p.weights i * 1 :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (by dsimp only [hcVote]; split_ifs <;> norm_num) (p.weights_nonneg i)
      _ = 1 := by simp [p.total_of_fintype]
  have hp_corr (j : J) : 2 * ε * mass < ∑ x : X, extremeWeight α j.1 x * s x := by
    have hrew : ∑ i : I, p.weights i * L i j = -(∑ x : X, extremeWeight α j.1 x * s x) / mass := by
      simp only [L, s, mul_div_assoc', ← sum_div, mul_neg, sum_neg_distrib, mul_sum]
      congr 2
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring
    have hlt : -(∑ x : X, extremeWeight α j.1 x * s x) / mass < -(2 * ε) :=
      hrew ▸ (hp j).trans_lt hv_lt
    rw [div_lt_iff₀ hmass_pos] at hlt
    linarith
  -- Sample `2 * M` predictors i.i.d. from `p`.
  let pPMF : PMF I := Cslib.Probability.PMF.ofStdSimplex p
  let μprod : PMF (Fin (2 * M) → I) := Cslib.Probability.PMF.pi fun _ => pPMF
  have hpPMF_real (i : I) : (pPMF i).toReal = p.weights i :=
    Cslib.Probability.PMF.toReal_ofStdSimplex p i
  -- Expectation and Hoeffding bounds for the agreement count `a ω x = #{j | (ω j).1 x = f x}`.
  let agreeScore (x : X) (i : I) : ℝ := if i.1 x = f x then 1 else 0
  have hmean_one (x : X) : ∑ i : I, (pPMF i).toReal * agreeScore x i = (1 + s x) / 2 := by
    have hpt (i : I) : agreeScore x i = (1 + hcVote f i.1 x) / 2 := by
      dsimp only [agreeScore, hcVote]; split_ifs <;> norm_num
    simp_rw [hpPMF_real, hpt]
    calc ∑ i : I, p.weights i * ((1 + hcVote f i.1 x) / 2)
        = (∑ i : I, p.weights i + ∑ i : I, p.weights i * hcVote f i.1 x) / 2 := by
          rw [← sum_add_distrib, sum_div]
          refine sum_congr rfl fun i _ => by ring
      _ = (1 + s x) / 2 := by rw [p.total_of_fintype]
  have hmean_sum (x : X) :
      ∑ _j : Fin (2 * M), ∑ i : I, (pPMF i).toReal * agreeScore x i = (M : ℝ) * (1 + s x) := by
    simp only [hmean_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  have hscore_Icc (x : X) : ∀ (_ : Fin (2 * M)) (i : I), i ∈ pPMF.support →
      agreeScore x i ∈ Set.Icc (0 : ℝ) 1 := fun _ i _ => by
    dsimp only [agreeScore]; split_ifs <;> norm_num
  -- Order `X` by `s`.
  obtain ⟨e, he_mono⟩ := exists_monotone_equiv s
  -- Helper: from a randomized threshold distribution with expected errors `< δ * |X|`, obtain a
  -- contradiction with `hf`.
  have hcontra_of_expected_lt {K : Finset ℕ} (hKne : K.Nonempty)
      (hexp_lt : ∑ ω : Fin (2 * M) → I, (μprod ω).toReal *
        ((∑ k ∈ K, (#{x : X | threshold (2 * M) k (fun j => (ω j).1 x) ≠ f x} : ℝ)) / #K) <
          δ * Fintype.card X) : False := by
    obtain ⟨ω, -, hω⟩ := Convexity.StdSimplex.exists_mem_support_le_sum_mul
      (Cslib.Probability.PMF.toStdSimplex μprod)
      (fun ω => (∑ k ∈ K, (#{x : X | threshold (2 * M) k (fun j => (ω j).1 x) ≠ f x} : ℝ)) / #K)
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at hω
    simp only [Cslib.Probability.PMF.weights_toStdSimplex] at hω
    have hω_lt : (∑ k ∈ K, (#{x : X | threshold (2 * M) k (fun j => (ω j).1 x) ≠ f x} : ℝ)) / #K <
        δ * Fintype.card X := hω.trans_lt hexp_lt
    have hKpos : (0 : ℝ) < #K := Nat.cast_pos.2 hKne.card_pos
    rw [div_lt_iff₀ hKpos] at hω_lt
    have hnotall : ¬∀ k ∈ K, δ * Fintype.card X ≤
        (#{x : X | threshold (2 * M) k (fun j => (ω j).1 x) ≠ f x} : ℝ) := by
      intro hall
      have hge := sum_le_sum hall
      rw [sum_const, nsmul_eq_mul] at hge
      linarith
    push Not at hnotall
    obtain ⟨k, -, hk_lt⟩ := hnotall
    let h : X → Bool := fun x => threshold (2 * M) k fun j => (ω j).1 x
    have hh_mem : h ∈ thresholdClass C (2 * M) := ⟨fun j => (ω j).1, k, fun j => (ω j).2, rfl⟩
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset X)) fun x => h x = f x
    rw [card_univ] at hsplit
    have hsplit' : (#{x : X | h x = f x} : ℝ) + #{x : X | h x ≠ f x} = Fintype.card X := by
      exact_mod_cast hsplit
    have hbd := hf h hh_mem
    rw [div_le_iff₀ hX] at hbd
    linarith
  -- Split into `m = 0` (`2 * δ * |X| < 1`) and `1 ≤ m`.
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · -- Case `m = 0`: `α = 2 * δ * |X| > 0`, and every `x` has `s x > 2 * ε`.
    have hαpos : 0 < α := by rw [hm0, Nat.cast_zero, zero_add] at hmα; linarith
    have hs_gt (x : X) : 2 * ε < s x := by
      let j₀ : J := ⟨(∅, some x), by simp [hm0], fun _ _ => notMem_empty _,
        fun _ => rfl, fun h => absurd h hαpos.ne'⟩
      have h := hp_corr j₀
      have hsum : ∑ y : X, extremeWeight α j₀.1 y * s y = α * s x := by
        simp only [j₀, extremeWeight, notMem_empty, ite_false, Option.some.injEq]
        rw [sum_eq_single x]
        · simp
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro hx; exact absurd (mem_univ x) hx
      rw [hsum, ← hmα, hm0, Nat.cast_zero, zero_add] at h
      exact lt_of_mul_lt_mul_left (by linarith) hαpos.le
    -- Strict majority `k = M + 1` errs at `x` only if `a ω x ≤ M`, bounded by Hoeffding.
    have herr_x (x : X) :
        ∑ ω : Fin (2 * M) → I, (μprod ω).toReal *
          (if threshold (2 * M) (M + 1) (fun j => (ω j).1 x) ≠ f x then (1 : ℝ) else 0) ≤
          Real.exp (-((M : ℝ) * ε ^ 2 / 16)) := by
      have hsub : {ω : Fin (2 * M) → I | threshold (2 * M) (M + 1) (fun j => (ω j).1 x) ≠ f x} ⊆
          {ω | ∑ j : Fin (2 * M), agreeScore x (ω j) ≤
            (∑ j : Fin (2 * M), ∑ i : I, (pPMF i).toReal * agreeScore x i) -
              Fintype.card (Fin (2 * M)) * ε} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, hmean_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
          at hω ⊢
        have hsum_a : ∑ j : Fin (2 * M), agreeScore x (ω j) =
            (#{j : Fin (2 * M) | (ω j).1 x = f x} : ℝ) := by
          simp only [agreeScore, sum_boole]
        rw [hsum_a]
        have haM : #{j : Fin (2 * M) | (ω j).1 x = f x} ≤ M := by
          have hne : strictMajority (2 * M) (fun j => (ω j).1 x) ≠ f x := by
            simpa only [strictMajority, show 2 * M / 2 + 1 = M + 1 by omega] using hω
          have hbad := le_card_ne_of_strictMajority_ne hne
          simp only [ne_eq] at hbad
          have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * M))))
            fun j => (ω j).1 x = f x
          simp only [card_univ, Fintype.card_fin] at hsp
          omega
        have haM' : (#{j : Fin (2 * M) | (ω j).1 x = f x} : ℝ) ≤ M := by exact_mod_cast haM
        nlinarith only [haM', hs_gt x, hMR]
      have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
        (fun _ : Fin (2 * M) => pPMF) (fun _ => agreeScore x) (hscore_Icc x) hε.le
      have hprob :
          ∑ ω : Fin (2 * M) → I, (μprod ω).toReal *
            (if threshold (2 * M) (M + 1) (fun j => (ω j).1 x) ≠ f x then (1 : ℝ) else 0) =
          (μprod.toOuterMeasure
            {ω | threshold (2 * M) (M + 1) (fun j => (ω j).1 x) ≠ f x}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine sum_congr rfl fun ω _ => ?_
        by_cases h : threshold (2 * M) (M + 1) (fun j => (ω j).1 x) ≠ f x <;> simp [h]
      rw [hprob]
      refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μprod hsub).trans (hhoeff.trans ?_)
      simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg ε])
    -- Since `exp (-M * ε ^ 2 / 16) < δ`, averaging over `ω` with singleton `K = {M + 1}` fails.
    have hexp_lt_δ : Real.exp (-((M : ℝ) * ε ^ 2 / 16)) < δ := by
      have h1 : 1 / (2 * δ) * Real.exp (-((M : ℝ) * ε ^ 2 / 16)) < ε / 2 := by
        have hpos1 : 0 < 1 / ε * Real.exp (-((M : ℝ) * ε ^ 2 / 16)) := by positivity
        linarith
      have h2 : Real.exp (-((M : ℝ) * ε ^ 2 / 16)) < δ * ε := by
        have := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 2 * δ)
        rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
        linarith
      nlinarith
    refine hcontra_of_expected_lt (K := {M + 1}) (singleton_nonempty _) ?_
    simp only [sum_singleton, card_singleton, Nat.cast_one, div_one]
    have hswap :
        ∑ ω : Fin (2 * M) → I, (μprod ω).toReal *
          (#{x : X | threshold (2 * M) (M + 1) (fun j => (ω j).1 x) ≠ f x} : ℝ) =
        ∑ x : X, ∑ ω : Fin (2 * M) → I, (μprod ω).toReal *
          (if threshold (2 * M) (M + 1) (fun j => (ω j).1 x) ≠ f x then (1 : ℝ) else 0) := by
      simp_rw [← sum_boole, mul_sum]
      exact sum_comm
    rw [hswap]
    calc ∑ x : X, ∑ ω : Fin (2 * M) → I, (μprod ω).toReal *
            (if threshold (2 * M) (M + 1) (fun j => (ω j).1 x) ≠ f x then (1 : ℝ) else 0)
        ≤ ∑ _x : X, Real.exp (-((M : ℝ) * ε ^ 2 / 16)) := sum_le_sum fun x _ => herr_x x
      _ = Fintype.card X * Real.exp (-((M : ℝ) * ε ^ 2 / 16)) := by simp
      _ < δ * Fintype.card X := by nlinarith
  · -- Case `1 ≤ m`: extract unified cutoff `τ ∈ (2 * ε, 1]` and bottom `m`-subset `H`.
    have hm_le_card : m ≤ Fintype.card X := by
      have : (m : ℝ) ≤ Fintype.card X := by linarith
      exact_mod_cast this
    let H : Finset X := univ.filter fun x => (e.symm x).1 < m
    have hH_card : #H = m := by
      have hbij : #H = #{i : Fin (Fintype.card X) | i.1 < m} :=
        card_equiv e.symm fun x => by simp [H]
      rw [hbij]
      have hsub : (univ.filter fun i : Fin (Fintype.card X) => i.1 < m) =
          (range m).attach.map ⟨fun k => ⟨k.1, (mem_range.1 k.2).trans_le hm_le_card⟩,
            fun a b h => Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists, mem_range]
        constructor
        · intro hi; exact ⟨i.1, hi, rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact hk
      rw [hsub, card_map, card_attach, card_range]
    have hcut : ∃ τ : ℝ, 2 * ε < τ ∧ τ ≤ 1 ∧
        2 * ε * (m + α) < (∑ x ∈ H, s x) + α * τ ∧
        (∀ x ∈ H, s x ≤ τ) ∧ (∀ x ∉ H, τ ≤ s x) := by
      by_cases hαz : α = 0
      · have hm1 : m - 1 < Fintype.card X := by omega
        let idx : Fin (Fintype.card X) := ⟨m - 1, hm1⟩
        refine ⟨s (e idx), ?_, hs_le_one _, ?_, ?_, ?_⟩
        · let j₀ : J := ⟨(H, none), hH_card, fun _ h => by simp at h,
            fun h => by linarith, fun _ => rfl⟩
          have hj := hp_corr j₀
          have hsum : ∑ x : X, extremeWeight α j₀.1 x * s x = ∑ x ∈ H, s x := by
            simp only [j₀, extremeWeight, reduceCtorEq, ite_false, ite_mul, one_mul, zero_mul,
              sum_ite, sum_const_zero, add_zero, filter_mem_eq_inter, univ_inter]
          rw [hsum, ← hmα, hαz, add_zero] at hj
          have hle : ∑ x ∈ H, s x ≤ m * s (e idx) := by
            calc ∑ x ∈ H, s x ≤ ∑ _x ∈ H, s (e idx) := sum_le_sum fun x hx => by
                  have hlt : (e.symm x).1 ≤ m - 1 := by
                    have := (mem_filter.1 hx).2; omega
                  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
                    he_mono (show e.symm x ≤ idx from hlt)
              _ = m * s (e idx) := by rw [sum_const, hH_card, nsmul_eq_mul]
          have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hmpos
          nlinarith only [hj, hle, hmR]
        · let j₀ : J := ⟨(H, none), hH_card, fun _ h => by simp at h,
            fun h => by linarith, fun _ => rfl⟩
          have hj := hp_corr j₀
          have hsum : ∑ x : X, extremeWeight α j₀.1 x * s x = ∑ x ∈ H, s x := by
            simp only [j₀, extremeWeight, reduceCtorEq, ite_false, ite_mul, one_mul, zero_mul,
              sum_ite, sum_const_zero, add_zero, filter_mem_eq_inter, univ_inter]
          rw [hsum, ← hmα, hαz, add_zero] at hj
          rw [hαz, add_zero, zero_mul, add_zero]
          exact hj
        · intro x hx
          have hlt : (e.symm x).1 ≤ m - 1 := by have := (mem_filter.1 hx).2; omega
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
            he_mono (show e.symm x ≤ idx from hlt)
        · intro x hx
          have hge : m - 1 ≤ (e.symm x).1 := by
            have : ¬(e.symm x).1 < m := by simpa [H] using hx
            omega
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
            he_mono (show idx ≤ e.symm x from hge)
      · have hαpos : 0 < α := hα0.lt_of_ne' hαz
        have hm_lt : m < Fintype.card X := by
          have : (m : ℝ) < Fintype.card X := by linarith
          exact_mod_cast this
        let idx : Fin (Fintype.card X) := ⟨m, hm_lt⟩
        have hnotH : e idx ∉ H := by simp [H, idx]
        let j₀ : J := ⟨(H, some (e idx)), hH_card, fun z hz => by
          cases Option.some.inj hz; exact hnotH, fun _ => rfl, fun h => absurd h hαz⟩
        have hj := hp_corr j₀
        have hsum : ∑ x : X, extremeWeight α j₀.1 x * s x = (∑ x ∈ H, s x) + α * s (e idx) := by
          have hpt (x : X) : extremeWeight α j₀.1 x * s x =
              (if x ∈ H then s x else 0) + (if x = e idx then α * s (e idx) else 0) := by
            dsimp only [j₀, extremeWeight]
            by_cases hxH : x ∈ H
            · have hne : x ≠ e idx := fun h => hnotH (h ▸ hxH)
              simp [hxH, hne]
            · by_cases hxe : x = e idx
              · subst hxe; simp [hxH]
              · have hne : (some (e idx) : Option X) ≠ some x :=
                  fun h => hxe (Option.some.inj h).symm
                simp [hxH, hxe, hne]
          rw [sum_congr rfl fun x _ => hpt x, sum_add_distrib, sum_ite, sum_const_zero, add_zero,
            filter_mem_eq_inter, univ_inter, sum_ite_eq' univ (e idx)]
          simp
        rw [hsum, ← hmα] at hj
        have hleH : ∀ x ∈ H, s x ≤ s (e idx) := fun x hx => by
          have hlt : (e.symm x).1 ≤ m := le_of_lt (mem_filter.1 hx).2
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
            he_mono (show e.symm x ≤ idx from hlt)
        have hgeHc : ∀ x ∉ H, s (e idx) ≤ s x := fun x hx => by
          have hge : m ≤ (e.symm x).1 := by
            have : ¬(e.symm x).1 < m := by simpa [H] using hx
            omega
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
            he_mono (show idx ≤ e.symm x from hge)
        have hτgt : 2 * ε < s (e idx) := by
          have hle : ∑ x ∈ H, s x ≤ m * s (e idx) :=
            (sum_le_sum hleH).trans_eq (by rw [sum_const, hH_card, nsmul_eq_mul])
          have hpos : (0 : ℝ) < m + α := by linarith
          nlinarith
        exact ⟨s (e idx), hτgt, hs_le_one _, hj, hleH, hgeHc⟩
    obtain ⟨τ, hτ_gt, hτ_le, hH_corr, hH_le, hHc_ge⟩ := hcut
    -- Choose band half-width `r = ⌊M * (τ - ε / 4)⌋₊`.
    set γ : ℝ := ε / 4 with hγ_def
    have hγpos : 0 < γ := by positivity
    set r : ℕ := ⌊(M : ℝ) * (τ - γ)⌋₊ with hr_def
    have hr_le_real : (r : ℝ) ≤ M * (τ - γ) :=
      Nat.floor_le (by nlinarith only [hMR, hτ_gt, hγ_def, hε])
    have hr_gt_real : (M : ℝ) * (τ - γ) - 1 < r := by
      have := Nat.lt_floor_add_one ((M : ℝ) * (τ - γ))
      linarith only [this]
    have hMε_le_r : (M : ℝ) * ε ≤ r := by
      nlinarith only [hr_gt_real, hτ_gt, hγ_def, hMε, hMR]
    have hr1 : 1 ≤ r := by
      have : (1 : ℝ) ≤ r := by linarith only [hMε, hMε_le_r]
      exact_mod_cast this
    have hrM : r ≤ M := by
      have : (r : ℝ) ≤ M := by nlinarith only [hr_le_real, hτ_le, hγpos, hMR]
      exact_mod_cast this
    have hrpos : (0 : ℝ) < r := Nat.cast_pos.2 hr1
    set K : Finset ℕ := Icc (M - r + 1) (M + r) with hK_def
    have hKcard : #K = 2 * r := by
      rw [hK_def, Nat.card_Icc]; omega
    have hKne : K.Nonempty := card_pos.1 (by omega)
    -- Per-point expected ramp error under `μprod`.
    let ramp : ℝ → ℝ := fun y => min 1 (max 0 (((r : ℝ) - y) / (2 * r)))
    let Yfun : (Fin (2 * M) → I) → X → ℝ :=
      fun ω x => (∑ j : Fin (2 * M), agreeScore x (ω j)) - M
    -- Rewrite the per-point average threshold error as `ramp (Yfun ω x)`.
    have havg_eq (ω : Fin (2 * M) → I) (x : X) :
        (∑ k ∈ K, if threshold (2 * M) k (fun j => (ω j).1 x) ≠ f x then (1 : ℝ) else 0) /
          (#K : ℝ) = ramp (Yfun ω x) := by
      rw [hKcard, Nat.cast_mul, Nat.cast_ofNat]
      simpa only [ramp, Yfun, agreeScore, sum_boole] using
        avg_threshold_err_eq hr1 hrM (fun j => (ω j).1 x) (f x)
    -- Bound `𝔼_ω[ramp (Yfun ω x)]` for `x ∉ H` (`s x ≥ τ`): at most `exp (-M * ε ^ 2 / 16)`.
    have hexp_outside (x : X) (hx : x ∉ H) :
        ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * ramp (Yfun ω x) ≤
          Real.exp (-((M : ℝ) * ε ^ 2 / 16)) := by
      have hsx : τ ≤ s x := hHc_ge x hx
      have hsub : {ω : Fin (2 * M) → I | Yfun ω x < r} ⊆
          {ω | ∑ j : Fin (2 * M), agreeScore x (ω j) ≤
            (∑ j : Fin (2 * M), ∑ i : I, (pPMF i).toReal * agreeScore x i) -
              Fintype.card (Fin (2 * M)) * (γ / 2)} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Yfun, hmean_sum, Fintype.card_fin, Nat.cast_mul,
          Nat.cast_ofNat] at hω ⊢
        nlinarith only [hω, hr_le_real, hsx, hMR]
      have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
        (fun _ : Fin (2 * M) => pPMF) (fun _ => agreeScore x) (hscore_Icc x)
        (by positivity : 0 ≤ γ / 2)
      have hpt (ω : Fin (2 * M) → I) :
          ramp (Yfun ω x) ≤ if Yfun ω x < r then (1 : ℝ) else 0 := by
        dsimp only [ramp]
        split_ifs with hlt
        · exact min_le_left _ _
        · push Not at hlt
          have hneg : ((r : ℝ) - Yfun ω x) / (2 * r) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith only [hlt]) (by positivity)
          rw [max_eq_left hneg, min_eq_right zero_le_one]
      have hsum_ind :
          ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * (if Yfun ω x < r then (1 : ℝ) else 0) =
            (μprod.toOuterMeasure {ω | Yfun ω x < r}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine sum_congr rfl fun ω _ => ?_
        by_cases h : Yfun ω x < r <;> simp [h]
      calc ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * ramp (Yfun ω x)
          ≤ ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * (if Yfun ω x < r then (1 : ℝ) else 0) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) ENNReal.toReal_nonneg
        _ = (μprod.toOuterMeasure {ω | Yfun ω x < r}).toReal := hsum_ind
        _ ≤ (μprod.toOuterMeasure _).toReal :=
            Cslib.Probability.PMF.toOuterMeasure_toReal_mono μprod hsub
        _ ≤ Real.exp (-2 * Fintype.card (Fin (2 * M)) * (γ / 2) ^ 2) := hhoeff
        _ = Real.exp (-((M : ℝ) * ε ^ 2 / 16)) := by
            congr 1; simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, hγ_def]; ring
    -- Bound `𝔼_ω[ramp (Yfun ω x)]` for `x ∈ H` (`s x ≤ τ`).
    have hexp_inside (x : X) (hx : x ∈ H) :
        ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * ramp (Yfun ω x) ≤
          ((r : ℝ) - M * s x) / (2 * r) + (2 * M * γ + 1) / (2 * r) +
            (M : ℝ) / (2 * r) * Real.exp (-((M : ℝ) * ε ^ 2 / 16)) := by
      have hsx : s x ≤ τ := hH_le x hx
      set B : ℝ := M * (τ + γ) with hB_def
      have hrB : (r : ℝ) ≤ B := by nlinarith only [hr_le_real, hγpos, hMR, hB_def]
      -- Cap `B' = min B M` so `r ≤ B' ≤ M` holds even when `τ + γ > 1`.
      set B' : ℝ := min B M with hB'_def
      have hrB' : (r : ℝ) ≤ B' := le_min hrB (by exact_mod_cast hrM)
      have hB'_sub : B' - r ≤ 2 * M * γ + 1 := by
        have h1 : B' ≤ B := min_le_left _ _
        linarith only [h1, hr_gt_real, hB_def]
      have hY_le (ω : Fin (2 * M) → I) : Yfun ω x ≤ M := by
        have h1 : ∑ j : Fin (2 * M), agreeScore x (ω j) ≤ 2 * M := by
          calc ∑ j : Fin (2 * M), agreeScore x (ω j)
              ≤ ∑ _j : Fin (2 * M), (1 : ℝ) :=
                sum_le_sum fun j _ => by dsimp only [agreeScore]; split_ifs <;> norm_num
            _ = 2 * M := by simp
        dsimp only [Yfun]; linarith only [h1]
      have hpt (ω : Fin (2 * M) → I) :
          ramp (Yfun ω x) ≤
            ((r : ℝ) - Yfun ω x) / (2 * r) + (2 * M * γ + 1) / (2 * r) +
              (M : ℝ) / (2 * r) * (if B < Yfun ω x then (1 : ℝ) else 0) := by
        have hbase := ramp_le_linear_add_excess hrpos hrB' (hY_le ω)
        have h1 : (B' - r) / (2 * r) ≤ (2 * M * γ + 1) / (2 * r) :=
          div_le_div_of_nonneg_right hB'_sub (by positivity)
        have h2 : (if B' < Yfun ω x then ((M : ℝ) - r) / (2 * r) else 0) ≤
            (M : ℝ) / (2 * r) * (if B < Yfun ω x then (1 : ℝ) else 0) := by
          by_cases hBy : B < Yfun ω x
          · have hB'y : B' < Yfun ω x := (min_le_left _ _).trans_lt hBy
            rw [ite_eq_left hB'y, ite_eq_left hBy, mul_one]
            exact div_le_div_of_nonneg_right (by linarith only [hrpos]) (by positivity)
          · push Not at hBy
            have hnotB' : ¬B' < Yfun ω x := by
              rw [not_lt]; exact le_min hBy (hY_le ω)
            rw [ite_eq_right hnotB', ite_eq_right (not_lt.2 hBy), mul_zero]
        linarith only [hbase, h1, h2]
      have hEY : ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * Yfun ω x = M * s x := by
        simp only [Yfun, mul_sub, sum_sub_distrib, ← sum_mul, Cslib.Probability.PMF.sum_toReal,
          one_mul]
        have hpi := Cslib.Probability.PMF.sum_pi_mul_sum (fun _ : Fin (2 * M) => pPMF)
          (fun _ => agreeScore x)
        rw [hpi, hmean_sum]
        ring
      have htail :
          ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * (if B < Yfun ω x then (1 : ℝ) else 0) ≤
            Real.exp (-((M : ℝ) * ε ^ 2 / 16)) := by
        have hsub : {ω : Fin (2 * M) → I | B < Yfun ω x} ⊆
            {ω | (∑ j : Fin (2 * M), ∑ i : I, (pPMF i).toReal * agreeScore x i) +
              Fintype.card (Fin (2 * M)) * (γ / 2) ≤ ∑ j : Fin (2 * M), agreeScore x (ω j)} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq, Yfun, hmean_sum, Fintype.card_fin, Nat.cast_mul,
            Nat.cast_ofNat, hB_def] at hω ⊢
          nlinarith only [hω, hsx, hMR]
        have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul
          (fun _ : Fin (2 * M) => pPMF) (fun _ => agreeScore x) (hscore_Icc x)
          (by positivity : 0 ≤ γ / 2)
        have hsum_ind :
            ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * (if B < Yfun ω x then (1 : ℝ) else 0) =
              (μprod.toOuterMeasure {ω | B < Yfun ω x}).toReal := by
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          refine sum_congr rfl fun ω _ => ?_
          by_cases h : B < Yfun ω x <;> simp [h]
        rw [hsum_ind]
        refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μprod hsub).trans (hhoeff.trans ?_)
        refine le_of_eq ?_
        congr 1; simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, hγ_def]; ring
      calc ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * ramp (Yfun ω x)
          ≤ ∑ ω : Fin (2 * M) → I, (μprod ω).toReal *
              (((r : ℝ) - Yfun ω x) / (2 * r) + (2 * M * γ + 1) / (2 * r) +
                (M : ℝ) / (2 * r) * (if B < Yfun ω x then (1 : ℝ) else 0)) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) ENNReal.toReal_nonneg
        _ = ((r : ℝ) - M * s x) / (2 * r) + (2 * M * γ + 1) / (2 * r) +
              (M : ℝ) / (2 * r) *
                ∑ ω : Fin (2 * M) → I,
                  (μprod ω).toReal * (if B < Yfun ω x then (1 : ℝ) else 0) := by
            have h1 : ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * (((r : ℝ) - Yfun ω x) / (2 * r)) =
                ((r : ℝ) - M * s x) / (2 * r) := by
              have hrew (ω : Fin (2 * M) → I) :
                  (μprod ω).toReal * (((r : ℝ) - Yfun ω x) / (2 * r)) =
                    (μprod ω).toReal * (1 / 2) - (1 / (2 * r)) * ((μprod ω).toReal * Yfun ω x) := by
                field_simp [hrpos.ne']
              rw [sum_congr rfl fun ω _ => hrew ω, sum_sub_distrib, ← sum_mul,
                Cslib.Probability.PMF.sum_toReal, one_mul, ← mul_sum, hEY]
              field_simp [hrpos.ne']
            simp only [mul_add, sum_add_distrib, ← sum_mul, Cslib.Probability.PMF.sum_toReal,
              one_mul, mul_left_comm _ ((M : ℝ) / (2 * r)), ← mul_sum, h1]
        _ ≤ ((r : ℝ) - M * s x) / (2 * r) + (2 * M * γ + 1) / (2 * r) +
              (M : ℝ) / (2 * r) * Real.exp (-((M : ℝ) * ε ^ 2 / 16)) := by
            gcongr
    -- Sum expected errors over `X = H ∪ Hᶜ` and verify total expected errors `< δ * |X|`.
    refine hcontra_of_expected_lt hKne ?_
    have hswap :
        ∑ ω : Fin (2 * M) → I, (μprod ω).toReal *
          ((∑ k ∈ K, (#{x : X | threshold (2 * M) k (fun j => (ω j).1 x) ≠ f x} : ℝ)) / #K) =
        ∑ x : X, ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * ramp (Yfun ω x) := by
      have hinner (ω : Fin (2 * M) → I) :
          (∑ k ∈ K, (#{x : X | threshold (2 * M) k (fun j => (ω j).1 x) ≠ f x} : ℝ)) / #K =
            ∑ x : X, ramp (Yfun ω x) := by
        simp_rw [← havg_eq ω, ← sum_div]
        congr 1
        simp_rw [← sum_boole]
        exact sum_comm
      simp_rw [hinner, mul_sum]
      exact sum_comm
    rw [hswap, ← sum_add_sum_compl H]
    set E := Real.exp (-((M : ℝ) * ε ^ 2 / 16))
    have hEpos : 0 < E := Real.exp_pos _
    have hcompl_card : (#Hᶜ : ℝ) = Fintype.card X - m := by
      rw [card_compl, hH_card, Nat.cast_sub hm_le_card]
    have hsum_out :
        ∑ x ∈ Hᶜ, ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * ramp (Yfun ω x) ≤
          (Fintype.card X - m) * E := by
      calc ∑ x ∈ Hᶜ, ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * ramp (Yfun ω x)
          ≤ ∑ _x ∈ Hᶜ, E := sum_le_sum fun x hx => hexp_outside x (mem_compl.1 hx)
        _ = (Fintype.card X - m) * E := by rw [sum_const, nsmul_eq_mul, hcompl_card]
    have hsum_in :
        ∑ x ∈ H, ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * ramp (Yfun ω x) ≤
          (m : ℝ) / 2 - (M : ℝ) / (2 * r) * (∑ x ∈ H, s x) +
            m * ((2 * M * γ + 1) / (2 * r)) + m * ((M : ℝ) / (2 * r) * E) := by
      calc ∑ x ∈ H, ∑ ω : Fin (2 * M) → I, (μprod ω).toReal * ramp (Yfun ω x)
          ≤ ∑ x ∈ H, (((r : ℝ) - M * s x) / (2 * r) + (2 * M * γ + 1) / (2 * r) +
              (M : ℝ) / (2 * r) * E) := sum_le_sum fun x hx => hexp_inside x hx
        _ = (m : ℝ) / 2 - (M : ℝ) / (2 * r) * (∑ x ∈ H, s x) +
              m * ((2 * M * γ + 1) / (2 * r)) + m * ((M : ℝ) / (2 * r) * E) := by
            have hlin : ∑ x ∈ H, ((r : ℝ) - M * s x) / (2 * r) =
                (m : ℝ) / 2 - (M : ℝ) / (2 * r) * (∑ x ∈ H, s x) := by
              have hpt (x : X) : ((r : ℝ) - M * s x) / (2 * r) =
                  1 / 2 - (M : ℝ) / (2 * r) * s x := by
                field_simp [hrpos.ne']
              rw [sum_congr rfl fun x _ => hpt x, sum_sub_distrib, sum_const, hH_card, nsmul_eq_mul,
                ← mul_sum]
              ring
            rw [sum_add_distrib, sum_add_distrib, hlin, sum_const, sum_const, hH_card,
              nsmul_eq_mul, nsmul_eq_mul]
    -- Combine both parts using `hH_corr`, `hMε_le_r`, `hMε`, and `hMexp`.
    have hMdiv_ge : 1 ≤ (M : ℝ) / r := by
      rw [one_le_div hrpos]; exact_mod_cast hrM
    have hMdiv_le : (M : ℝ) / (2 * r) ≤ 1 / (2 * ε) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hMε_le_r]
    have hcorr_part :
        (m : ℝ) / 2 - (M : ℝ) / (2 * r) * (∑ x ∈ H, s x) <
          δ * Fintype.card X - ((M : ℝ) * ε / r) * (m + α) +
            α * ((M * γ + 1) / (2 * r)) := by
      have h1 : (M : ℝ) / (2 * r) * (2 * ε * (m + α) - α * τ) <
          (M : ℝ) / (2 * r) * (∑ x ∈ H, s x) :=
        mul_lt_mul_of_pos_left (by linarith only [hH_corr]) (by positivity)
      have h2 : α * ((M * τ - r) / (2 * r)) ≤ α * ((M * γ + 1) / (2 * r)) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) hα0
        linarith only [hr_gt_real]
      have hid : (m : ℝ) / 2 - (M : ℝ) / (2 * r) * (2 * ε * (m + α) - α * τ) =
          (m + α) / 2 - ((M : ℝ) * ε / r) * (m + α) + α * ((M * τ - r) / (2 * r)) := by
        field_simp [hrpos.ne']; ring
      have hmass_half : ((m : ℝ) + α) / 2 = δ * Fintype.card X := by linarith only [hmα, hmass_def]
      linarith only [h1, h2, hid, hmass_half]
    have hmid_part :
        α * ((M * γ + 1) / (2 * r)) + m * ((2 * M * γ + 1) / (2 * r)) ≤
          (3 / 8) * ((M : ℝ) * ε / r) * (m + α) := by
      have h1 : α * ((M * γ + 1) / (2 * r)) ≤ α * ((2 * M * γ + 1) / (2 * r)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by nlinarith only [hMR, hγpos]) (by positivity)) hα0
      have h2 : (2 * M * γ + 1) / (2 * r) ≤ (3 / 8) * ((M : ℝ) * ε / r) := by
        rw [div_le_iff₀ (by positivity)]
        have hrew : (3 / 8) * ((M : ℝ) * ε / r) * (2 * r) = 3 / 4 * (M * ε) := by
          field_simp [hrpos.ne']; ring
        rw [hrew, hγ_def]
        linarith only [hMε]
      have h3 : (m + α) * ((2 * M * γ + 1) / (2 * r)) ≤
          (m + α) * ((3 / 8) * ((M : ℝ) * ε / r)) :=
        mul_le_mul_of_nonneg_left h2 (by linarith only [hmα, hmass_pos])
      linarith only [h1, h3]
    have htail_part :
        m * ((M : ℝ) / (2 * r) * E) + (Fintype.card X - m) * E ≤
          (ε / 2) * (m + α) := by
      have hmα_nn : (0 : ℝ) ≤ m + α := by linarith only [hmα, hmass_pos]
      have hcoeff : (m : ℝ) * ((M : ℝ) / (2 * r)) + (Fintype.card X - m) ≤
          (m + α) * (1 / ε + 1 / (2 * δ)) := by
        have h1 : (m : ℝ) * ((M : ℝ) / (2 * r)) ≤ (m + α) * (1 / ε) := by
          have hmle : (m : ℝ) ≤ m + α := by linarith only [hα0]
          have hhalf : 1 / (2 * ε) ≤ 1 / ε := by
            rw [div_le_div_iff₀ (by positivity) hε]; linarith only [hε]
          calc (m : ℝ) * ((M : ℝ) / (2 * r)) ≤ (m + α) * (1 / (2 * ε)) :=
                mul_le_mul hmle hMdiv_le (by positivity) hmα_nn
            _ ≤ (m + α) * (1 / ε) := mul_le_mul_of_nonneg_left hhalf hmα_nn
        have h2 : (Fintype.card X : ℝ) - m ≤ (m + α) * (1 / (2 * δ)) := by
          have hcard_eq : (Fintype.card X : ℝ) = (m + α) * (1 / (2 * δ)) := by
            rw [hmα, hmass_def]; field_simp [hδ.ne']
          linarith only [hcard_eq, Nat.cast_nonneg (α := ℝ) m]
        linarith only [h1, h2]
      calc (m : ℝ) * ((M : ℝ) / (2 * r) * E) + (Fintype.card X - m) * E
          = ((m : ℝ) * ((M : ℝ) / (2 * r)) + (Fintype.card X - m)) * E := by ring
        _ ≤ (m + α) * (1 / ε + 1 / (2 * δ)) * E :=
            mul_le_mul_of_nonneg_right hcoeff hEpos.le
        _ = (m + α) * ((1 / ε + 1 / (2 * δ)) * E) := by ring
        _ ≤ (m + α) * (ε / 2) := mul_le_mul_of_nonneg_left hMexp hmα_nn
        _ = (ε / 2) * (m + α) := by ring
    have hslack : (ε / 2) * (m + α) ≤ (5 / 8) * ((M : ℝ) * ε / r) * (m + α) := by
      have hpos_mα : 0 ≤ (m : ℝ) + α := by linarith only [hmα, hmass_pos]
      have hge : ε / 2 ≤ (5 / 8) * ((M : ℝ) * ε / r) := by
        have h1 : ε ≤ (M : ℝ) * ε / r := by
          rw [mul_div_right_comm]; exact le_mul_of_one_le_left hε.le hMdiv_ge
        linarith only [h1, hε]
      exact mul_le_mul_of_nonneg_right hge hpos_mα
    linarith only [hsum_in, hsum_out, hcorr_part, hmid_part, htail_part, hslack]

/-- **Optimal-density (`2 δ`) Impagliazzo hard-core lemma for De Morgan circuits via von Neumann
minimax.** If every De Morgan circuit of size at most
`(2 * M) * s + (2 + (2 * M) * (2 * (2 * M + 2)))` agrees with `f` on at most a `1 - δ` fraction
of `BitString n`, where `0 < δ ≤ 1 / 2`, `0 < ε < 1 / 2`, `4 ≤ M * ε`, and
`(1 / ε + 1 / (2 * δ)) * exp (-M * ε ^ 2 / 16) ≤ ε / 2`, then `f` has a **`(2 * δ)`-dense**
hard-core measure against circuits of size `s` with advantage `ε`. -/
theorem exists_isHardCoreMeasure_two_mul_minimax {n s M : ℕ} {f : BooleanFunction n} {δ ε : ℝ}
    (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    (hMε : 4 ≤ (M : ℝ) * ε)
    (hMexp : (1 / ε + 1 / (2 * δ)) * Real.exp (-((M : ℝ) * ε ^ 2 / 16)) ≤ ε / 2)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ (2 * M) * s + (2 + (2 * M) * (2 * (2 * M + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ) :
    ∃ μ, IsHardCoreMeasure f s (2 * δ) ε μ := by
  have hcard : (Fintype.card (BitString n) : ℝ) = 2 ^ n := by
    rw [BitString.card]; push_cast; rfl
  obtain ⟨μ, hμ⟩ := exists_isHardCoreMeasureOn_minimax
    (C := {g : BooleanFunction n | complexity interpretation (single g) ≤ s})
    hδ hδhalf hε hεhalf hMε hMexp fun h hh => by
      rw [hcard]
      exact hf h (complexity_le_of_mem_thresholdClass hh)
  exact ⟨μ, isHardCoreMeasureOn_iff_isHardCoreMeasure.1 hμ⟩

/-- **Logarithmic sample-size form of the optimal-density (`2 δ`) minimax hard-core lemma**:
`M ≥ max (4 / ε) ((16 / ε ^ 2) * log (2 * (1 / ε + 1 / (2 * δ)) / ε))` suffices. -/
theorem exists_isHardCoreMeasure_two_mul_minimax_of_log {n s M : ℕ} {f : BooleanFunction n}
    {δ ε : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    (hMε : 4 / ε ≤ M)
    (hMlog : 16 / ε ^ 2 * Real.log (2 * (1 / ε + 1 / (2 * δ)) / ε) ≤ M)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ (2 * M) * s + (2 + (2 * M) * (2 * (2 * M + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ) :
    ∃ μ, IsHardCoreMeasure f s (2 * δ) ε μ := by
  refine exists_isHardCoreMeasure_two_mul_minimax hδ hδhalf hε hεhalf ?_ ?_ hf
  · exact (div_le_iff₀ hε).1 hMε
  · have h := Real.mul_exp_neg_le_of_log (c := 1 / ε + 1 / (2 * δ)) (K := 1 / ε + 1 / (2 * δ))
      (n := (M : ℝ)) (a := ε ^ 2 / 16) (δ := ε / 2) le_rfl (by positivity) (by positivity)
      (by positivity) (by
        have h1 : (1 / ε + 1 / (2 * δ)) / (ε / 2) = 2 * (1 / ε + 1 / (2 * δ)) / ε := by ring
        have h2 : Real.log (2 * (1 / ε + 1 / (2 * δ)) / ε) / (ε ^ 2 / 16) =
            16 / ε ^ 2 * Real.log (2 * (1 / ε + 1 / (2 * δ)) / ε) := by ring
        rw [h1, h2]; exact hMlog)
    simpa only [show ε ^ 2 / 16 * (M : ℝ) = (M : ℝ) * ε ^ 2 / 16 by ring] using h

/-- **Optimal-density (`2 δ`) hard-core lemma in set form via von Neumann minimax.** -/
theorem exists_isHardCoreSet_two_mul_minimax {n s M : ℕ} {f : BooleanFunction n} {δ ε γ : ℝ}
    (hδ : 0 < δ) (hδhalf : δ < 1 / 2) (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hMε : 4 ≤ (M : ℝ) * ε)
    (hMexp : (1 / ε + 1 / (2 * δ)) * Real.exp (-((M : ℝ) * ε ^ 2 / 16)) ≤ ε / 2)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ (2 * M) * s + (2 + (2 * M) * (2 * (2 * M + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ)
    (hcount : ((computableFunctions n s).ncard + 1) *
      Real.exp (-2 * (γ * (2 * δ) * (1 - 2 * δ)) ^ 2 * 2 ^ n) < 1) :
    ∃ H, IsHardCoreSet f s (2 * δ) (ε + 2 * γ) H := by
  obtain ⟨μ, hμ⟩ := exists_isHardCoreMeasure_two_mul_minimax hδ hδhalf.le hε hεhalf hMε hMexp hf
  exact hμ.exists_isHardCoreSet (by positivity) (by linarith) hε.le hγ hγ1 hcount

end MinimaxOptimalDensity

/-! ### : Randomized rounding from hard-core measures to hard-core sets -/

section RoundingOn

variable {X : Type*} [Fintype X]

/-- **Randomized rounding of a measure on an arbitrary finite domain.** Putting each `x : X` into
`H` independently with probability `M x ∈ [0, 1]`, Hoeffding's inequality and a union bound over
`G` yield a subset `H : Finset X` with `#H > ∑ x, M x - t` on which every `g ∈ G` agrees with `f`
on fewer than `a * #H + t` points. -/
theorem exists_finset_card_agree_lt_on (f : X → Bool) (M : X → ℝ)
    (hM : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1) (G : Finset (X → Bool)) {a t : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hG : ∀ g ∈ G, ∑ x with g x = f x, M x ≤ a * ∑ x, M x)
    (ht : 0 ≤ t) (hcount : (#G + 1) * Real.exp (-2 * t ^ 2 / Fintype.card X) < 1) :
    ∃ H : Finset X, ∑ x, M x - t < #H ∧
      ∀ g ∈ G, (#{x ∈ H | g x = f x} : ℝ) < a * #H + t := by
  classical
  let coin (x : X) : PMF Bool := Cslib.Probability.PMF.coin ⟨M x, hM x⟩
  let S : PMF (X → Bool) := Cslib.Probability.PMF.pi coin
  have hcoin (x : X) (b : Bool) : (coin x b).toReal = if b then M x else 1 - M x :=
    Cslib.Probability.PMF.coin_apply_toReal _ b
  let size (b : Bool) : ℝ := if b then 1 else 0
  let score (g : X → Bool) (x : X) (b : Bool) : ℝ :=
    if b then (if g x = f x then 1 else 0) else a
  let bad₀ : Set (X → Bool) :=
    {ω | ∑ x, size (ω x) ≤ (∑ x, ∑ b, (coin x b).toReal * size b) - t}
  let bad (g : X → Bool) : Set (X → Bool) :=
    {ω | (∑ x, ∑ b, (coin x b).toReal * score g x b) + t ≤ ∑ x, score g x (ω x)}
  have hexp : Real.exp (-2 * t ^ 2 / (Fintype.card X * 1 ^ 2)) =
      Real.exp (-2 * t ^ 2 / Fintype.card X) := by rw [one_pow, mul_one]
  have hbad₀ : (S.toOuterMeasure bad₀).toReal ≤ Real.exp (-2 * t ^ 2 / Fintype.card X) :=
    hexp ▸ Cslib.Probability.PMF.pi_sum_le_mean_sub coin (fun _ => size) zero_le_one
      (fun _ b _ => by cases b <;> simp [size]) ht
  have hbad (g : X → Bool) :
      (S.toOuterMeasure (bad g)).toReal ≤ Real.exp (-2 * t ^ 2 / Fintype.card X) :=
    hexp ▸ Cslib.Probability.PMF.pi_sum_ge_mean_add coin (score g) zero_le_one
      (fun x b _ => by
        cases b
        · exact ha
        · simp only [score, ite_true]; split_ifs <;> simp) ht
  have hunion : (S.toOuterMeasure (bad₀ ∪ ⋃ g ∈ G, bad g)).toReal < 1 := by
    calc (S.toOuterMeasure (bad₀ ∪ ⋃ g ∈ G, bad g)).toReal
        ≤ (S.toOuterMeasure bad₀).toReal + ∑ g ∈ G, (S.toOuterMeasure (bad g)).toReal := by
          ennreal_to_real using
            (MeasureTheory.measure_union_le (μ := S.toOuterMeasure) bad₀ _).trans
              (add_le_add le_rfl (MeasureTheory.measure_biUnion_finset_le G bad))
      _ ≤ Real.exp (-2 * t ^ 2 / Fintype.card X) +
            ∑ _g ∈ G, Real.exp (-2 * t ^ 2 / Fintype.card X) :=
          add_le_add hbad₀ (sum_le_sum fun g _ => hbad g)
      _ = (#G + 1) * Real.exp (-2 * t ^ 2 / Fintype.card X) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ < 1 := hcount
  obtain ⟨ω, -, hω⟩ : ∃ ω ∈ S.support, ω ∉ bad₀ ∪ ⋃ g ∈ G, bad g := by
    by_contra! h
    rw [(PMF.toOuterMeasure_apply_eq_one_iff S _).mpr h, ENNReal.toReal_one] at hunion
    exact lt_irrefl _ hunion
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
  obtain ⟨hω₀, hωG⟩ := hω
  refine ⟨({x : X | ω x = true} : Finset X), ?_, fun g hg => ?_⟩
  · have hmean : ∑ x : X, ∑ b, (coin x b).toReal * size b = ∑ x, M x :=
      sum_congr rfl fun x _ => by simp [hcoin, size]
    have hsize : ∑ x : X, size (ω x) = #{x : X | ω x = true} := by
      simp only [size]; rw [sum_boole]
    simpa only [bad₀, Set.mem_ofPred_eq, not_le, hmean, hsize] using hω₀
  · have hmean : ∑ x : X, ∑ b, (coin x b).toReal * score g x b =
        (∑ x with g x = f x, M x) + a * (Fintype.card X - ∑ x, M x) := by
      have hx (x : X) : ∑ b, (coin x b).toReal * score g x b =
          (if g x = f x then M x else 0) + a * (1 - M x) := by
        simp only [Fintype.sum_bool, hcoin, score, ite_true, Bool.false_eq_true, ite_false]
        split_ifs <;> ring
      rw [sum_congr rfl fun x _ => hx x, sum_add_distrib, ← sum_filter, ← mul_sum, sum_sub_distrib,
        sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hscore : ∑ x : X, score g x (ω x) =
        #{x : X | ω x = true ∧ g x = f x} + a * (Fintype.card X - #{x : X | ω x = true}) := by
      have hx (x : X) : score g x (ω x) =
          (if ω x = true ∧ g x = f x then 1 else 0) + a * (1 - if ω x = true then 1 else 0) := by
        simp only [score]
        by_cases hωx : ω x = true <;> by_cases hgx : g x = f x <;> simp [hωx, hgx]
      rw [sum_congr rfl fun x _ => hx x, sum_add_distrib, sum_boole, ← mul_sum, sum_sub_distrib,
        sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hfilter : #{x ∈ ({x : X | ω x = true} : Finset X) | g x = f x} =
        #{x : X | ω x = true ∧ g x = f x} := by rw [filter_filter]
    have h := hωG g hg
    simp only [bad, Set.mem_ofPred_eq, not_le, hmean, hscore] at h
    rw [hfilter]; rw [mul_sub, mul_sub] at h; linarith only [h, hG g hg]

/-- Padding a hard-core measure on a finite domain `X` raises density from `δ` to `δ + w (1 - δ)`
at advantage cost `γ`. -/
theorem IsHardCoreMeasureOn.pad {f : X → Bool} {C : Set (X → Bool)} {δ ε w γ : ℝ} {M : X → ℝ}
    (hM : IsHardCoreMeasureOn f C δ ε M) (hw : w ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 ≤ γ)
    (hwγ : w * (1 / 2 - ε - γ) ≤ γ * (1 - w) * δ) :
    IsHardCoreMeasureOn f C (δ + w * (1 - δ)) (ε + γ) fun x => (1 - w) * M x + w := by
  obtain ⟨hw0, hw1⟩ := hw
  have hsum : ∑ x : X, ((1 - w) * M x + w) = (1 - w) * ∑ x, M x + w * Fintype.card X := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hδM := hM.dense.density_ge
  refine ⟨⟨fun x => ?_, ?_⟩, fun g hg => ?_⟩
  · obtain ⟨h0, h1⟩ := hM.dense.mem_Icc x
    exact ⟨by positivity, by linarith only [mul_le_of_le_one_right (sub_nonneg.mpr hw1) h1]⟩
  · rw [hsum]
    have := mul_le_mul_of_nonneg_left hδM (sub_nonneg.mpr hw1)
    linarith only [this,
      show (δ + w * (1 - δ)) * Fintype.card X =
        (1 - w) * (δ * Fintype.card X) + w * Fintype.card X by ring]
  · have hagree : ∑ x with g x = f x, ((1 - w) * M x + w) =
        (1 - w) * ∑ x with g x = f x, M x + w * #{x : X | g x = f x} := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
    have hcount : (#{x : X | g x = f x} : ℝ) ≤ Fintype.card X := by
      exact_mod_cast (card_filter_le (univ : Finset X) _).trans_eq card_univ
    have hle := hM.agree_le g hg
    rw [hagree, hsum]
    have h1 : (1 - w) * ∑ x with g x = f x, M x ≤ (1 - w) * ((1 / 2 + ε) * ∑ x, M x) :=
      mul_le_mul_of_nonneg_left hle (by linarith only [hw1])
    have h2 : w * (#{x : X | g x = f x} : ℝ) ≤ w * Fintype.card X :=
      mul_le_mul_of_nonneg_left hcount hw0
    have h3 : γ * (1 - w) * (δ * Fintype.card X) ≤ γ * (1 - w) * ∑ x, M x :=
      mul_le_mul_of_nonneg_left hδM (mul_nonneg hγ (by linarith only [hw1]))
    have h4 : w * (1 / 2 - ε - γ) * Fintype.card X ≤ γ * (1 - w) * δ * Fintype.card X := by
      exact mul_le_mul_of_nonneg_right hwγ (Nat.cast_nonneg _)
    have h5 : (1 / 2 + (ε + γ)) * ((1 - w) * ∑ x, M x + w * Fintype.card X) =
        (1 - w) * ((1 / 2 + ε) * ∑ x, M x) + γ * (1 - w) * ∑ x, M x +
          (w * Fintype.card X - w * (1 / 2 - ε - γ) * Fintype.card X) := by ring
    rw [← mul_assoc (γ * (1 - w))] at h3; rw [h5]
    linarith only [h1, h2, h3, h4]

/-- **From a hard-core measure to a hard-core set of the same density on any finite domain `X`.**
Given a `δ`-dense hard-core measure `M` against `C` (`0 < δ < 1`, `0 ≤ ε`) and `0 < γ ≤ 1`
satisfying `(C.ncard + 1) * exp (-2 * (γ * δ * (1 - δ)) ^ 2 * |X|) < 1`, there exists a
`δ`-dense hard-core set `H : Finset X` with advantage `ε + 2 * γ`. -/
theorem IsHardCoreMeasureOn.exists_isHardCoreSetOn [Nonempty X]
    {f : X → Bool} {C : Set (X → Bool)} {δ ε γ : ℝ} {M : X → ℝ}
    (hM : IsHardCoreMeasureOn f C δ ε M) (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 ≤ ε)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hcount : (C.ncard + 1) * Real.exp (-2 * (γ * δ * (1 - δ)) ^ 2 * Fintype.card X) < 1) :
    ∃ H : Finset X, IsHardCoreSetOn f C δ (ε + 2 * γ) H := by
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hγδ : γ * δ ≤ 1 := (mul_le_of_le_one_right hγ.le hδ1.le).trans hγ1
  have hpos : 0 ≤ γ * δ * (1 / 2 + ε + γ * (1 - δ)) := by
    have : 0 ≤ 1 - δ := by linarith only [hδ1]
    positivity
  have hpad := hM.pad (w := γ * δ) (γ := γ) ⟨by positivity, hγδ⟩ hγ.le
    (by linarith only [hpos, show γ * (1 - γ * δ) * δ - γ * δ * (1 / 2 - ε - γ) =
      γ * δ * (1 / 2 + ε + γ * (1 - δ)) by ring])
  set η : ℝ := γ * δ * (1 - δ) with hη_def
  have hη : 0 < η := mul_pos (mul_pos hγ hδ) (sub_pos.mpr hδ1)
  have hexp : -2 * (η * Fintype.card X) ^ 2 / Fintype.card X = -2 * η ^ 2 * Fintype.card X := by
    field_simp [hX.ne']
  have hfin := C.toFinite
  have hagree (g : X → Bool) (hg : g ∈ hfin.toFinset) :
      ∑ x with g x = f x, ((1 - γ * δ) * M x + γ * δ) ≤
        min (1 / 2 + (ε + γ)) 1 * ∑ x, ((1 - γ * δ) * M x + γ * δ) := by
    have h := hpad.agree_le g (hfin.mem_toFinset.1 hg)
    have hle : ∑ x with g x = f x, ((1 - γ * δ) * M x + γ * δ) ≤
        ∑ x, ((1 - γ * δ) * M x + γ * δ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => (hpad.dense.mem_Icc x).1
    rcases min_choice (1 / 2 + (ε + γ)) 1 with hmin | hmin <;> rw [hmin]
    · exact h
    · linarith only [hle]
  obtain ⟨H, hsize, hH⟩ := exists_finset_card_agree_lt_on (t := η * Fintype.card X) f
    (fun x => (1 - γ * δ) * M x + γ * δ) hpad.dense.mem_Icc hfin.toFinset
    ⟨le_min (by linarith only [hε, hγ]) zero_le_one, min_le_right _ _⟩ hagree (by positivity)
    (by rw [hexp, ← Set.ncard_eq_toFinset_card _ hfin]; exact hcount)
  have hcard : δ * Fintype.card X < #H := by
    have hδ' : (δ + γ * δ * (1 - δ)) * Fintype.card X - η * Fintype.card X =
        δ * Fintype.card X := by rw [hη_def]; ring
    linarith only [hsize, hpad.dense.density_ge, hδ']
  refine ⟨H, hcard.le, fun g hg => ?_⟩
  have h := hH g (hfin.mem_toFinset.2 hg)
  have hmin : min (1 / 2 + (ε + γ)) 1 * (#H : ℝ) ≤ (1 / 2 + (ε + γ)) * #H :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  have hslack : η * Fintype.card X ≤ γ * #H := by
    have h1 : η * Fintype.card X ≤ γ * (δ * Fintype.card X) := by
      have : γ * δ * (1 - δ) ≤ γ * δ :=
        mul_le_of_le_one_right (by positivity) (by linarith only [hδ])
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hcard.le hγ.le)
  linarith only [h, hmin, hslack]

end RoundingOn

/-! ### : Yao's XOR lemma in correlation form and exponential amplification -/

section XorCorrelation

open Function

/-- **General-domain XOR correlation lemma.** Let `M` be a `δ`-dense measure on a nonempty finite
domain `X` (`ε ≤ 1 / 2`), and let `G : (Fin k → X) → Bool` have the property that every
single-coordinate restriction (complemented or not) agrees with `f` on at most a `1 / 2 + ε`
fraction of `M`. Then the `k`-fold XOR has correlation at most
`2 * ε + (1 - 2 * ε) * (1 - δ) ^ k` with `G`. -/
theorem abs_signCorr_xorTuple_le_of_isDenseMeasure {X : Type*} [Fintype X] [Nonempty X]
    {f : X → Bool} {M : X → ℝ} {δ ε : ℝ} (hM : IsDenseMeasure δ M) (hε : ε ≤ 1 / 2)
    (k : ℕ) (G : (Fin k → X) → Bool)
    (hG : ∀ (i : Fin k) (t : Fin k → X) (b : Bool),
      ∑ y with (G (update t i y) ^^ b) = f y, M y ≤ (1 / 2 + ε) * ∑ y, M y) :
    |signCorr (fun t : Fin k → X => ∑ i : Fin k, f (t i)) G| ≤
      2 * ε + (1 - 2 * ε) * (1 - δ) ^ k := by
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hcard : (Fintype.card (Fin k → X) : ℝ) = (Fintype.card X : ℝ) ^ k := by
    simp
  have hagree (G' : (Fin k → X) → Bool)
      (hG' : ∀ (i : Fin k) (t : Fin k → X) (b : Bool),
        ∑ y with (G' (update t i y) ^^ b) = f y, M y ≤ (1 / 2 + ε) * ∑ y, M y) :
      (#{t : Fin k → X | G' t = ∑ i, f (t i)} : ℝ) / Fintype.card (Fin k → X) ≤
        1 / 2 + (ε + (1 / 2 - ε) * (1 - δ) ^ k) := by
    rw [hcard, div_le_iff₀ (pow_pos hX k)]
    have hbound := card_eq_sum_le f hM.mem_Icc k G' hG'
    have hpow : ((Fintype.card X : ℝ) - ∑ y, M y) ^ k ≤ ((1 - δ) * Fintype.card X) ^ k :=
      pow_le_pow_left₀ (sub_nonneg.2 hM.sum_le) (by linarith [hM.density_ge]) k
    calc (#{t : Fin k → X | G' t = ∑ i, f (t i)} : ℝ)
        ≤ (1 / 2 + ε) * (Fintype.card X : ℝ) ^ k +
            (1 / 2 - ε) * ((Fintype.card X : ℝ) - ∑ y, M y) ^ k := hbound
      _ ≤ (1 / 2 + ε) * (Fintype.card X : ℝ) ^ k +
            (1 / 2 - ε) * ((1 - δ) * Fintype.card X) ^ k := by
          linarith [mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ 1 / 2 - ε)]
      _ = (1 / 2 + (ε + (1 / 2 - ε) * (1 - δ) ^ k)) * (Fintype.card X : ℝ) ^ k := by
          rw [mul_pow]; ring
  have hneg : ∀ (i : Fin k) (t : Fin k → X) (b : Bool),
      ∑ y with ((!G (update t i y)) ^^ b) = f y, M y ≤ (1 / 2 + ε) * ∑ y, M y := by
    intro i t b
    have hxor (u : Bool) : ((!u) ^^ b) = (u ^^ (!b)) := by cases u <;> cases b <;> decide
    simpa only [hxor] using hG i t (!b)
  have h1 := hagree G hG
  have h2 := hagree (fun t => !G t) hneg
  have hcor := (abs_signCorr_le_iff (fun t : Fin k → X => ∑ i : Fin k, f (t i)) G
    (ε + (1 / 2 - ε) * (1 - δ) ^ k)).2 ⟨h1, h2⟩
  linarith

/-- **Correlation form of Yao's XOR lemma from a hard-core measure.** A `δ`-dense hard-core
measure against size `s + 4` bounds the two-sided correlation of every circuit of size `≤ s` with
`xorPower f k` by `2 * ε + (1 - 2 * ε) * (1 - δ) ^ k`. -/
theorem IsHardCoreMeasure.abs_signCorr_xorPower_le {n s : ℕ} {f : BooleanFunction n} {δ ε : ℝ}
    {M : BitString n → ℝ} (hM : IsHardCoreMeasure f (s + 4) δ ε M) (hε : ε ≤ 1 / 2) (k : ℕ)
    {g : BooleanFunction (k * n)} (hg : complexity interpretation (single g) ≤ s) :
    |signCorr (xorPower f k) g| ≤ 2 * ε + (1 - 2 * ε) * (1 - δ) ^ k := by
  have hcard : (Fintype.card (BitString (k * n)) : ℝ) = 2 ^ (k * n) := by
    rw [BitString.card]; push_cast; rfl
  have h1 := hM.card_eq_xorPower_div_le hε k (hg.trans (Nat.le_succ s))
  have h2 := hM.card_eq_xorPower_div_le hε k (g := fun x => !g x)
    ((complexity_not_le g).trans (Nat.add_le_add_right hg 1))
  rw [← hcard] at h1 h2
  have hcor := (abs_signCorr_le_iff (xorPower f k) g (ε + (1 / 2 - ε) * (1 - δ) ^ k)).2
    ⟨by linarith, by linarith⟩
  linarith

/-- **Yao's XOR lemma via KL-projected multiplicative-weights boosting** (correlation form):
with `T > 0` and `2 * log (1 / δ) ≤ T * ε ^ 2`, mild `δ`-hardness yields correlation at most
`2 * ε + (1 - 2 * ε) * (1 - δ) ^ k` (and hence `≤ 2 * ε + exp (-δ * k)`). -/
theorem abs_signCorr_xorPower_le_mwu {n s T : ℕ} {f : BooleanFunction n} {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hTpos : 0 < T)
    (hT : 2 * Real.log (1 / δ) ≤ T * ε ^ 2)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ T * (s + 4) + (2 + T * (2 * (T + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ)
    (k : ℕ) {g : BooleanFunction (k * n)} (hg : complexity interpretation (single g) ≤ s) :
    |signCorr (xorPower f k) g| ≤ 2 * ε + (1 - 2 * ε) * (1 - δ) ^ k := by
  obtain ⟨M, hM⟩ := exists_isHardCoreMeasure_mwu hδ hδ1 hε hTpos hT hf
  exact hM.abs_signCorr_xorPower_le hε' k hg

/-- **Yao's XOR lemma with optimal `2 δ` exponential decay via von Neumann minimax**:
mild `δ`-hardness (`0 < δ ≤ 1 / 2`) yields correlation at most
`2 * ε + (1 - 2 * ε) * (1 - 2 * δ) ^ k` (twice the decay exponent in `k`), with only
`O(log (1 / (ε δ)) / ε²)` predictors. -/
theorem abs_signCorr_xorPower_le_minimax {n s M : ℕ} {f : BooleanFunction n} {δ ε : ℝ}
    (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    (hMε : 4 ≤ (M : ℝ) * ε)
    (hMexp : (1 / ε + 1 / (2 * δ)) * Real.exp (-((M : ℝ) * ε ^ 2 / 16)) ≤ ε / 2)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤
          (2 * M) * (s + 4) + (2 + (2 * M) * (2 * (2 * M + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ)
    (k : ℕ) {g : BooleanFunction (k * n)} (hg : complexity interpretation (single g) ≤ s) :
    |signCorr (xorPower f k) g| ≤ 2 * ε + (1 - 2 * ε) * (1 - 2 * δ) ^ k := by
  obtain ⟨μ, hμ⟩ := exists_isHardCoreMeasure_two_mul_minimax hδ hδhalf hε hεhalf hMε hMexp hf
  exact hμ.abs_signCorr_xorPower_le hεhalf.le k hg

/-- **Boosting `1 / poly` average-case hardness to exponentially small correlation via Yao's XOR
lemma.** Suppose every circuit of size at most `T * (s + 4) + (2 + T * (2 * (T + 2)))` errs on at
least a `1 / p` fraction of inputs (`p ≥ 1`), with `T > 0`, `32 * exp (2 * r) * log p ≤ T`, and
`k ≥ p * (r + 1)` for a security parameter `r : ℕ`. Then every circuit of size at most `s` has
correlation at most `exp (-r)` (and hence at most `(1 / 2) ^ r`) with `xorPower f k`. -/
theorem abs_signCorr_xorPower_exp_le_of_inv_poly {n s T k : ℕ} {f : BooleanFunction n} {p : ℝ}
    {r : ℕ} (hp : 1 ≤ p) (hTpos : 0 < T)
    (hT : 32 * Real.exp (2 * r) * Real.log p ≤ T)
    (hk : p * ((r : ℝ) + 1) ≤ k)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ T * (s + 4) + (2 + T * (2 * (T + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - 1 / p)
    {g : BooleanFunction (k * n)} (hg : complexity interpretation (single g) ≤ s) :
    |signCorr (xorPower f k) g| ≤ Real.exp (-(r : ℝ)) ∧
      |signCorr (xorPower f k) g| ≤ (1 / 2 : ℝ) ^ r := by
  have hppos : 0 < p := by linarith
  have hδ : 0 < 1 / p := by positivity
  have hδ1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp hppos.le
  set ε : ℝ := Real.exp (-(r : ℝ)) / 4 with hε_def
  have hε : 0 < ε := by positivity
  have hε' : ε ≤ 1 / 2 := by
    have hle1 : Real.exp (-(r : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg r))
    linarith
  have hT_cond : 2 * Real.log (1 / (1 / p)) ≤ T * ε ^ 2 := by
    rw [one_div_one_div]
    have hsq : ε ^ 2 = (Real.exp (2 * r))⁻¹ / 16 := by
      rw [hε_def, div_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-(r : ℝ)) = -(2 * r) by ring,
        Real.exp_neg]
      norm_num
    rw [hsq]
    have hpos_exp : 0 < Real.exp (2 * r) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hT (inv_nonneg.2 hpos_exp.le)
    have hlhs : 32 * Real.exp (2 * r) * Real.log p * (Real.exp (2 * r))⁻¹ = 32 * Real.log p := by
      field_simp [hpos_exp.ne']
    rw [hlhs] at hmul
    linarith
  have hxor := abs_signCorr_xorPower_le_mwu hδ hδ1 hε hε' hTpos hT_cond hf k hg
  have hdecay : (1 - 1 / p) ^ k ≤ Real.exp (-(r : ℝ)) / 2 := by
    have h1 : (1 - 1 / p) ^ k ≤ Real.exp (-((r : ℝ) + 1)) := by
      refine Real.one_sub_pow_le_exp hδ1 ?_
      rw [mul_one_div, le_div_iff₀ hppos, mul_comm]
      exact hk
    have h2 : Real.exp (-((r : ℝ) + 1)) = Real.exp (-(r : ℝ)) * Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (1 - 1 / p) ^ k ≤ Real.exp (-(r : ℝ)) * Real.exp (-1) := h2 ▸ h1
      _ ≤ Real.exp (-(r : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp (-(r : ℝ)) / 2 := by ring
  have hbound : |signCorr (xorPower f k) g| ≤ Real.exp (-(r : ℝ)) := by
    have h1 : (1 - 2 * ε) * (1 - 1 / p) ^ k ≤ (1 - 1 / p) ^ k :=
      mul_le_of_le_one_left (pow_nonneg (by linarith) k) (by linarith)
    linarith
  exact ⟨hbound, hbound.trans (Real.exp_le_half_pow r le_rfl)⟩

end XorCorrelation

/-! ### : Direct-product and Goldreich–Levin hardness amplification -/

section DirectProductAmplification

/-- Every single output bit of a multi-output circuit of complexity at most `c` has single-output
circuit complexity at most `c`. -/
theorem complexity_output_le {m k c : ℕ} {C' : BitString m → BitString k}
    (hC' : complexity interpretation C' ≤ c) (j : Fin k) :
    complexity interpretation (single fun y => C' y j) ≤ c := by
  obtain ⟨circ, hcomp, hsize⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := C')
  let circ' := circ.comapOutputs (fun _ : Fin 1 => j)
  have hcomp' : circ'.Computes interpretation (single fun y => C' y j) := fun y => by
    funext i
    simp only [circ', Circuit.eval_comapOutputs, Function.comp_apply, single_apply, hcomp y]
  exact (complexity_le_of_computes circ' hcomp').trans (by change circ.size ≤ c; omega)

/-- **Independent-coordinate direct-product baseline**: if a direct-product predictor acts
independently on each coordinate, its exact agreement count with `f ^ k` is the product of the
coordinate agreement counts. -/
theorem card_agreeing_product_eq {U V : Type*} [Fintype U] [DecidableEq V] {k : ℕ}
    (f : U → V) (g : Fin k → U → V) :
    #(DirectProduct.agreeing (fun t i => g i (t i)) f) = ∏ i : Fin k, #{x : U | g i x = f x} := by
  have heq : DirectProduct.agreeing (fun t i => g i (t i)) f =
      Fintype.piFinset fun i : Fin k => (univ : Finset U).filter fun x => g i x = f x := by
    ext t
    simp [DirectProduct.mem_agreeing, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset]

/-- **Direct-product hardness amplification for De Morgan circuits.** Let `f : BooleanFunction n`
be mildly hard: every De Morgan circuit of size at most `S` agrees with `f` on strictly fewer than
a `1 - δ₀` fraction of inputs (equivalently errs on more than `δ₀ * 2 ^ n` inputs). Let
`C' : BitString (k * n) → BitString k` have each output bit computable with at most `c` gates.
If `s` and `m` satisfy `2 * s ≤ k`, `64 / δ₀ * log (512 / (δ₀ * η ^ 2)) ≤ s`,
`16 / η * log (8 / δ₀) ≤ m`, and `m * (s + 1) * (c + 4) + 3 * m + 1 ≤ S`, then `C'` agrees with
`directProduct f k` on strictly less than an `η` fraction of its inputs. -/
theorem directProduct_hardness_amplification {n k s m c S : ℕ} {f : BooleanFunction n}
    {C' : BitString (k * n) → BitString k} {δ₀ η : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hsk : 2 * s ≤ k)
    (hs : 64 / δ₀ * Real.log (512 / (δ₀ * η ^ 2)) ≤ s)
    (hm : 16 / η * Real.log (8 / δ₀) ≤ m)
    (hS : m * (s + 1) * (c + 4) + 3 * m + 1 ≤ S)
    (hC' : ∀ j : Fin k, complexity interpretation (single fun y => C' y j) ≤ c)
    (hf : ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ S →
      (#{x | g x = f x} : ℝ) / 2 ^ n < 1 - δ₀) :
    (#{y : BitString (k * n) | C' y = directProduct f k y} : ℝ) / 2 ^ (k * n) < η := by
  classical
  by_contra hnot
  push Not at hnot
  let C't : (Fin k → BitString n) → Fin k → Bool := fun t => C' (BitString.blocksEquiv.symm t)
  have hagree_eq : #{y : BitString (k * n) | C' y = directProduct f k y} =
      #(DirectProduct.agreeing C't f) :=
    card_equiv BitString.blocksEquiv fun y => by
      simp only [mem_filter, mem_univ, true_and, DirectProduct.mem_agreeing, C't,
        Equiv.symm_apply_apply, directProduct, funext_iff]
      rfl
  have hcard_kn : (Fintype.card (BitString n) : ℝ) ^ k = 2 ^ (k * n) := by
    rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
  have hG : η * (Fintype.card (BitString n) : ℝ) ^ k ≤ #(DirectProduct.agreeing C't f) := by
    rw [hcard_kn, ← hagree_eq]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (k * n))).1 hnot
  have hseeds := DirectProduct.card_filter_seed_dpDecode_err_le_ge C't f false
    hδ₀ hη hδ₀1 hη1 hG hsk hs hm
  -- Show the lower bound on good seeds is strictly positive, so a good seed exists.
  have hs_pos : 0 < s := by
    have hlog_pos : 0 < Real.log (512 / (δ₀ * η ^ 2)) := by
      refine Real.log_pos ?_
      rw [one_lt_div (by positivity)]
      have : δ₀ * η ^ 2 ≤ 1 := by
        simpa using mul_le_mul hδ₀1 (pow_le_one₀ hη.le hη1) (by positivity) zero_le_one
      linarith
    exact Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hs)
  have hk_pos : 0 < k := by omega
  have hchoose_pos : 0 < k.choose s := Nat.choose_pos (by omega)
  have htrial_pos : 0 < Fintype.card (DirectProduct.Trial (BitString n) k) := by
    have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    exact Fintype.card_pos
  have hlhs_pos :
      (0 : ℝ) < η / 8 * k.choose s * (Fintype.card (BitString n) : ℝ) ^ k *
        (Fintype.card (DirectProduct.Trial (BitString n) k) : ℝ) ^ m := by
    have h1 : (0 : ℝ) < k.choose s := Nat.cast_pos.2 hchoose_pos
    have h2 : (0 : ℝ) < Fintype.card (BitString n) := Nat.cast_pos.2 Fintype.card_pos
    have h3 : (0 : ℝ) < Fintype.card (DirectProduct.Trial (BitString n) k) :=
      Nat.cast_pos.2 htrial_pos
    positivity
  have hcard_pos : 0 < #((univ.powersetCard s ×ˢ
      (univ : Finset ((Fin k → BitString n) ×
        (Fin m → DirectProduct.Trial (BitString n) k)))).filter
        fun (P, b₀, v) =>
          (#{x | DirectProduct.dpDecode C't false P b₀ v x ≠ f x} : ℝ) ≤
            δ₀ * Fintype.card (BitString n)) := by
    exact_mod_cast hlhs_pos.trans_le hseeds
  obtain ⟨⟨P, b₀, v⟩, hseed⟩ := card_pos.1 hcard_pos
  simp only [mem_filter, mem_product, mem_powersetCard, mem_univ, and_true] at hseed
  obtain ⟨⟨-, hPcard⟩, herr⟩ := hseed
  -- The decoded predictor `g = dpDecode C't false P b₀ v` has small circuit size and low error.
  let g : BooleanFunction n := DirectProduct.dpDecode C't false P b₀ v
  have hg_comp : complexity interpretation (single g) ≤ S := by
    have h1 := DirectProduct.complexity_dpDecode_le C't false P b₀ v (c := c) fun j => by
      simpa only [C't, BitString.blocksEquiv_symm_block] using hC' j
    rw [hPcard] at h1
    exact h1.trans hS
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
    fun x => g x = f x
  rw [card_univ, BitString.card] at hsplit
  have hsplit' : (#{x | g x = f x} : ℝ) + #{x | g x ≠ f x} = 2 ^ n := by exact_mod_cast hsplit
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  rw [BitString.card] at herr
  push_cast at herr
  have hlt := hf g hg_comp
  rw [div_lt_iff₀ hN] at hlt
  linarith

/-- **Multi-output circuit corollary of `directProduct_hardness_amplification`**: when `C'` itself
has multi-output circuit complexity `≤ c`, each output bit costs at most `c`. -/
theorem directProduct_hardness_amplification_of_complexity {n k s m c S : ℕ}
    {f : BooleanFunction n} {C' : BitString (k * n) → BitString k} {δ₀ η : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hsk : 2 * s ≤ k)
    (hs : 64 / δ₀ * Real.log (512 / (δ₀ * η ^ 2)) ≤ s)
    (hm : 16 / η * Real.log (8 / δ₀) ≤ m)
    (hS : m * (s + 1) * (c + 4) + 3 * m + 1 ≤ S)
    (hC' : complexity interpretation C' ≤ c)
    (hf : ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ S →
      (#{x | g x = f x} : ℝ) / 2 ^ n < 1 - δ₀) :
    (#{y : BitString (k * n) | C' y = directProduct f k y} : ℝ) / 2 ^ (k * n) < η :=
  directProduct_hardness_amplification hδ₀ hδ₀1 hη hη1 hsk hs hm hS
    (fun j => complexity_output_le hC' j) hf

/-- **Exponential direct-product amplification from `1 / poly` hardness.** If `f` is `1 / p`-hard
(`p ≥ 1`) against circuits of size `S`, and `s ≥ 64 * p * (log (512 * p) + 2 * r)`, `2 * s ≤ k`,
`m ≥ 16 * exp r * log (8 * p)`, and `m * (s + 1) * (c + 4) + 3 * m + 1 ≤ S`, then every circuit
`C'` of size at most `c` agrees with `directProduct f k` on strictly less than `exp (-r)` of its
inputs (and hence strictly less than `(1 / 2) ^ r`). -/
theorem directProduct_exp_hardness_of_inv_poly {n k s m c S r : ℕ} {f : BooleanFunction n}
    {C' : BitString (k * n) → BitString k} {p : ℝ} (hp : 1 ≤ p)
    (hsk : 2 * s ≤ k)
    (hs : 64 * p * (Real.log (512 * p) + 2 * r) ≤ s)
    (hm : 16 * Real.exp r * Real.log (8 * p) ≤ m)
    (hS : m * (s + 1) * (c + 4) + 3 * m + 1 ≤ S)
    (hC' : complexity interpretation C' ≤ c)
    (hf : ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ S →
      (#{x | g x = f x} : ℝ) / 2 ^ n < 1 - 1 / p) :
    (#{y : BitString (k * n) | C' y = directProduct f k y} : ℝ) / 2 ^ (k * n) <
        Real.exp (-(r : ℝ)) ∧
      (#{y : BitString (k * n) | C' y = directProduct f k y} : ℝ) / 2 ^ (k * n) <
        (1 / 2 : ℝ) ^ r := by
  have hppos : 0 < p := by linarith
  have hδ₀ : 0 < 1 / p := by positivity
  have hδ₀1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp hppos.le
  set η : ℝ := Real.exp (-(r : ℝ)) with hη_def
  have hη : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg r))
  have hs' : 64 / (1 / p) * Real.log (512 / ((1 / p) * η ^ 2)) ≤ s := by
    have harg : 512 / ((1 / p) * η ^ 2) = 512 * p * Real.exp (2 * r) := by
      rw [hη_def, ← Real.exp_nat_mul, show (2 : ℕ) * (-(r : ℝ)) = -(2 * r) by ring, Real.exp_neg]
      field_simp [hppos.ne', (Real.exp_pos (2 * r)).ne']
    rw [harg, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have hdiv : 64 / (1 / p) = 64 * p := by field_simp
    rw [hdiv]
    exact hs
  have hm' : 16 / η * Real.log (8 / (1 / p)) ≤ m := by
    rw [hη_def, div_eq_mul_inv, Real.exp_neg, inv_inv, show 8 / (1 / p) = 8 * p by field_simp]
    exact hm
  have hlt := directProduct_hardness_amplification_of_complexity hδ₀ hδ₀1 hη hη1 hsk hs' hm' hS
    hC' hf
  exact ⟨hlt, hlt.trans_le (Real.exp_le_half_pow r le_rfl)⟩

/-- **Single-bit correlation amplification via direct product + Goldreich–Levin (`glAmp f k`).**
Composing Goldreich–Levin list decoding with direct-product decoding amplifies mild `δ₀`-hardness
of `f` into correlation strictly below `2 * γ` for `glAmp f k` against circuits of size `s_pred`. -/
theorem glAmp_abs_signCorr_lt_of_mild_hardness {n k K s_sub m s_pred S : ℕ}
    {f : BooleanFunction n} {h : BooleanFunction (k * n + k)} {δ₀ γ : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hK : 0 < K) (hk_gl : (k : ℝ) ≤ 2 * (γ / 2) ^ 2 * (2 ^ K - 1 : ℕ))
    (hsk : 2 * s_sub ≤ k)
    (hs : 64 / δ₀ * Real.log (512 / (δ₀ * (γ / 2 ^ (K + 3)) ^ 2)) ≤ s_sub)
    (hm : 16 / (γ / 2 ^ (K + 3)) * Real.log (8 / δ₀) ≤ m)
    (hS : m * (s_sub + 1) *
        (((2 ^ K - 1) * (s_pred + 2) + (4 + 2 * (2 ^ K - 1) * (2 ^ K + 1))) + 4) +
        3 * m + 1 ≤ S)
    (hh : complexity interpretation (single h) ≤ s_pred)
    (hf : ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ S →
      (#{x | g x = f x} : ℝ) / 2 ^ n < 1 - δ₀) :
    |signCorr (glAmp f k) h| < 2 * γ := by
  have hone_side (h' : BooleanFunction (k * n + k))
      (hh' : complexity interpretation (single h') ≤ s_pred + 1) :
      (#{y : BitString (k * n + k) | h' y = glAmp f k y} : ℝ) / 2 ^ (k * n + k) < 1 / 2 + γ := by
    by_contra hge
    push Not at hge
    have hagree : (1 / 2 + γ) * 2 ^ (k * n + k) ≤ #{y | h' y = glAmp f k y} :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (k * n + k))).1 hge
    have hdens := dens_filter_glAmpCandidate_agree f h' hγ hagree hK hk_gl
    have hη_pos : 0 < γ / 2 ^ (K + 3) := by positivity
    have hη_le1 : γ / 2 ^ (K + 3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ 2 ^ (K + 3) := one_le_pow₀ (by norm_num)
      linarith
    have hne : ({mg : (Fin K → BitString k) × BitString K |
        γ / 2 ^ (K + 3) * 2 ^ (k * n) ≤
          #{y : Fin k → BitString n | ∀ i, glAmpCandidate h' mg.1 mg.2 y i = f (y i)}} :
        Finset _).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.dens_empty] at hdens
      norm_num at hdens
      linarith
    obtain ⟨⟨masks, guess⟩, hmg⟩ := hne
    simp only [mem_filter, mem_univ, true_and] at hmg
    let C' : BitString (k * n) → BitString k :=
      fun y => glAmpCandidate h' masks guess (BitString.block y)
    have hC'_agree : γ / 2 ^ (K + 3) ≤
        (#{y : BitString (k * n) | C' y = directProduct f k y} : ℝ) / 2 ^ (k * n) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (k * n))]
      have hcard_eq : #{y : BitString (k * n) | C' y = directProduct f k y} =
          #{t : Fin k → BitString n | ∀ i, glAmpCandidate h' masks guess t i = f (t i)} :=
        card_equiv BitString.blocksEquiv fun y => by
          simp [C', directProduct, funext_iff]
      rw [hcard_eq]
      exact hmg
    have hC'_comp (j : Fin k) : complexity interpretation (single fun y => C' y j) ≤
        (2 ^ K - 1) * (s_pred + 2) + (4 + 2 * (2 ^ K - 1) * (2 ^ K + 1)) := by
      simpa only [C', show s_pred + 1 + 1 = s_pred + 2 by omega] using
        complexity_glAmpCandidate_apply_le hh' masks guess j
    have hlt := directProduct_hardness_amplification hδ₀ hδ₀1 hη_pos hη_le1 hsk hs hm hS
      hC'_comp hf
    linarith
  have hcard : (Fintype.card (BitString (k * n + k)) : ℝ) = 2 ^ (k * n + k) := by
    rw [BitString.card]; push_cast; rfl
  refine (abs_signCorr_lt_iff (glAmp f k) h γ).2 ⟨?_, ?_⟩
  · rw [hcard]; exact hone_side h (hh.trans (Nat.le_succ _))
  · rw [hcard]
    exact hone_side (fun y => !h y) ((complexity_not_le h).trans (Nat.add_le_add_right hh 1))

end DirectProductAmplification

/-! ### : Concrete non-vacuity examples and simultaneous witness -/

section NonVacuity

/-- Concrete non-vacuity of `IsDenseMeasure` and `IsSmoothDist` on `BitString 2`: the indicator of
the even-parity subset has density `1 / 2`, normalizes to a `1 / 2`-smooth distribution, and
round-trips back to the same measure. -/
theorem isDenseMeasure_and_smooth_concrete :
    let M : BitString 2 → ℝ := fun x => if parity 2 x = false then 1 else 0
    IsDenseMeasure (1 / 2) M ∧
      IsSmoothDist (1 / 2) (measureToDist M) ∧
      distToMeasure (1 / 2) (measureToDist M) = M := by
  intro M
  have hcard : #{x : BitString 2 | parity 2 x = false} = 2 := by
    simpa using card_filter_parity_eq_false (n := 2) (by omega)
  have hsum : ∑ x : BitString 2, M x = 2 := by
    have : ∑ x : BitString 2, M x = (#{x : BitString 2 | parity 2 x = false} : ℝ) := by
      simp [M]
    rw [this, hcard]; norm_num
  have hdense : IsDenseMeasure (1 / 2) M := by
    refine ⟨fun x => by dsimp only [M]; split_ifs <;> norm_num, ?_⟩
    rw [hsum, BitString.card]
    norm_num
  have hsmooth : IsSmoothDist (1 / 2) (measureToDist M) :=
    hdense.isSmoothDist_measureToDist (by norm_num)
  refine ⟨hdense, hsmooth, ?_⟩
  funext x
  rw [distToMeasure, measureToDist, hsum, BitString.card]
  norm_num
  ring

/-- Concrete non-vacuity of `IsHardCoreSet` and `signCorr`: `parity 2` has `univ` as a `1`-dense,
`0`-advantage hard-core set against `0`-gate De Morgan circuits (input projections), and exact
signed correlation `0` with every `0`-gate circuit. -/
theorem isHardCoreSet_parity_two_zero_gates :
    IsHardCoreSet (parity 2) 0 1 0 Finset.univ ∧
      ∀ g : BooleanFunction 2, complexity interpretation (single g) ≤ 0 →
        signCorr (parity 2) g = 0 := by
  have hzero (g : BooleanFunction 2) (hg : complexity interpretation (single g) ≤ 0) :
      ∃ i : Fin 2, g = fun x => x i := by
    obtain ⟨c, hc, hsize⟩ :=
      exists_computes_size_eq_complexity (I := interpretation) (f := single g)
    have hc0 : c.size = 0 := by omega
    cases c with
    | mk prog outs =>
      dsimp only at hc0
      subst hc0
      cases prog with
      | empty =>
        cases hwire : outs 0 with
        | input i =>
          refine ⟨i, funext fun x => ?_⟩
          have := congrFun (hc x) 0
          simpa only [Circuit.eval, Function.comp_apply, hwire, Program.trace, Wire.elim,
            single_apply] using this.symm
        | gate j => exact j.elim0
  have hagree_proj (i : Fin 2) : #{x : BitString 2 | x i = parity 2 x} = 2 := by
    fin_cases i <;> decide
  refine ⟨⟨by simp; norm_num, fun g hg => ?_⟩, fun g hg => ?_⟩
  · obtain ⟨i, rfl⟩ := hzero g hg
    change (#{x : BitString 2 | x i = parity 2 x} : ℝ) ≤
      (1 / 2 + 0) * (#(univ : Finset (BitString 2)) : ℝ)
    rw [hagree_proj i, card_univ, BitString.card]
    norm_num
  · obtain ⟨i, rfl⟩ := hzero g hg
    rw [signCorr_eq_two_mul_agree_sub_one, hagree_proj i, BitString.card]
    norm_num

/-- **Simultaneous concrete non-vacuity witness for all four amplification headlines**: on `n = 400`
bits, there exists a Boolean function `f : BooleanFunction 400` that simultaneously satisfies all
hypotheses and yields the conclusions of:
1. the MWU hard-core lemma (`1 / 4`-dense hard-core measure against size `100`, advantage `1 / 8`),
2. the optimal-density `2 δ` minimax hard-core lemma (`1 / 2`-dense hard-core measure against size
   `100`, advantage `1 / 8`),
3. the minimax Yao XOR correlation lemma (`|signCorr (xorPower f 10) g| ≤ 1 / 4 + 3 / 4 * 2⁻¹⁰`
   for all circuits `g` of size `≤ 100`), and
4. the direct-product amplification theorem (`agree(C', directProduct f 8192) < 1 / 4` for all
   circuits `C'` of size `≤ 10`). -/
theorem exists_nonvacuous_amplification_witness :
    ∃ f : BooleanFunction 400,
      (∃ M, IsHardCoreMeasure f 100 (1 / 4) (1 / 8) M) ∧
      (∃ M, IsHardCoreMeasure f 100 (1 / 2) (1 / 8) M) ∧
      (∀ g : BooleanFunction (10 * 400), complexity interpretation (single g) ≤ 100 →
        |signCorr (xorPower f 10) g| ≤ 1 / 4 + (3 / 4) * (1 / 2 : ℝ) ^ 10) ∧
      (∀ C' : BitString (8192 * 400) → BitString 8192,
        complexity interpretation C' ≤ 10 →
          (#{y : BitString (8192 * 400) | C' y = directProduct f 8192 y} : ℝ) /
            2 ^ (8192 * 400) < 1 / 4) := by
  obtain ⟨f, S, hSpow, hf⟩ := exists_forall_complexity_le_card_agree_lt (n := 400) (by norm_num)
  have hS_ge : (2 : ℕ) ^ 40 ≤ S := by
    have hpow : (2 : ℝ) ^ (((400 : ℕ) : ℝ) / 10) = ((2 ^ 40 : ℕ) : ℝ) := by
      rw [show (((400 : ℕ) : ℝ) / 10) = (40 : ℕ) by norm_num, Real.rpow_natCast]
      norm_cast
    rw [hpow] at hSpow
    exact_mod_cast hSpow
  have hf_strict : ∀ g : BooleanFunction 400, complexity interpretation (single g) ≤ 2 ^ 40 →
      (#{x | g x = f x} : ℝ) / 2 ^ 400 < 1 - 1 / 4 := by
    intro g hg
    have h1 := hf g (hg.trans hS_ge)
    have hS4 : (4 : ℝ) ≤ S := by
      have : 4 ≤ S := le_trans (by norm_num) hS_ge
      exact_mod_cast this
    have hinv : 1 / (S : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hS4
    exact h1.trans_le (by linarith only [hinv])
  have hf_le (B : ℕ) (hB : B ≤ 2 ^ 40) :
      ∀ g : BooleanFunction 400, complexity interpretation (single g) ≤ B →
        (#{x | g x = f x} : ℝ) / 2 ^ 400 ≤ 1 - 1 / 4 := fun g hg =>
    (hf_strict g (hg.trans hB)).le
  -- Useful elementary logarithm upper bounds via `2 ^ k ≤ exp k`.
  have hlog_le_of_le_two_pow {x : ℝ} {k : ℕ} (hx : 0 < x) (hle : x ≤ (2 : ℝ) ^ k) :
      Real.log x ≤ k := by
    rw [Real.log_le_iff_le_exp hx]
    exact hle.trans (Real.two_pow_le_exp k)
  -- 1. MWU hard-core measure with `T = 256`.
  have h1 : ∃ M, IsHardCoreMeasure f 100 (1 / 4) (1 / 8) M := by
    refine exists_isHardCoreMeasure_mwu (T := 256) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (hf_le _ (by norm_num))
    have hlog4 : Real.log (1 / (1 / 4 : ℝ)) ≤ 2 :=
      hlog_le_of_le_two_pow (by norm_num) (by norm_num)
    linarith
  -- Shared minimax exponent check at `M = 8192`, `δ = 1 / 4`, `ε = 1 / 8`.
  have hMexp : (1 / (1 / 8 : ℝ) + 1 / (2 * (1 / 4 : ℝ))) *
      Real.exp (-((8192 : ℝ) * (1 / 8 : ℝ) ^ 2 / 16)) ≤ (1 / 8 : ℝ) / 2 := by
    have hexp8 : Real.exp (-(8 : ℝ)) ≤ (1 / 2 : ℝ) ^ 8 := Real.exp_le_half_pow 8 le_rfl
    have heq : -((8192 : ℝ) * (1 / 8 : ℝ) ^ 2 / 16) = -(8 : ℝ) := by norm_num
    rw [heq]
    linarith
  -- 2. Optimal `2 * δ = 1 / 2` minimax hard-core measure.
  have h2 : ∃ M, IsHardCoreMeasure f 100 (1 / 2) (1 / 8) M := by
    simpa only [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num] using
      exists_isHardCoreMeasure_two_mul_minimax (M := 8192) (δ := 1 / 4) (ε := 1 / 8)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMexp
        (hf_le _ (by norm_num))
  -- 3. Minimax Yao XOR correlation bound.
  have h3 : ∀ g : BooleanFunction (10 * 400), complexity interpretation (single g) ≤ 100 →
      |signCorr (xorPower f 10) g| ≤ 1 / 4 + (3 / 4) * (1 / 2 : ℝ) ^ 10 := by
    intro g hg
    have h := abs_signCorr_xorPower_le_minimax (M := 8192) (δ := 1 / 4) (ε := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMexp
      (hf_le _ (by norm_num)) 10 hg
    norm_num at h ⊢
    exact h
  -- 4. Direct-product hardness amplification with `s = 4096`, `k = 8192`, `m = 320`, `c = 10`.
  have h4 : ∀ C' : BitString (8192 * 400) → BitString 8192,
      complexity interpretation C' ≤ 10 →
        (#{y : BitString (8192 * 400) | C' y = directProduct f 8192 y} : ℝ) /
          2 ^ (8192 * 400) < 1 / 4 := by
    intro C' hC'
    refine directProduct_hardness_amplification_of_complexity (s := 4096) (m := 320)
      (S := 2 ^ 40) (δ₀ := 1 / 4) (η := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) hC' hf_strict
    · have hlog15 : Real.log (512 / ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ 2)) ≤ 15 :=
        hlog_le_of_le_two_pow (by norm_num) (by norm_num)
      linarith
    · have hlog5 : Real.log (8 / (1 / 4 : ℝ)) ≤ 5 :=
        hlog_le_of_le_two_pow (by norm_num) (by norm_num)
      linarith
  exact ⟨f, h1, h2, h3, h4⟩

end NonVacuity

end Cslib.Circuits.Boolean
