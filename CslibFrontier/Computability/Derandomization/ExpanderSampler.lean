/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
public import CslibFrontier.Foundations.Combinatorics.Expander.AffinePlane
public import CslibFrontier.Foundations.Combinatorics.Expander.Existence
public import CslibFrontier.Foundations.Combinatorics.Expander.Hitting
public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.Extractor.LeftoverHash
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Probability.MinEntropy.Flat
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Algebra.BigOperators.Balance
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging Samplers, Expander Random-Walk Hitting, and Extractor–Sampler Equivalence

An **`(ε, δ)`-averaging sampler** `samp : Ω → ι → U` on finite domains uses a uniformly random
seed `ω : Ω` to produce `|ι|` sample points in `U` whose empirical average
`sampleMean samp f ω = 𝔼 i, f (samp ω i)` approximates the true expectation `𝔼 x, f x` within
additive error `ε` with probability at least `1 - δ`, simultaneously for every `[0, 1]`-valued
function `f : U → ℝ` (`Cslib.Derandomization.IsAveragingSampler`). A weaker **`(ε, δ)`-hitting
sampler** requires that every subset `A ⊆ U` of density at least `ε` is hit by at least one
sample point with probability at least `1 - δ` (`Cslib.Derandomization.IsHittingSampler`).

## Extractor–sampler equivalence

Seeded randomness extractors `ext : Ω → ι → U` (`Cslib.Probability.IsExtractor`) and averaging
samplers share the same underlying bipartite multigraph `Ω → ι → U` and are quantitatively
equivalent:

* **Exact characterization**: `ext` is a `(k, ε)`-extractor if and only if for every source `X` of
  min-entropy at least `k` and every `[0, 1]`-valued function `f`, the `X`-expected sample mean
  stays within `ε` of `𝔼 f` (`isExtractor_iff_abs_expect_sampleMean_sub_le`); for natural `k`, it
  suffices to check all flat distributions on `2^k`-element subsets
  (`isExtractor_iff_flat_sampleMean_sub_le`).
* **Extractor to sampler**: every `(k, ε)`-extractor satisfies strict one-sided tail bounds
  `< 2^k / |Ω|` and is therefore an `(ε, 2 * 2^k / |Ω|)`-averaging sampler
  (`isAveragingSampler_of_isExtractor`, `isAveragingSampler_of_isExtractor_logb`).
* **Sampler to extractor**: even a one-sided indicator averaging bound with parameters `(ε, δ)`
  yields a `(k, ε + δ * |Ω| * 2⁻ᵏ)`-extractor for every `k : ℝ`
  (`isExtractor_of_upper_indicator_bound`, `IsAveragingSampler.isExtractor`). In particular,
  one-sided indicator samplers automatically boost to two-sided `[0, 1]`-valued averaging samplers
  (`isAveragingSampler_of_upper_indicator_bound`).

## Expander neighborhood and random-walk samplers

For a `D`-regular multigraph `G : RotationMap V D` with spectral expansion
`λ = G.spectralExpansion`:

* **Neighborhood sampler**: sampling all `|D|` neighbors of a single uniform vertex `v` uses zero
  extra random bits beyond `log₂ |V|` and gives an `(ε, λ² / (4 ε²))`-averaging sampler
  (`isAveragingSampler_neighborSampler`), improved to `λ^(2k) / (4 ε²)` by graph powering
  (`isAveragingSampler_neighborSampler_pow`).
* **Spectral variance bound for walks**: along a uniformly started `t`-step random walk
  (`expanderWalkSampler G t`), pairwise vertex correlations decay as `λ^|j - i|`
  (`expect_walkAt_mul_walkAt`), bounding the variance of the empirical mean by
  `((1 + λ) / ((1 - λ) (t + 1))) * Var(f)` (`expect_sampleMean_expanderWalk_sub_sq_le`).
* **Random-walk hitting bounds**: for any initial distribution `q : PMF V` with `ℓ²` density ratio
  `l2NormRatio q = √(|V| ∑ v, q(v)²)`, a `t`-step walk stays inside sets `B i` of density at most
  `μ` with probability at most `l2NormRatio q * √μ * (μ + λ (1 - μ))^t`
  (`prob_walkPMF_forall_walkAt_mem_le`), yielding randomness-efficient hitting samplers
  (`isHittingSampler_expanderWalkSampler`, `isHittingSampler_expanderWalkSampler_of_log_le`).
* **Gillman spectral concentration**: analyzing the self-adjoint tilted walk operator
  `E_{r/2} A E_{r/2}` yields the moment-generating bound
  `𝔼 exp (r ∑_{i ≤ t} (f(Xᵢ) - 𝔼 f)) ≤ exp (3 r² (t + 1) / (2 (1 - λ)))` for all
  `0 ≤ r ≤ (1 - λ) / 3` and every `[0, 1]`-valued `f` (`expect_exp_mul_sum_expanderWalk_le`),
  producing exponential tail bounds `2 exp (-(1 - λ) ε² (t + 1) / 6)` for uniform starts
  (`prob_expanderWalk_abs_sampleMean_sub_ge_le`) and
  `2 exp (1 / 6) * l2NormRatio q * exp (-(1 - λ) ε² (t + 1) / 6)` for arbitrary initial
  distributions (`prob_walkPMF_abs_sampleMean_sub_ge_le`).
* **Randomness-efficient samplers and derived extractors**: combining Gillman concentration with
  constant-degree expanders yields `(ε, δ)`-averaging samplers on every finite domain with
  randomness `|V| * |D|^t` for `t = O(log (1 / δ) / ((1 - λ) ε²))`
  (`isAveragingSampler_expanderWalkSampler_of_log_le`,
  `exists_randomnessEfficient_averagingSampler`, `isAveragingSampler_arithmeticExpanderWalk`),
  seeded extractors with logarithmic seed (`isExtractor_expanderWalkSampler`), and averaging
  samplers from universal hashing (`isAveragingSampler_of_isTwoUniversal`,
  `isAveragingSampler_linearHash`).

## Main definitions

* `Cslib.Derandomization.sampleMean`: empirical average of a function over a sampler's outputs.
* `Cslib.Derandomization.IsAveragingSampler`: two-sided `(ε, δ)`-averaging sampler for `[0, 1]`
  functions.
* `Cslib.Derandomization.IsHittingSampler`: `(ε, δ)`-hitting sampler for dense subsets.
* `Cslib.Derandomization.neighborSampler`: single-step expander neighborhood sampler.
* `Cslib.Derandomization.expanderWalkSampler`: `t`-step expander random-walk sampler.
* `Cslib.Derandomization.walkPMF`: law of a `t`-step random walk from an arbitrary initial `PMF`.
* `Cslib.Derandomization.l2NormRatio`: `ℓ²` density ratio `√(|V| ∑ v, q(v)²)` of a distribution `q`.

## Main results

* `Cslib.Derandomization.isExtractor_iff_abs_expect_sampleMean_sub_le`,
  `Cslib.Derandomization.isExtractor_iff_flat_sampleMean_sub_le`: exact characterizations of
  seeded extractors via sample means.
* `Cslib.Derandomization.isAveragingSampler_of_isExtractor`,
  `Cslib.Derandomization.IsAveragingSampler.isExtractor`: quantitative equivalence between seeded
  extractors and averaging samplers.
* `Cslib.Derandomization.isAveragingSampler_neighborSampler`,
  `Cslib.Derandomization.expect_sampleMean_expanderWalk_sub_sq_le`: spectral variance sampler
  bounds.
* `Cslib.Derandomization.prob_walkPMF_forall_walkAt_mem_le`,
  `Cslib.Derandomization.isHittingSampler_expanderWalkSampler_of_log_le`: expander random-walk
  hitting bounds for arbitrary and uniform starts.
* `Cslib.Derandomization.expect_exp_mul_sum_expanderWalk_le`,
  `Cslib.Derandomization.prob_expanderWalk_abs_sampleMean_sub_ge_le`,
  `Cslib.Derandomization.prob_walkPMF_abs_sampleMean_sub_ge_le`: Gillman spectral concentration
  bounds for `[0, 1]`-valued functions.
* `Cslib.Derandomization.isAveragingSampler_expanderWalkSampler_of_log_le`,
  `Cslib.Derandomization.exists_randomnessEfficient_averagingSampler`,
  `Cslib.Derandomization.isExtractor_expanderWalkSampler`: randomness-efficient samplers and
  derived extractors.
-/

public section

namespace Cslib.Derandomization

open Finset Cslib.Probability Cslib.Probability.PMF Cslib.RotationMap
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Helper bridges between `dens`, `Fintype.expect`, and `PMF.uniformOfFintype` -/

private theorem uniformOfFintype_toOuterMeasure_toReal_eq_dens {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    ((PMF.uniformOfFintype α).toOuterMeasure {a | P a}).toReal = (dens {a : α | P a} : ℝ) := by
  rw [toOuterMeasure_uniformOfFintype_toReal, nnratCast_dens]
  simp only [Set.mem_ofPred_eq]

private theorem expect_sq_sub_expect_le_quarter {α : Type*} [Fintype α] [Nonempty α]
    {f : α → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    𝔼 x, (f x - 𝔼 y, f y) ^ 2 ≤ 1 / 4 := by
  rw [Fintype.expect_sub_expect_sq]
  have hsq : 𝔼 x, f x ^ 2 ≤ 𝔼 x, f x :=
    expect_le_expect fun x _ => by
      have hx := hf x
      nlinarith [hx.1, hx.2]
  have hq : (𝔼 x, f x) - (𝔼 x, f x) ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((𝔼 x, f x) - 1 / 2)]
  linarith

private theorem expect_exp_mul_sub_le {α : Type*} [Fintype α] [Nonempty α]
    {f : α → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    𝔼 x, Real.exp (r * (f x - 𝔼 y, f y)) ≤ 1 + r ^ 2 / 4 := by
  have hmean : 𝔼 y, f y ∈ Set.Icc 0 1 :=
    ⟨expect_nonneg fun y _ => (hf y).1,
      (expect_le_expect fun y _ => (hf y).2).trans_eq (Fintype.expect_const (1 : ℝ))⟩
  have hg1 (x : α) : |f x - 𝔼 y, f y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(hf x).1, (hf x).2, hmean.1, hmean.2]
  have hrg (x : α) : |r * (f x - 𝔼 y, f y)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hr0]
    exact (mul_le_of_le_one_right hr0 (hg1 x)).trans hr1
  have h0 : 𝔼 x, (f x - 𝔼 y, f y) = 0 := Fintype.expect_balance f
  calc 𝔼 x, Real.exp (r * (f x - 𝔼 y, f y))
      ≤ 𝔼 x, (1 + r * (f x - 𝔼 y, f y) + r ^ 2 * (f x - 𝔼 y, f y) ^ 2) :=
        expect_le_expect fun x _ => by
          have h := (abs_le.mp ((Real.abs_exp_sub_one_sub_id_le (hrg x)).trans_eq
            (mul_pow r (f x - 𝔼 y, f y) 2))).2
          linarith
    _ = 1 + r * (𝔼 x, (f x - 𝔼 y, f y)) + r ^ 2 * 𝔼 x, (f x - 𝔼 y, f y) ^ 2 := by
        simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const]
    _ ≤ 1 + r ^ 2 / 4 := by
        rw [h0, mul_zero, add_zero]
        nlinarith only [sq_nonneg r, expect_sq_sub_expect_le_quarter hf]

/-! ### Averaging samplers and hitting samplers -/

section SamplerDefs

variable {Ω ι U : Type*}

/-- The empirical average of `f : U → ℝ` over the `|ι|` sample points produced by `samp` on seed
`ω`. -/
@[expose] noncomputable def sampleMean [Fintype ι] (samp : Ω → ι → U) (f : U → ℝ) (ω : Ω) : ℝ :=
  𝔼 i : ι, f (samp ω i)

/-- The sample mean of a `[0, 1]`-valued function lies in `[0, 1]`. -/
theorem sampleMean_mem_Icc [Fintype ι] [Nonempty ι] (samp : Ω → ι → U) {f : U → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (ω : Ω) :
    sampleMean samp f ω ∈ Set.Icc 0 1 := by
  refine ⟨expect_nonneg fun i _ => (hf _).1, ?_⟩
  exact (expect_le_expect fun i _ => (hf _).2).trans_eq (Fintype.expect_const (1 : ℝ))

/-- Complementing a `[0, 1]`-valued function negates its sample-mean deviation. -/
theorem sampleMean_one_sub [Fintype ι] [Nonempty ι] (samp : Ω → ι → U) (f : U → ℝ) (ω : Ω) :
    sampleMean samp (fun x => 1 - f x) ω = 1 - sampleMean samp f ω := by
  simp only [sampleMean, expect_sub_distrib, Fintype.expect_const]

/-- Turning any one-sided upper tail bound valid for all `[0, 1]`-valued functions into a two-sided
tail bound under an arbitrary distribution `p : PMF Ω`. -/
private theorem prob_abs_sampleMean_sub_ge_le_of_upper [Fintype ι] [Nonempty ι] [Fintype U]
    [Nonempty U] (p : PMF Ω) (samp : Ω → ι → U) {ε B : ℝ}
    (hup : ∀ f : U → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
      (p.toOuterMeasure {ω : Ω | ε ≤ sampleMean samp f ω - 𝔼 x, f x}).toReal ≤ B)
    {f : U → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (p.toOuterMeasure {ω : Ω | ε ≤ |sampleMean samp f ω - 𝔼 x, f x|}).toReal ≤ 2 * B := by
  let g : U → ℝ := fun x => 1 - f x
  have hg : ∀ x, g x ∈ Set.Icc 0 1 := fun x => ⟨by linarith [(hf x).2], by linarith [(hf x).1]⟩
  have hgmean : 𝔼 x, g x = 1 - 𝔼 x, f x := by
    simp only [g, expect_sub_distrib, Fintype.expect_const]
  have h1 := hup f hf
  have h2 := hup g hg
  have hlow_eq :
      {ω : Ω | sampleMean samp f ω ≤ (𝔼 x, f x) - ε} =
      {ω : Ω | ε ≤ sampleMean samp g ω - 𝔼 x, g x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, g, sampleMean_one_sub, hgmean]
    constructor <;> intro hω <;> linarith
  have hup_eq :
      {ω : Ω | (𝔼 x, f x) + ε ≤ sampleMean samp f ω} =
      {ω : Ω | ε ≤ sampleMean samp f ω - 𝔼 x, f x} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hω <;> linarith
  have htwo := toOuterMeasure_abs_sub_ge_toReal_le p (sampleMean samp f) (𝔼 x, f x) ε
  rw [hup_eq, hlow_eq] at htwo
  linarith

/-- An **`(ε, δ)`-averaging sampler**: for every `[0, 1]`-valued function `f` on `U`, a uniformly
random seed `ω : Ω` yields an empirical average `sampleMean samp f ω` that deviates from the true
mean `𝔼 x, f x` by more than `ε` with probability at most `δ`. -/
@[expose] def IsAveragingSampler [Fintype Ω] [Nonempty Ω] [Fintype ι] [Fintype U]
    (samp : Ω → ι → U) (ε δ : ℝ) : Prop :=
  ∀ f : U → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
    ((PMF.uniformOfFintype Ω).toOuterMeasure
      {ω : Ω | ε < |sampleMean samp f ω - 𝔼 x, f x|}).toReal ≤ δ

/-- An **`(ε, δ)`-hitting sampler**: for every subset `A ⊆ U` of density at least `ε`, a uniformly
random seed `ω : Ω` misses `A` at every sample coordinate with probability at most `δ`. -/
@[expose] def IsHittingSampler [Fintype Ω] [Nonempty Ω] [Fintype U]
    (samp : Ω → ι → U) (ε δ : ℝ) : Prop :=
  ∀ A : Finset U, ε ≤ (dens A : ℝ) →
    ((PMF.uniformOfFintype Ω).toOuterMeasure {ω : Ω | ∀ i : ι, samp ω i ∉ A}).toReal ≤ δ

/-- Averaging samplers remain valid under larger error `ε'` and larger failure probability `δ'`. -/
theorem IsAveragingSampler.mono [Fintype Ω] [Nonempty Ω] [Fintype ι] [Fintype U]
    {samp : Ω → ι → U} {ε ε' δ δ' : ℝ}
    (h : IsAveragingSampler samp ε δ) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    IsAveragingSampler samp ε' δ' := fun f hf =>
  ((toOuterMeasure_toReal_mono _ fun _ hω => hε.trans_lt hω).trans (h f hf)).trans hδ

/-- Hitting samplers remain valid for denser target sets `ε'` and larger failure probability `δ'`.
-/
theorem IsHittingSampler.mono [Fintype Ω] [Nonempty Ω] [Fintype U]
    {samp : Ω → ι → U} {ε ε' δ δ' : ℝ}
    (h : IsHittingSampler samp ε δ) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    IsHittingSampler samp ε' δ' := fun A hA =>
  (h A (hε.trans hA)).trans hδ

/-- Every `(ε, δ)`-averaging sampler is an `(ε', δ)`-hitting sampler for every `ε' > ε`: any seed
missing a set `A` of density `≥ ε' > ε` produces sample mean `0`, which deviates from `dens A` by
more than `ε`. -/
theorem IsAveragingSampler.isHittingSampler_of_lt [Fintype Ω] [Nonempty Ω] [Fintype ι]
    [Fintype U] {samp : Ω → ι → U} {ε ε' δ : ℝ}
    (h : IsAveragingSampler samp ε δ) (hε : ε < ε') :
    IsHittingSampler samp ε' δ := by
  classical
  intro A hA
  let f : U → ℝ := fun x => if x ∈ A then 1 else 0
  have hf : ∀ x, f x ∈ Set.Icc 0 1 := fun x => by
    dsimp only [f]; split_ifs <;> norm_num
  have hmean : 𝔼 x, f x = (dens A : ℝ) := Fintype.expect_boole_mem A
  have hd0 : (0 : ℝ) ≤ (dens A : ℝ) := by positivity
  refine (toOuterMeasure_toReal_mono _ ?_).trans (h f hf)
  intro ω hω
  have hzero : sampleMean samp f ω = 0 := by
    simp only [sampleMean, f]
    exact (expect_congr rfl fun i _ => ite_eq_right (hω i)).trans (expect_const_zero _)
  simp only [Set.mem_ofPred_eq, hzero, hmean, zero_sub, abs_neg, abs_of_nonneg hd0]
  exact hε.trans_le hA

/-- **Non-vacuity negative witness (constant sampler)**: on a nontrivial finite domain `U`, a
constant sampler fails to be an `(ε, δ)`-averaging sampler whenever `ε < 1 - 1 / |U|` and `δ < 1`.
-/
theorem not_isAveragingSampler_const [Fintype Ω] [Nonempty Ω] [Fintype ι] [Nonempty ι]
    [Fintype U] [Nontrivial U] (u₀ : U) {ε δ : ℝ}
    (hε : ε < 1 - (Fintype.card U : ℝ)⁻¹) (hδ : δ < 1) :
    ¬ IsAveragingSampler (fun (_ : Ω) (_ : ι) => u₀) ε δ := by
  classical
  intro h
  let f : U → ℝ := fun x => if x = u₀ then 1 else 0
  have hf : ∀ x, f x ∈ Set.Icc 0 1 := fun x => by
    dsimp only [f]; split_ifs <;> norm_num
  have hmean : 𝔼 x, f x = (Fintype.card U : ℝ)⁻¹ := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [f, div_eq_mul_inv]
  have hsamp (ω : Ω) : sampleMean (fun (_ : Ω) (_ : ι) => u₀) f ω = 1 := by
    simp [sampleMean, f]
  have hUge : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos (α := U)
  have hinv_le : (Fintype.card U : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hUge
  have hevent : {ω : Ω | ε < |sampleMean (fun (_ : Ω) (_ : ι) => u₀) f ω - 𝔼 x, f x|} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hsamp, hmean,
      abs_of_nonneg (sub_nonneg.mpr hinv_le)]
    exact hε
  have hprob := h f hf
  have huniv : (PMF.uniformOfFintype Ω).toOuterMeasure Set.univ = 1 :=
    ((PMF.uniformOfFintype Ω).toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  rw [hevent, huniv, ENNReal.toReal_one] at hprob
  linarith

/-- **Non-vacuity negative witness (single-sample impossibility on `Bool`)**: no sampler taking a
single sample point (`Subsingleton ι`) can be an `(ε, δ)`-averaging sampler on `Bool` for any
`ε < 1 / 2` and `δ < 1`. -/
theorem not_isAveragingSampler_of_subsingleton_bool [Fintype Ω] [Nonempty Ω]
    [Fintype ι] [Nonempty ι] [Subsingleton ι]
    (samp : Ω → ι → Bool) {ε δ : ℝ} (hε : ε < 1 / 2) (hδ : δ < 1) :
    ¬ IsAveragingSampler samp ε δ := by
  intro h
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  let f : Bool → ℝ := fun b => if b then 1 else 0
  have hf : ∀ b, f b ∈ Set.Icc 0 1 := fun b => by
    cases b <;> norm_num [f]
  have hmean : 𝔼 b, f b = 1 / 2 := by
    rw [Fintype.expect_bool]
    norm_num [f]
  have hevent : {ω : Ω | ε < |sampleMean samp f ω - 𝔼 b, f b|} = Set.univ := by
    ext ω
    have hsm : sampleMean samp f ω = f (samp ω i₀) := by
      rw [sampleMean, show (fun i : ι => f (samp ω i)) = fun _ => f (samp ω i₀) from
        funext fun i => congrArg (fun j => f (samp ω j)) (Subsingleton.elim i i₀),
        Fintype.expect_const]
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hsm, hmean]
    cases samp ω i₀ <;> norm_num [f] <;> linarith
  have hprob := h f hf
  have huniv : (PMF.uniformOfFintype Ω).toOuterMeasure Set.univ = 1 :=
    ((PMF.uniformOfFintype Ω).toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  rw [hevent, huniv, ENNReal.toReal_one] at hprob
  linarith

end SamplerDefs

/-! ### Exact quantitative equivalence between seeded extractors and averaging samplers -/

section ExtractorEquivalence

variable {Ω ι U : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [Nonempty ι]
  [Fintype U] [Nonempty U]

omit [Nonempty Ω] [Nonempty U] in
/-- The expected value of `f` under the extractor output `ext(source, U_ι)` equals the
`source`-weighted expectation of the sample mean `sampleMean ext f`. -/
theorem sum_extractor_output_mul (ext : Ω → ι → U) (source : PMF Ω) (f : U → ℝ) :
    ∑ u, ((source.bind fun ω => (PMF.uniformOfFintype ι).map fun i => ext ω i) u).toReal * f u =
      ∑ ω, (source ω).toReal * sampleMean ext f ω := by
  classical
  have hinner (ω : Ω) :
      ∑ u, (((PMF.uniformOfFintype ι).map fun i => ext ω i) u).toReal * f u =
        sampleMean ext f ω := by
    have hmap (u : U) :
        (((PMF.uniformOfFintype ι).map fun i => ext ω i) u).toReal =
          ∑ i : ι, if u = ext ω i then ((PMF.uniformOfFintype ι) i).toReal else 0 := by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
      · refine sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      · intro i _
        split_ifs <;> simp
    simp_rw [hmap, sum_mul]
    rw [sum_comm]
    have hsingle (i : ι) :
        ∑ u : U, (if u = ext ω i then ((PMF.uniformOfFintype ι) i).toReal else 0) * f u =
          ((PMF.uniformOfFintype ι) i).toReal * f (ext ω i) := by
      simp [ite_mul]
    simp_rw [hsingle]
    exact sum_uniformOfFintype_toReal_mul (fun i => f (ext ω i))
  simp_rw [bind_apply_toReal, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  simp_rw [mul_assoc, ← mul_sum, hinner]

omit [Nonempty U] in
/-- For two finite distributions `p, q : PMF U`, any `[0, 1]`-valued test function changes its
expectation by at most `dist p q`. -/
private theorem abs_sum_mul_sub_le_dist_of_mem_Icc (p q : PMF U) {f : U → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    |(∑ x, (p x).toReal * f x) - ∑ x, (q x).toReal * f x| ≤ dist p q := by
  let score : U → ℝ := fun x => f x - 1 / 2
  have hscore (x : U) : |score x| ≤ 1 / 2 := by
    rw [abs_le]
    dsimp only [score]
    constructor <;> linarith [(hf x).1, (hf x).2]
  have hshift (r : PMF U) :
      ∑ x, (r x).toReal * score x = (∑ x, (r x).toReal * f x) - 1 / 2 := by
    simp only [score, mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, one_mul]
  have h := abs_sum_mul_sub_le p q score hscore
  rw [hshift, hshift] at h
  linarith [show |(∑ x, (p x).toReal * f x) - 1 / 2 - ((∑ x, (q x).toReal * f x) - 1 / 2)| =
      |(∑ x, (p x).toReal * f x) - ∑ x, (q x).toReal * f x| by ring_nf]

omit [Nonempty Ω] in
/-- For any distribution `source : PMF Ω` and any `[0, 1]`-valued function `f`, the gap between the
`source`-expected sample mean and the true mean is at most the statistical distance of
`ext(source, U_ι)` from uniform. -/
theorem abs_sum_mul_sampleMean_sub_le_dist (ext : Ω → ι → U) (source : PMF Ω) {f : U → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    |(∑ ω, (source ω).toReal * sampleMean ext f ω) - 𝔼 x, f x| ≤
      dist (source.bind fun ω => (PMF.uniformOfFintype ι).map fun i => ext ω i)
        (PMF.uniformOfFintype U) := by
  rw [← sum_extractor_output_mul, ← sum_uniformOfFintype_toReal_mul f]
  exact abs_sum_mul_sub_le_dist_of_mem_Icc _ _ hf

omit [Nonempty Ω] in
/-- Statistical distance from uniform is attained by an indicator test function on `U`: there
exists a subset `T : Finset U` whose `source`-expected sample mean exceeds `dens T` by exactly
`dist (ext(source, U_ι)) (uniformOfFintype U)`. -/
theorem exists_finset_sum_mul_sampleMean_sub_eq_dist [DecidableEq U] (ext : Ω → ι → U)
    (source : PMF Ω) :
    ∃ T : Finset U,
      (∑ ω, (source ω).toReal * sampleMean ext (fun x => if x ∈ T then 1 else 0) ω) -
        (dens T : ℝ) =
      dist (source.bind fun ω => (PMF.uniformOfFintype ι).map fun i => ext ω i)
        (PMF.uniformOfFintype U) := by
  classical
  let out := source.bind fun ω => (PMF.uniformOfFintype ι).map fun i => ext ω i
  let T : Finset U := univ.filter fun x =>
    ((PMF.uniformOfFintype U) x).toReal < (out x).toReal
  refine ⟨T, ?_⟩
  rw [← sum_extractor_output_mul, ← Fintype.expect_boole_mem T, ← sum_uniformOfFintype_toReal_mul,
    dist_eq_sum_filter_lt]
  change (∑ x, (out x).toReal * (if x ∈ T then (1 : ℝ) else 0)) -
      ∑ x, ((PMF.uniformOfFintype U) x).toReal * (if x ∈ T then (1 : ℝ) else 0) =
    ∑ x ∈ T, ((out x).toReal - ((PMF.uniformOfFintype U) x).toReal)
  rw [← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have hx' : x ∈ T ↔ ((PMF.uniformOfFintype U) x).toReal < (out x).toReal := by
    simp only [T, mem_filter, mem_univ, true_and]
  by_cases hx : x ∈ T
  · simp only [hx, hx'.mp hx, ite_true, mul_one]
  · simp only [hx, mt hx'.mpr hx, ite_false, mul_zero, sub_self]

omit [Nonempty Ω] in
/-- **Exact sample-mean characterization of seeded extractors**: `ext` is a `(k, ε)`-extractor if
and only if for every `k`-source `source` and every `[0, 1]`-valued function `f`, the
`source`-expected sample mean lies within `ε` of `𝔼 f`. -/
theorem isExtractor_iff_abs_expect_sampleMean_sub_le (ext : Ω → ι → U) (k ε : ℝ) :
    IsExtractor ext k ε ↔
      ∀ source : PMF Ω, k ≤ minEntropy source →
        ∀ f : U → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
          |(∑ ω, (source ω).toReal * sampleMean ext f ω) - 𝔼 x, f x| ≤ ε := by
  classical
  constructor
  · intro hext source hsource f hf
    exact (abs_sum_mul_sampleMean_sub_le_dist ext source hf).trans (hext source hsource)
  · intro h source hsource
    obtain ⟨T, hT⟩ := exists_finset_sum_mul_sampleMean_sub_eq_dist ext source
    let f : U → ℝ := fun x => if x ∈ T then 1 else 0
    have hf : ∀ x, f x ∈ Set.Icc 0 1 := fun x => by dsimp only [f]; split_ifs <;> norm_num
    have hmean : 𝔼 x, f x = (dens T : ℝ) := Fintype.expect_boole_mem T
    have hb := h source hsource f hf
    rw [hmean, hT] at hb
    exact (le_abs_self _).trans hb

/-- **Extractor to one-sided upper tail**: for a `(k, ε)`-extractor and any `[0, 1]`-valued `f`,
strictly fewer than `2^k` seeds overestimate `𝔼 f` by more than `ε`, so the upper-tail failure
probability is strictly less than `2^k / |Ω|`. -/
theorem prob_sampleMean_sub_gt_lt_of_isExtractor {ext : Ω → ι → U} {k ε : ℝ}
    (h : IsExtractor ext k ε) {f : U → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    ((PMF.uniformOfFintype Ω).toOuterMeasure
      {ω : Ω | ε < sampleMean ext f ω - 𝔼 x, f x}).toReal <
      (2 : ℝ) ^ k / Fintype.card Ω := by
  classical
  set B : Finset Ω := univ.filter fun ω => ε < sampleMean ext f ω - 𝔼 x, f x
  have hprob : ((PMF.uniformOfFintype Ω).toOuterMeasure
      {ω : Ω | ε < sampleMean ext f ω - 𝔼 x, f x}).toReal =
      (B.card : ℝ) / Fintype.card Ω := by
    rw [toOuterMeasure_uniformOfFintype_toReal]
    rfl
  rw [hprob]
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  refine div_lt_div_of_pos_right ?_ hΩ
  by_contra hle
  push Not at hle
  have hBpos : (0 : ℝ) < B.card := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos k) hle
  have hBne : B.Nonempty := card_pos.mp (by exact_mod_cast hBpos)
  have hent : k ≤ minEntropy (uniformOfFinset B hBne) := by
    rw [minEntropy_uniformOfFinset]
    exact (Real.le_logb_iff_rpow_le (by norm_num) hBpos).mpr hle
  have hupper := (isExtractor_iff_abs_expect_sampleMean_sub_le ext k ε).mp h
    (uniformOfFinset B hBne) hent f hf
  rw [sum_uniformOfFinset_toReal_mul] at hupper
  have hstrict : ε < (𝔼 ω ∈ B, sampleMean ext f ω) - 𝔼 x, f x := by
    rw [show (𝔼 ω ∈ B, sampleMean ext f ω) - 𝔼 x, f x =
        𝔼 ω ∈ B, (sampleMean ext f ω - 𝔼 x, f x) by
      rw [expect_sub_distrib, expect_const hBne]]
    rw [expect_eq_sum_div_card, lt_div_iff₀ hBpos]
    calc ε * (B.card : ℝ) = ∑ _ω ∈ B, ε := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ < ∑ ω ∈ B, (sampleMean ext f ω - 𝔼 x, f x) :=
          sum_lt_sum_of_nonempty hBne fun ω hω => (mem_filter.mp hω).2
  linarith [(le_abs_self _).trans hupper]

/-- **Extractor to one-sided lower tail**: for a `(k, ε)`-extractor and any `[0, 1]`-valued `f`,
the lower-tail failure probability `{ω | ε < 𝔼 f - sampleMean ext f ω}` is strictly less than
`2^k / |Ω|`. -/
theorem prob_sub_sampleMean_gt_lt_of_isExtractor {ext : Ω → ι → U} {k ε : ℝ}
    (h : IsExtractor ext k ε) {f : U → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    ((PMF.uniformOfFintype Ω).toOuterMeasure
      {ω : Ω | ε < (𝔼 x, f x) - sampleMean ext f ω}).toReal <
      (2 : ℝ) ^ k / Fintype.card Ω := by
  let g : U → ℝ := fun x => 1 - f x
  have hg : ∀ x, g x ∈ Set.Icc 0 1 := fun x => ⟨by linarith [(hf x).2], by linarith [(hf x).1]⟩
  have hmean : 𝔼 x, g x = 1 - 𝔼 x, f x := by
    simp only [g, expect_sub_distrib, Fintype.expect_const]
  have heq : {ω : Ω | ε < (𝔼 x, f x) - sampleMean ext f ω} =
      {ω : Ω | ε < sampleMean ext g ω - 𝔼 x, g x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, g, sampleMean_one_sub, hmean]
    constructor <;> intro hω <;> linarith
  rw [heq]
  exact prob_sampleMean_sub_gt_lt_of_isExtractor h hg

/-- **Extractor to averaging sampler**: every `(k, ε)`-extractor is an
`(ε, 2 * 2^k / |Ω|)`-averaging sampler. -/
theorem isAveragingSampler_of_isExtractor {ext : Ω → ι → U} {k ε : ℝ}
    (h : IsExtractor ext k ε) :
    IsAveragingSampler ext ε (2 * (2 : ℝ) ^ k / Fintype.card Ω) := by
  intro f hf
  have hsub : {ω : Ω | ε < |sampleMean ext f ω - 𝔼 x, f x|} ⊆
      {ω : Ω | ε < sampleMean ext f ω - 𝔼 x, f x} ∪
      {ω : Ω | ε < (𝔼 x, f x) - sampleMean ext f ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases lt_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  have hunion :
      ((PMF.uniformOfFintype Ω).toOuterMeasure
        {ω : Ω | ε < |sampleMean ext f ω - 𝔼 x, f x|}).toReal ≤
      ((PMF.uniformOfFintype Ω).toOuterMeasure
        {ω : Ω | ε < sampleMean ext f ω - 𝔼 x, f x}).toReal +
      ((PMF.uniformOfFintype Ω).toOuterMeasure
        {ω : Ω | ε < (𝔼 x, f x) - sampleMean ext f ω}).toReal :=
    ENNReal.toReal_le_add
      ((MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _))
      (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
  have h1 := prob_sampleMean_sub_gt_lt_of_isExtractor h hf
  have h2 := prob_sub_sampleMean_gt_lt_of_isExtractor h hf
  have hadd : (2 : ℝ) ^ k / Fintype.card Ω + (2 : ℝ) ^ k / Fintype.card Ω =
      2 * (2 : ℝ) ^ k / Fintype.card Ω := by ring
  linarith

/-- **Extractor to averaging sampler (target failure probability form)**: a
`(log₂ (δ * |Ω| / 2), ε)`-extractor is an `(ε, δ)`-averaging sampler for any `δ > 0`. -/
theorem isAveragingSampler_of_isExtractor_logb {ext : Ω → ι → U} {ε δ : ℝ} (hδ : 0 < δ)
    (h : IsExtractor ext (Real.logb 2 (δ * Fintype.card Ω / 2)) ε) :
    IsAveragingSampler ext ε δ := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hpos : 0 < δ * Fintype.card Ω / 2 := by positivity
  refine (isAveragingSampler_of_isExtractor h).mono le_rfl ?_
  rw [Real.rpow_logb two_pos (by norm_num) hpos]
  have hcalc : 2 * (δ * Fintype.card Ω / 2) / Fintype.card Ω = δ := by field_simp
  exact hcalc.le

/-- **One-sided indicator sampler to extractor**: if for every subset `T : Finset U` the fraction of
seeds where `sampleMean samp 1_T ω - dens T > ε` is at most `δ` (with `0 ≤ ε`), then `samp` is a
`(k, ε + δ * |Ω| * 2⁻ᵏ)`-extractor for every `k : ℝ`. -/
theorem isExtractor_of_upper_indicator_bound [DecidableEq U] {samp : Ω → ι → U} {ε δ : ℝ}
    (hε : 0 ≤ ε)
    (hsamp : ∀ T : Finset U,
      ((PMF.uniformOfFintype Ω).toOuterMeasure
        {ω : Ω | ε < sampleMean samp (fun x => if x ∈ T then 1 else 0) ω - (dens T : ℝ)}).toReal
          ≤ δ) (k : ℝ) :
    IsExtractor samp k (ε + δ * Fintype.card Ω * (2 : ℝ) ^ (-k)) := by
  classical
  intro source hsource
  obtain ⟨T, hT⟩ := exists_finset_sum_mul_sampleMean_sub_eq_dist samp source
  rw [← hT]
  let f : U → ℝ := fun x => if x ∈ T then 1 else 0
  have hf : ∀ x, f x ∈ Set.Icc 0 1 := fun x => by dsimp only [f]; split_ifs <;> norm_num
  set B : Finset Ω := univ.filter fun ω => ε < sampleMean samp f ω - (dens T : ℝ)
  have hBcard : (B.card : ℝ) ≤ δ * Fintype.card Ω := by
    have hb := hsamp T
    rw [toOuterMeasure_uniformOfFintype_toReal] at hb
    have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
    exact (div_le_iff₀ hΩ).mp hb
  have hmass : ∑ ω ∈ B, (source ω).toReal ≤ δ * Fintype.card Ω * (2 : ℝ) ^ (-k) := by
    calc ∑ ω ∈ B, (source ω).toReal
        ≤ ∑ _ω ∈ B, (2 : ℝ) ^ (-k) :=
          sum_le_sum fun ω _ => (le_minEntropy_iff source).mp hsource ω
      _ = (B.card : ℝ) * (2 : ℝ) ^ (-k) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ δ * Fintype.card Ω * (2 : ℝ) ^ (-k) :=
          mul_le_mul_of_nonneg_right hBcard (by positivity)
  have hsplit :
      (∑ ω, (source ω).toReal * sampleMean samp f ω) - (dens T : ℝ) =
        (∑ ω ∈ B, (source ω).toReal * (sampleMean samp f ω - (dens T : ℝ))) +
        (∑ ω ∈ Bᶜ, (source ω).toReal * (sampleMean samp f ω - (dens T : ℝ))) := by
    conv_lhs =>
      rw [show (dens T : ℝ) = ∑ ω, (source ω).toReal * (dens T : ℝ) by
        rw [← sum_mul, sum_toReal, one_mul]]
    rw [← sum_sub_distrib, ← sum_add_sum_compl B]
    congr 1 <;> exact sum_congr rfl fun ω _ => (mul_sub _ _ _).symm
  rw [hsplit]
  have hbad :
      ∑ ω ∈ B, (source ω).toReal * (sampleMean samp f ω - (dens T : ℝ)) ≤
        ∑ ω ∈ B, (source ω).toReal := by
    refine sum_le_sum fun ω _ => ?_
    have h1 : sampleMean samp f ω ≤ 1 := (sampleMean_mem_Icc samp hf ω).2
    have h0 : (0 : ℝ) ≤ (dens T : ℝ) := by positivity
    nlinarith [ENNReal.toReal_nonneg (a := source ω)]
  have hgood :
      ∑ ω ∈ Bᶜ, (source ω).toReal * (sampleMean samp f ω - (dens T : ℝ)) ≤ ε := by
    calc ∑ ω ∈ Bᶜ, (source ω).toReal * (sampleMean samp f ω - (dens T : ℝ))
        ≤ ∑ ω ∈ Bᶜ, (source ω).toReal * ε := by
          refine sum_le_sum fun ω hω => ?_
          have hle : sampleMean samp f ω - (dens T : ℝ) ≤ ε :=
            not_lt.mp fun hlt => (mem_compl.mp hω) (mem_filter.mpr ⟨mem_univ ω, hlt⟩)
          exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
      _ = (∑ ω ∈ Bᶜ, (source ω).toReal) * ε := (sum_mul _ _ _).symm
      _ ≤ 1 * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε
          calc ∑ ω ∈ Bᶜ, (source ω).toReal
              ≤ ∑ ω, (source ω).toReal :=
                sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
            _ = 1 := sum_toReal source
      _ = ε := one_mul ε
  linarith

/-- **Averaging sampler to extractor**: every `(ε, δ)`-averaging sampler (with `0 ≤ ε`) is a
`(k, ε + δ * |Ω| * 2⁻ᵏ)`-extractor for every min-entropy threshold `k : ℝ`. -/
theorem IsAveragingSampler.isExtractor {samp : Ω → ι → U} {ε δ : ℝ}
    (h : IsAveragingSampler samp ε δ) (hε : 0 ≤ ε) (k : ℝ) :
    IsExtractor samp k (ε + δ * Fintype.card Ω * (2 : ℝ) ^ (-k)) := by
  classical
  exact isExtractor_of_upper_indicator_bound hε (fun T => by
    let f : U → ℝ := fun x => if x ∈ T then 1 else 0
    have hf : ∀ x, f x ∈ Set.Icc 0 1 := fun x => by dsimp only [f]; split_ifs <;> norm_num
    have hmean : 𝔼 x, f x = (dens T : ℝ) := Fintype.expect_boole_mem T
    refine (toOuterMeasure_toReal_mono _ ?_).trans (h f hf)
    intro ω hω
    simp only [Set.mem_ofPred_eq, hmean] at hω ⊢
    exact hω.trans_le (le_abs_self _)) k

/-- **Averaging sampler to extractor (logarithmic entropy form)**: an `(ε, δ)`-averaging sampler
with `0 ≤ ε`, `0 < δ`, and `0 < η` is a `(log₂ (δ * |Ω| / η), ε + η)`-extractor. -/
theorem IsAveragingSampler.isExtractor_of_logb {samp : Ω → ι → U} {ε δ η : ℝ}
    (h : IsAveragingSampler samp ε δ) (hε : 0 ≤ ε) (hδ : 0 < δ) (hη : 0 < η) :
    IsExtractor samp (Real.logb 2 (δ * Fintype.card Ω / η)) (ε + η) := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hpos : 0 < δ * Fintype.card Ω / η := by positivity
  refine (h.isExtractor hε _).mono le_rfl ?_
  rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hpos]
  have hcalc : ε + δ * Fintype.card Ω * (δ * Fintype.card Ω / η)⁻¹ = ε + η := by field_simp
  exact hcalc.le

/-- **Averaging sampler to extractor (balanced-error form)**: an `(ε / 2, δ * ε / 2)`-averaging
sampler with `0 < ε` and `0 < δ` is a `(log₂ (δ * |Ω|), ε)`-extractor. -/
theorem IsAveragingSampler.isExtractor_of_half {samp : Ω → ι → U} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (h : IsAveragingSampler samp (ε / 2) (δ * ε / 2)) :
    IsExtractor samp (Real.logb 2 (δ * Fintype.card Ω)) ε := by
  have h1 := h.isExtractor_of_logb (by positivity) (by positivity) (by positivity : 0 < ε / 2)
  have harg : δ * ε / 2 * Fintype.card Ω / (ε / 2) = δ * Fintype.card Ω := by field_simp
  have herr : ε / 2 + ε / 2 = ε := by ring
  simpa only [harg, herr] using h1

/-- **Boosting one-sided indicator samplers to two-sided `[0, 1]` averaging samplers**: any map
whose one-sided upper tail on indicator functions is bounded by `δ` at error `ε ≥ 0` is a two-sided
`(ε + η, 2 * δ / η)`-averaging sampler for all `[0, 1]`-valued functions, for every `η > 0`. -/
theorem isAveragingSampler_of_upper_indicator_bound [DecidableEq U] {samp : Ω → ι → U} {ε δ η : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hη : 0 < η)
    (hsamp : ∀ T : Finset U,
      ((PMF.uniformOfFintype Ω).toOuterMeasure
        {ω : Ω | ε < sampleMean samp (fun x => if x ∈ T then 1 else 0) ω - (dens T : ℝ)}).toReal
          ≤ δ) :
    IsAveragingSampler samp (ε + η) (2 * δ / η) := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hpos : 0 < δ * Fintype.card Ω / η := by positivity
  have hext : IsExtractor samp (Real.logb 2 (δ * Fintype.card Ω / η)) (ε + η) := by
    refine (isExtractor_of_upper_indicator_bound hε hsamp _).mono le_rfl ?_
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hpos]
    have hcalc : ε + δ * Fintype.card Ω * (δ * Fintype.card Ω / η)⁻¹ = ε + η := by field_simp
    exact hcalc.le
  refine (isAveragingSampler_of_isExtractor hext).mono le_rfl ?_
  rw [Real.rpow_logb two_pos (by norm_num) hpos]
  have hcalc : 2 * (δ * Fintype.card Ω / η) / Fintype.card Ω = 2 * δ / η := by field_simp
  exact hcalc.le

/-- **Averaging samplers from two-universal hashing**: via the leftover hash lemma, any
two-universal hash family `hash : Seed → Input → Output` is an `(ε, δ)`-averaging sampler whenever
`log₂ |Output| + 2 log₂ (1 / (2 ε)) ≤ log₂ (δ * |Input| / 2)`. -/
theorem isAveragingSampler_of_isTwoUniversal {hash : ι → Ω → U}
    (hhash : IsTwoUniversal (PMF.uniformOfFintype ι) hash) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hk : Real.logb 2 (Fintype.card U) + 2 * Real.logb 2 (2 * ε)⁻¹ ≤
      Real.logb 2 (δ * Fintype.card Ω / 2)) :
    IsAveragingSampler (fun ω i => hash i ω) ε δ := by
  have hstr := hhash.isStrongExtractor_of_logb_le (by positivity : 0 < 2 * ε) hk
  have hext : IsExtractor (fun ω i => hash i ω) (Real.logb 2 (δ * Fintype.card Ω / 2)) ε := by
    simpa only [show 2 * ε / 2 = ε by ring] using hstr.isExtractor
  exact isAveragingSampler_of_isExtractor_logb hδ hext

/-- **Concrete averaging sampler from Boolean linear hashing**: multiplying an `n`-bit seed by a
random `m × n` Boolean matrix yields an `(ε, δ)`-averaging sampler on `BitString m` whenever
`m + 2 log₂ (1 / (2 ε)) ≤ n - log₂ (2 / δ)`. -/
theorem isAveragingSampler_linearHash (n m : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hk : (m : ℝ) + 2 * Real.logb 2 (2 * ε)⁻¹ ≤ (n : ℝ) - Real.logb 2 (2 / δ)) :
    IsAveragingSampler (fun (x : BitString n) (rows : Fin m → BitString n) =>
      Cslib.BitString.LinearHash.hash rows x) ε δ := by
  have hcard : Real.logb 2 (δ * Fintype.card (BitString n) / 2) =
      (n : ℝ) - Real.logb 2 (2 / δ) := by
    have hcard_eq : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by simp
    rw [hcard_eq, show δ * (2 : ℝ) ^ n / 2 = (2 : ℝ) ^ n / (2 / δ) by field_simp,
      Real.logb_div (by positivity) (by positivity), Real.logb_two_pow]
  have hstr := Cslib.BitString.LinearHash.isStrongExtractor n m
    (by positivity : 0 < 2 * ε) (k := Real.logb 2 (δ * Fintype.card (BitString n) / 2))
    (by rwa [hcard])
  have hext : IsExtractor
      (fun (x : BitString n) (rows : Fin m → BitString n) =>
        Cslib.BitString.LinearHash.hash rows x)
      (Real.logb 2 (δ * Fintype.card (BitString n) / 2)) ε := by
    simpa only [show 2 * ε / 2 = ε by ring] using hstr.isExtractor
  exact isAveragingSampler_of_isExtractor_logb hδ hext

end ExtractorEquivalence

section FlatCharacterization

variable {Ω ι U : Type*} [Finite Ω] [Fintype ι] [Nonempty ι] [Fintype U] [Nonempty U]

/-- **Flat-source sample-mean characterization of seeded extractors**: for a natural-number
min-entropy threshold `k`, `ext` is a `(k, ε)`-extractor if and only if every `2^k`-element subset
`S ⊆ Ω` has average sample mean within `ε` of `𝔼 f` for every `[0, 1]`-valued function `f`. -/
theorem isExtractor_iff_flat_sampleMean_sub_le (ext : Ω → ι → U) (k : ℕ) (ε : ℝ) :
    IsExtractor ext (k : ℝ) ε ↔
      ∀ S : Finset Ω, S.card = 2 ^ k →
        ∀ f : U → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
          |(𝔼 ω ∈ S, sampleMean ext f ω) - 𝔼 x, f x| ≤ ε := by
  have := Fintype.ofFinite Ω
  constructor
  · intro hext S hS f hf
    have hne : S.Nonempty := card_ne_zero.mp (hS.trans_ne (pow_ne_zero k two_ne_zero))
    have hent : (k : ℝ) ≤ minEntropy (uniformOfFinset S hne) := by
      rw [minEntropy_uniformOfFinset, hS, Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
    have havg :
        ∑ ω, ((uniformOfFinset S hne) ω).toReal * sampleMean ext f ω =
          𝔼 ω ∈ S, sampleMean ext f ω :=
      sum_uniformOfFinset_toReal_mul S hne (sampleMean ext f)
    rw [← havg]
    exact (isExtractor_iff_abs_expect_sampleMean_sub_le ext k ε).mp hext _ hent f hf
  · intro hflat
    rw [isExtractor_iff_abs_expect_sampleMean_sub_le]
    intro source hsource f hf
    obtain ⟨mix, hmix⟩ := exists_eq_bind_uniformOfFinset_of_le_minEntropy source hsource
    rw [hmix]
    have hrewrite :
        ∑ ω, ((mix.bind fun S =>
            uniformOfFinset S.1 (card_ne_zero.mp (S.2.trans_ne (pow_ne_zero k two_ne_zero)))) ω
          ).toReal * sampleMean ext f ω =
        ∑ S : {S : Finset Ω // S.card = 2 ^ k},
          (mix S).toReal * (𝔼 ω ∈ S.1, sampleMean ext f ω) := by
      simp_rw [bind_apply_toReal, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      simp_rw [mul_assoc, ← mul_sum, sum_uniformOfFinset_toReal_mul]
    rw [hrewrite, show (𝔼 x, f x) = ∑ S : {S : Finset Ω // S.card = 2 ^ k},
        (mix S).toReal * 𝔼 x, f x by rw [← sum_mul, sum_toReal, one_mul],
      ← sum_sub_distrib]
    simp_rw [← mul_sub]
    calc
      |∑ S : {S : Finset Ω // S.card = 2 ^ k},
          (mix S).toReal * ((𝔼 ω ∈ S.1, sampleMean ext f ω) - 𝔼 x, f x)|
        ≤ ∑ S : {S : Finset Ω // S.card = 2 ^ k},
            |(mix S).toReal * ((𝔼 ω ∈ S.1, sampleMean ext f ω) - 𝔼 x, f x)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ S : {S : Finset Ω // S.card = 2 ^ k}, (mix S).toReal * ε := by
          refine sum_le_sum fun S _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hflat S.1 S.2 f hf) ENNReal.toReal_nonneg
      _ = ε := by rw [← sum_mul, sum_toReal, one_mul]

end FlatCharacterization

/-! ### Expander neighborhood and random-walk samplers: spectral variance bounds -/

section ExpanderVariance

variable {V D : Type*} [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]

/-- The **expander neighborhood sampler**: from a single random vertex `v : V`, output all `|D|`
neighbors `G.neighbor v i`. Uses only `log₂ |V|` random bits. -/
@[expose] def neighborSampler (G : RotationMap V D) : V → D → V :=
  G.neighbor

omit [Fintype V] [Nonempty V] [Nonempty D] in
/-- The empirical mean of the neighborhood sampler at `v` is the walk operator `G.walk f v`. -/
@[simp] theorem sampleMean_neighborSampler (G : RotationMap V D) (f : V → ℝ) (v : V) :
    sampleMean (neighborSampler G) f v = G.walk f v :=
  rfl

/-- **Expander neighborhood sampler bound**: a `D`-regular multigraph `G` with spectral expansion
`λ` gives an `(ε, λ² / (4 ε²))`-averaging sampler using only `|V|` random seeds. -/
theorem isAveragingSampler_neighborSampler (G : RotationMap V D) {ε : ℝ} (hε : 0 < ε) :
    IsAveragingSampler (neighborSampler G) ε (G.spectralExpansion ^ 2 / (4 * ε ^ 2)) := by
  classical
  intro f hf
  have hmarkov := Fintype.mul_dens_filter_le_expect (𝕜 := ℝ)
    (f := fun v : V => (G.walk f v - 𝔼 u, f u) ^ 2) (fun _ => sq_nonneg _) (ε ^ 2)
  have hvar := G.expect_walk_pow_sub_expect_sq_le 1 f
  simp only [pow_one, mul_one] at hvar
  have hq : 𝔼 v, (f v - 𝔼 u, f u) ^ 2 ≤ 1 / 4 := expect_sq_sub_expect_le_quarter hf
  have hsub : {v : V | ε < |sampleMean (neighborSampler G) f v - 𝔼 u, f u|} ⊆
      {v : V | ε ^ 2 ≤ (G.walk f v - 𝔼 u, f u) ^ 2} := by
    intro v hv
    simp only [Set.mem_ofPred_eq, sampleMean_neighborSampler] at hv ⊢
    calc ε ^ 2 ≤ |G.walk f v - 𝔼 u, f u| ^ 2 :=
          pow_le_pow_left₀ hε.le hv.le 2
      _ = (G.walk f v - 𝔼 u, f u) ^ 2 := sq_abs _
  have hdens :
      (dens {v : V | ε ^ 2 ≤ (G.walk f v - 𝔼 u, f u) ^ 2} : ℝ) ≤
        G.spectralExpansion ^ 2 / (4 * ε ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : ε ^ 2 * (dens {v : V | ε ^ 2 ≤ (G.walk f v - 𝔼 u, f u) ^ 2} : ℝ) ≤
        G.spectralExpansion ^ 2 * (1 / 4) :=
      hmarkov.trans (hvar.trans (mul_le_mul_of_nonneg_left hq (sq_nonneg _)))
    linarith
  refine (toOuterMeasure_toReal_mono _ hsub).trans ?_
  rw [uniformOfFintype_toOuterMeasure_toReal_eq_dens]
  exact hdens

/-- **Powered expander neighborhood sampler**: the `k`-th power `G.pow k` reduces the failure
probability to `λ^(2k) / (4 ε²)` while keeping the randomness space fixed at `V`. -/
theorem isAveragingSampler_neighborSampler_pow (G : RotationMap V D) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    IsAveragingSampler (neighborSampler (G.pow k)) ε
      (G.spectralExpansion ^ (2 * k) / (4 * ε ^ 2)) := by
  refine (isAveragingSampler_neighborSampler (G.pow k) hε).mono le_rfl ?_
  have hpow : (G.pow k).spectralExpansion ^ 2 ≤ G.spectralExpansion ^ (2 * k) := by
    calc (G.pow k).spectralExpansion ^ 2
        ≤ (G.spectralExpansion ^ k) ^ 2 :=
          pow_le_pow_left₀ (G.pow k).spectralExpansion_nonneg (G.spectralExpansion_pow_le k) 2
      _ = G.spectralExpansion ^ (2 * k) := by rw [← pow_mul, mul_comm]
  exact div_le_div_of_nonneg_right hpow (by positivity)

/-- The **`t`-step expander random-walk sampler**: from a start vertex `v : V` and `t` edge labels
`k : Fin t → D`, output the `t + 1` vertices `G.walkAt (v, k) 0, …, G.walkAt (v, k) t`. -/
@[expose] def expanderWalkSampler (G : RotationMap V D) (t : ℕ) :
    V × (Fin t → D) → Fin (t + 1) → V :=
  fun p i => G.walkAt p i

omit [Nonempty V] [Fintype D] [Nonempty D] in
private theorem sum_sub_eq_mul_sampleMean_sub (G : RotationMap V D) (t : ℕ) (f : V → ℝ)
    (p : V × (Fin t → D)) :
    ∑ i : Fin (t + 1), (f (G.walkAt p i) - 𝔼 v, f v) =
      ((t : ℝ) + 1) * (sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v) := by
  simp only [sampleMean, expanderWalkSampler, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp

omit [Nonempty V] in
/-- Every vertex along a uniformly started random walk is uniformly distributed on `V`. -/
theorem expect_walkAt (G : RotationMap V D) (t : ℕ) (i : ℕ) (f : V → ℝ) :
    𝔼 p : V × (Fin t → D), f (G.walkAt p i) = 𝔼 v, f v := by
  induction i generalizing t with
  | zero =>
    simpa only [walkAt_zero] using Fintype.expect_comp_fst (α := V) (β := Fin t → D) f
  | succ i ih =>
    cases t with
    | zero =>
      have hcongr :
          𝔼 p : V × (Fin 0 → D), f (G.walkAt p (i + 1)) =
            𝔼 p : V × (Fin 0 → D), f (G.walkAt p i) :=
        expect_congr rfl fun p _ => congrArg f (G.walkAt_succ_of_le p (Nat.zero_le i))
      rw [hcongr]
      exact ih 0
    | succ t =>
      rw [Fintype.expect_prod_type]
      simp_rw [Fin.expect_univ_cons, walkAt_cons_succ]
      rw [G.expect_expect_neighbor (fun w => 𝔼 k : Fin t → D, f (G.walkAt (w, k) i))]
      rw [← Fintype.expect_prod_type (fun p : V × (Fin t → D) => f (G.walkAt p i))]
      exact ih t

omit [Nonempty V] in
/-- **Two-time correlation of an expander walk**: for times `i ≤ j ≤ t`, the correlation of `f` at
step `i` with `g` at step `j` along a uniformly started walk equals
`𝔼 v, f v * (G.walk ^ (j - i)) g v`. -/
theorem expect_walkAt_mul_walkAt (G : RotationMap V D) {t i j : ℕ} (hij : i ≤ j) (hjt : j ≤ t)
    (f g : V → ℝ) :
    𝔼 p : V × (Fin t → D), f (G.walkAt p i) * g (G.walkAt p j) =
      𝔼 v, f v * (G.walk ^ (j - i)) g v := by
  induction i generalizing t j with
  | zero =>
    simp only [walkAt_zero, Nat.sub_zero]
    have htake (p : V × (Fin t → D)) :
        G.walkAt p j = G.walkAt (p.1, Fin.take j hjt p.2) j :=
      (G.walkAt_take p hjt le_rfl).symm
    have hinner (v : V) :
        𝔼 k : Fin t → D, g (G.walkAt (v, k) j) = (G.walk ^ j) g v := by
      let emb : Fin j ↪ Fin t := Fin.castLEEmb hjt
      have hcomp (k : Fin t → D) :
          g (G.walkAt (v, k) j) = g (G.walkAt (v, fun m => k (emb m)) j) := by
        rw [htake (v, k)]
        rfl
      simp_rw [hcomp]
      have hres :
          (𝔼 k : Fin t → D, g (G.walkAt (v, fun m => k (emb m)) j)) =
            𝔼 k' : Fin j → D, g (G.walkAt (v, k') j) := by
        rw [← sum_uniformOfFintype_toReal_mul, ← sum_uniformOfFintype_toReal_mul]
        have hpmf := uniformOfFintype_pi_map_comp_embedding (α := D) emb
        rw [← hpmf]
        have hsum :
            ∑ k' : Fin j → D,
              (((PMF.uniformOfFintype (Fin t → D)).map fun k m => k (emb m)) k').toReal *
                g (G.walkAt (v, k') j) =
            ∑ k : Fin t → D,
              ((PMF.uniformOfFintype (Fin t → D)) k).toReal *
                g (G.walkAt (v, fun m => k (emb m)) j) := by
          classical
          have hm (k' : Fin j → D) :
              (((PMF.uniformOfFintype (Fin t → D)).map fun k m => k (emb m)) k').toReal =
                ∑ k : Fin t → D,
                  if k' = (fun m => k (emb m)) then
                    ((PMF.uniformOfFintype (Fin t → D)) k).toReal
                  else 0 := by
            rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
            · refine sum_congr rfl fun k _ => ?_
              split_ifs <;> simp
            · intro k _
              split_ifs <;> simp
          simp_rw [hm, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          simp [ite_mul]
        exact hsum.symm
      rw [hres, G.expect_walkAt_length]
    rw [Fintype.expect_prod_type]
    simp_rw [← mul_expect, hinner]
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t =>
      cases j with
      | zero => omega
      | succ j =>
        rw [Nat.succ_sub_succ, Fintype.expect_prod_type]
        simp_rw [Fin.expect_univ_cons, walkAt_cons_succ]
        rw [G.expect_expect_neighbor (fun w =>
          𝔼 k : Fin t → D, f (G.walkAt (w, k) i) * g (G.walkAt (w, k) j))]
        rw [← Fintype.expect_prod_type (fun p : V × (Fin t → D) =>
          f (G.walkAt p i) * g (G.walkAt p j))]
        exact ih (Nat.le_of_succ_le_succ hij) (Nat.le_of_succ_le_succ hjt)

/-- Geometric tail bound: for `0 ≤ λ < 1` and any `m : ℕ`,
`∑ d ∈ range m, λ ^ (d + 1) ≤ λ / (1 - λ)`. -/
private theorem sum_pow_succ_le_div {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (m : ℕ) :
    ∑ d ∈ range m, lam ^ (d + 1) ≤ lam / (1 - lam) := by
  have hpos : 0 < 1 - lam := sub_pos.mpr h1
  rw [le_div_iff₀ hpos]
  have hgeom : (∑ d ∈ range m, lam ^ d) * (1 - lam) = 1 - lam ^ m := by
    have := mul_geom_sum lam m
    linarith
  have hpow : 0 ≤ lam ^ m := pow_nonneg h0 m
  have hsum : ∑ d ∈ range m, lam ^ (d + 1) = lam * ∑ d ∈ range m, lam ^ d := by
    rw [mul_sum]
    refine sum_congr rfl fun d _ => by ring
  rw [hsum]
  nlinarith

omit [Nonempty V] in
private theorem expect_walkAt_mul_centered_le (G : RotationMap V D) {t i j : ℕ}
    (hij : i ≤ j) (hjt : j ≤ t) {g : V → ℝ} (hg0 : 𝔼 v, g v = 0) :
    𝔼 p : V × (Fin t → D), g (G.walkAt p i) * g (G.walkAt p j) ≤
      G.spectralExpansion ^ (j - i) * 𝔼 v, g v ^ 2 := by
  rw [expect_walkAt_mul_walkAt G hij hjt g g]
  have hσ2 : 0 ≤ 𝔼 v, g v ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hlam0 := G.spectralExpansion_nonneg
  have hcs := expect_mul_sq_le_sq_mul_sq univ g ((G.walk ^ (j - i)) g)
  have hpw := G.expect_walk_pow_sq_le_spectralExpansion_pow_mul hg0 (j - i)
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
  calc (𝔼 v, g v * (G.walk ^ (j - i)) g v) ^ 2
      ≤ (𝔼 v, g v ^ 2) * 𝔼 v, (G.walk ^ (j - i)) g v ^ 2 := hcs
    _ ≤ (𝔼 v, g v ^ 2) * (G.spectralExpansion ^ (2 * (j - i)) * 𝔼 v, g v ^ 2) := by gcongr
    _ = (G.spectralExpansion ^ (j - i) * 𝔼 v, g v ^ 2) ^ 2 := by ring

omit [Nonempty V] in
/-- **Spectral variance bound for expander random walks**: when `λ = G.spectralExpansion < 1`, the
variance of the empirical mean of `f` along a uniformly started `t`-step walk is at most
`((1 + λ) / ((1 - λ) * (t + 1))) * Var(f)`. -/
theorem expect_sampleMean_expanderWalk_sub_sq_le (G : RotationMap V D)
    (hlam : G.spectralExpansion < 1) (t : ℕ) (f : V → ℝ) :
    𝔼 p : V × (Fin t → D), (sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v) ^ 2 ≤
      ((1 + G.spectralExpansion) / ((1 - G.spectralExpansion) * (t + 1))) *
        𝔼 v, (f v - 𝔼 u, f u) ^ 2 := by
  set lam := G.spectralExpansion
  have hlam0 : 0 ≤ lam := G.spectralExpansion_nonneg
  have hs : 0 < 1 - lam := sub_pos.mpr hlam
  set g : V → ℝ := fun v => f v - 𝔼 u, f u
  have hg0 : 𝔼 v, g v = 0 := Fintype.expect_balance f
  set σ2 : ℝ := 𝔼 v, g v ^ 2
  have hσ2 : 0 ≤ σ2 := expect_nonneg fun _ _ => sq_nonneg _
  have hcov (i j : Fin (t + 1)) :
      𝔼 p : V × (Fin t → D), g (G.walkAt p i) * g (G.walkAt p j) ≤
        lam ^ (max (i : ℕ) j - min (i : ℕ) j) * σ2 := by
    rcases le_total (i : ℕ) j with hij | hji
    · rw [max_eq_right hij, min_eq_left hij]
      exact expect_walkAt_mul_centered_le G hij (Nat.lt_succ_iff.mp j.isLt) hg0
    · rw [max_eq_left hji, min_eq_right hji]
      have hcomm : (𝔼 p : V × (Fin t → D), g (G.walkAt p i) * g (G.walkAt p j)) =
          𝔼 p : V × (Fin t → D), g (G.walkAt p j) * g (G.walkAt p i) :=
        expect_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]
      exact expect_walkAt_mul_centered_le G hji (Nat.lt_succ_iff.mp i.isLt) hg0
  have hrow (i : Fin (t + 1)) :
      ∑ j : Fin (t + 1), lam ^ (max (i : ℕ) j - min (i : ℕ) j) ≤ (1 + lam) / (1 - lam) := by
    have hpart :
        ∑ j : Fin (t + 1), lam ^ (max (i : ℕ) j - min (i : ℕ) j) =
          1 + (∑ j ∈ univ.filter fun j : Fin (t + 1) => (i : ℕ) < j, lam ^ ((j : ℕ) - i)) +
              (∑ j ∈ univ.filter fun j : Fin (t + 1) => (j : ℕ) < i, lam ^ ((i : ℕ) - j)) := by
      rw [← add_sum_erase univ _ (mem_univ i)]
      simp only [max_self, min_self, Nat.sub_self, pow_zero]
      rw [add_assoc]
      congr 1
      rw [← sum_filter_add_sum_filter_not (univ.erase i) (fun j : Fin (t + 1) => (i : ℕ) < j)]
      congr 1
      · refine sum_congr ?_ fun j hj => ?_
        · ext j
          simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, and_iff_right_iff_imp]
          intro hlt heq
          exact hlt.ne (congrArg Fin.val heq).symm
        · have hlt : (i : ℕ) < j := (mem_filter.mp hj).2
          rw [max_eq_right hlt.le, min_eq_left hlt.le]
      · refine sum_congr ?_ fun j hj => ?_
        · ext j
          simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, not_lt]
          exact ⟨fun ⟨hne, hle⟩ => lt_of_le_of_ne hle (fun h => hne (Fin.ext h)),
            fun hlt => ⟨fun h => hlt.ne (congrArg Fin.val h), hlt.le⟩⟩
        · have hlt : (j : ℕ) < i := (mem_filter.mp hj).2
          rw [max_eq_left hlt.le, min_eq_right hlt.le]
    have hup :
        ∑ j ∈ univ.filter (fun j : Fin (t + 1) => (i : ℕ) < j), lam ^ ((j : ℕ) - i) ≤
          lam / (1 - lam) := by
      have hbi :
          ∑ j ∈ univ.filter (fun j : Fin (t + 1) => (i : ℕ) < j), lam ^ ((j : ℕ) - i) =
            ∑ d ∈ range (t - i), lam ^ (d + 1) := by
        refine sum_nbij' (fun j => (j : ℕ) - (i + 1))
          (fun d => if h : (i : ℕ) + 1 + d < t + 1 then ⟨(i : ℕ) + 1 + d, h⟩ else i)
          (fun j hj => by
            have := (mem_filter.mp hj).2; have := j.isLt
            simp only [mem_range]; omega)
          (fun d hd => by
            simp only [mem_range] at hd
            have hlt : (i : ℕ) + 1 + d < t + 1 := by omega
            simp only [dite_eq_left hlt, mem_filter, mem_univ, true_and]; omega)
          (fun j hj => by
            have := (mem_filter.mp hj).2; have := j.isLt
            have hlt : (i : ℕ) + 1 + ((j : ℕ) - (i + 1)) < t + 1 := by omega
            simp only [dite_eq_left hlt]
            ext; dsimp; omega)
          (fun d hd => by
            simp only [mem_range] at hd
            have hlt : (i : ℕ) + 1 + d < t + 1 := by omega
            simp only [dite_eq_left hlt]; omega)
          (fun j hj => by
            have := (mem_filter.mp hj).2
            congr 1; omega)
      rw [hbi]
      exact sum_pow_succ_le_div hlam0 hlam (t - i)
    have hlo :
        ∑ j ∈ univ.filter (fun j : Fin (t + 1) => (j : ℕ) < i), lam ^ ((i : ℕ) - j) ≤
          lam / (1 - lam) := by
      have hbi :
          ∑ j ∈ univ.filter (fun j : Fin (t + 1) => (j : ℕ) < i), lam ^ ((i : ℕ) - j) =
            ∑ d ∈ range i, lam ^ (d + 1) := by
        refine sum_nbij' (fun j => (i : ℕ) - (j + 1))
          (fun d => ⟨(i : ℕ) - (d + 1), by have := i.isLt; omega⟩)
          (fun j hj => by
            have := (mem_filter.mp hj).2
            simp only [mem_range]; omega)
          (fun d hd => by
            simp only [mem_range] at hd
            simp only [mem_filter, mem_univ, true_and]; omega)
          (fun j hj => by
            have := (mem_filter.mp hj).2
            ext; dsimp; omega)
          (fun d hd => by
            simp only [mem_range] at hd; dsimp; omega)
          (fun j hj => by
            have := (mem_filter.mp hj).2
            congr 1; omega)
      rw [hbi]
      exact sum_pow_succ_le_div hlam0 hlam i
    rw [hpart]
    have hcalc : 1 + lam / (1 - lam) + lam / (1 - lam) = (1 + lam) / (1 - lam) := by
      field_simp; ring
    linarith
  have htpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hdev (p : V × (Fin t → D)) :
      sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v =
        (∑ i : Fin (t + 1), g (G.walkAt p i)) / ((t : ℝ) + 1) := by
    rw [sum_sub_eq_mul_sampleMean_sub G t f p]
    field_simp
  calc 𝔼 p : V × (Fin t → D), (sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v) ^ 2
      = (𝔼 p : V × (Fin t → D), (∑ i : Fin (t + 1), g (G.walkAt p i)) ^ 2) /
          ((t : ℝ) + 1) ^ 2 := by
        simp_rw [hdev, div_pow, expect_div]
    _ = (∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
          𝔼 p : V × (Fin t → D), g (G.walkAt p i) * g (G.walkAt p j)) /
          ((t : ℝ) + 1) ^ 2 := by
        congr 1
        simp_rw [sq, sum_mul_sum, expect_sum_comm]
    _ ≤ (∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
          lam ^ (max (i : ℕ) j - min (i : ℕ) j) * σ2) / ((t : ℝ) + 1) ^ 2 := by
        gcongr with i _ j _
        exact hcov i j
    _ ≤ (∑ _i : Fin (t + 1), ((1 + lam) / (1 - lam)) * σ2) / ((t : ℝ) + 1) ^ 2 := by
        gcongr with i _
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hrow i) hσ2
    _ = ((1 + lam) / ((1 - lam) * ((t : ℝ) + 1))) * σ2 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp

/-- **Chebyshev averaging sampler bound for expander walks**: when `λ = G.spectralExpansion < 1`,
`expanderWalkSampler G t` is an `(ε, (1 + λ) / (4 * (1 - λ) * (t + 1) * ε²))`-averaging sampler.
-/
theorem isAveragingSampler_expanderWalkSampler_chebyshev (G : RotationMap V D)
    (hlam : G.spectralExpansion < 1) (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsAveragingSampler (expanderWalkSampler G t) ε
      ((1 + G.spectralExpansion) / (4 * (1 - G.spectralExpansion) * (t + 1) * ε ^ 2)) := by
  classical
  intro f hf
  have hmarkov := Fintype.mul_dens_filter_le_expect (𝕜 := ℝ)
    (f := fun p : V × (Fin t → D) => (sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v) ^ 2)
    (fun _ => sq_nonneg _) (ε ^ 2)
  have hvar := expect_sampleMean_expanderWalk_sub_sq_le G hlam t f
  have hq : 𝔼 v, (f v - 𝔼 u, f u) ^ 2 ≤ 1 / 4 := expect_sq_sub_expect_le_quarter hf
  have hs : 0 < 1 - G.spectralExpansion := sub_pos.mpr hlam
  have hcoeff : 0 ≤ (1 + G.spectralExpansion) / ((1 - G.spectralExpansion) * ((t : ℝ) + 1)) := by
    have := G.spectralExpansion_nonneg
    positivity
  have hsub : {p : V × (Fin t → D) | ε < |sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v|} ⊆
      {p : V × (Fin t → D) |
        ε ^ 2 ≤ (sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v) ^ 2} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    calc ε ^ 2 ≤ |sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v| ^ 2 :=
          pow_le_pow_left₀ hε.le hp.le 2
      _ = (sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v) ^ 2 := sq_abs _
  refine (toOuterMeasure_toReal_mono _ hsub).trans ?_
  rw [uniformOfFintype_toOuterMeasure_toReal_eq_dens]
  have h1 : ε ^ 2 * (dens {p : V × (Fin t → D) |
      ε ^ 2 ≤ (sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v) ^ 2} : ℝ) ≤
      ((1 + G.spectralExpansion) / ((1 - G.spectralExpansion) * ((t : ℝ) + 1))) * (1 / 4) :=
    hmarkov.trans (hvar.trans (mul_le_mul_of_nonneg_left hq hcoeff))
  have h2 : (dens {p : V × (Fin t → D) |
      ε ^ 2 ≤ (sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v) ^ 2} : ℝ) ≤
      (((1 + G.spectralExpansion) / ((1 - G.spectralExpansion) * ((t : ℝ) + 1))) * (1 / 4)) /
        ε ^ 2 :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine h2.trans_eq ?_
  field_simp

end ExpanderVariance

/-! ### Arbitrary-start random walks and expander hitting bounds -/

section WalkPMFDefs

variable {V D : Type*} [Fintype D] [Nonempty D]

/-- The probability distribution of a `t`-step walk on `G` whose starting vertex is drawn from `q`
and whose `t` edge labels are independent and uniform on `D`. -/
@[expose] noncomputable def walkPMF (_G : RotationMap V D) (q : PMF V) (t : ℕ) :
    PMF (V × (Fin t → D)) :=
  q.bind fun v => (PMF.uniformOfFintype (Fin t → D)).map fun k => (v, k)

/-- Real-valued probability of a walk `(v, k)` under `walkPMF G q t`. -/
theorem walkPMF_apply_toReal (G : RotationMap V D) (q : PMF V) (t : ℕ) (p : V × (Fin t → D)) :
    (walkPMF G q t p).toReal = (q p.1).toReal / (Fintype.card (Fin t → D) : ℝ) := by
  classical
  have hmass : walkPMF G q t p = q p.1 * ((Fintype.card (Fin t → D) : ℝ≥0∞))⁻¹ := by
    rw [walkPMF, PMF.bind_apply, tsum_eq_single p.1]
    · rw [PMF.map_apply, tsum_eq_single p.2]
      · simp [PMF.uniformOfFintype_apply]
      · intro k hk
        simp [Prod.ext_iff, hk.symm]
    · intro v hv
      have hzero : ((PMF.uniformOfFintype (Fin t → D)).map fun k => (v, k)) p = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine sum_eq_zero fun k _ => ?_
        simp [Prod.ext_iff, Ne.symm hv]
      rw [hzero, mul_zero]
  rw [hmass, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

end WalkPMFDefs

section ExpanderHitting

variable {V D : Type*} [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]

/-- Starting from the uniform vertex distribution gives the uniform distribution on all `t`-step
walks. -/
theorem walkPMF_uniformOfFintype (G : RotationMap V D) (t : ℕ) :
    walkPMF G (PMF.uniformOfFintype V) t = PMF.uniformOfFintype (V × (Fin t → D)) := by
  exact uniformOfFintype_prod V (Fin t → D)

/-- Expectation under `walkPMF G q t` rewritten as a uniform expectation weighted by the density
ratio `|V| * q(v)`. -/
theorem sum_walkPMF_toReal_mul (G : RotationMap V D) (q : PMF V) (t : ℕ)
    (F : V × (Fin t → D) → ℝ) :
    ∑ p : V × (Fin t → D), (walkPMF G q t p).toReal * F p =
      𝔼 v : V, ((Fintype.card V : ℝ) * (q v).toReal) * 𝔼 k : Fin t → D, F (v, k) := by
  rw [Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card]
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_div]
  refine sum_congr rfl fun v _ => ?_
  simp_rw [walkPMF_apply_toReal, div_eq_mul_inv, mul_assoc, ← mul_sum,
    Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  field_simp

/-- The **`ℓ²` density ratio** `N_q = √(|V| ∑ v, q(v)²)` of a distribution `q : PMF V` relative to
the uniform distribution on `V`. Equals `1` for uniform `q` and `√|V|` for a point mass. -/
@[expose] noncomputable def l2NormRatio (q : PMF V) : ℝ :=
  Real.sqrt ((Fintype.card V : ℝ) * ∑ v : V, (q v).toReal ^ 2)

omit [Nonempty V] in
/-- The `ℓ²` density ratio is nonnegative. -/
theorem l2NormRatio_nonneg (q : PMF V) : 0 ≤ l2NormRatio q :=
  Real.sqrt_nonneg _

/-- The `ℓ²` density ratio squared is the uniform average of `(|V| * q(v)) ^ 2`. -/
theorem expect_density_sq_eq_l2NormRatio_sq (q : PMF V) :
    𝔼 v : V, ((Fintype.card V : ℝ) * (q v).toReal) ^ 2 = l2NormRatio q ^ 2 := by
  rw [l2NormRatio, Real.sq_sqrt (by positivity), Fintype.expect_eq_sum_div_card]
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [mul_pow, ← mul_sum]
  field_simp

/-- Every distribution on `V` has `ℓ²` density ratio at least `1`. -/
theorem one_le_l2NormRatio (q : PMF V) : 1 ≤ l2NormRatio q := by
  rw [l2NormRatio, Real.one_le_sqrt]
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := sq_expect_le_expect_sq (univ : Finset V) (fun v => (q v).toReal)
  simp only [Fintype.expect_eq_sum_div_card, sum_toReal] at h
  have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg (Fintype.card V : ℝ))
  have hl : (Fintype.card V : ℝ) ^ 2 * (1 / (Fintype.card V : ℝ)) ^ 2 = 1 := by field_simp
  have hr : (Fintype.card V : ℝ) ^ 2 * ((∑ v : V, (q v).toReal ^ 2) / Fintype.card V) =
      (Fintype.card V : ℝ) * ∑ v : V, (q v).toReal ^ 2 := by field_simp
  linarith

/-- The uniform distribution has `ℓ²` density ratio `1`. -/
@[simp] theorem l2NormRatio_uniformOfFintype : l2NormRatio (PMF.uniformOfFintype V) = 1 := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [l2NormRatio]
  have hsum : (Fintype.card V : ℝ) * ∑ v : V, ((PMF.uniformOfFintype V) v).toReal ^ 2 = 1 := by
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [hsum, Real.sqrt_one]

omit [Nonempty V] in
/-- A point mass has `ℓ²` density ratio `√|V|`. -/
theorem l2NormRatio_pure (v₀ : V) : l2NormRatio (PMF.pure v₀) = Real.sqrt (Fintype.card V) := by
  classical
  rw [l2NormRatio]
  congr 1
  have hsum : ∑ v : V, ((PMF.pure v₀) v).toReal ^ 2 = 1 := by
    rw [Fintype.sum_eq_single v₀]
    · simp
    · intro v hv; simp [PMF.pure_apply_of_ne _ _ hv]
  rw [hsum, mul_one]

omit [Nonempty V] in
/-- A `k`-source has `ℓ²` density ratio at most `√(|V| * 2⁻ᵏ)`. -/
theorem l2NormRatio_le_of_le_minEntropy {q : PMF V} {k : ℝ} (hk : k ≤ minEntropy q) :
    l2NormRatio q ≤ Real.sqrt ((Fintype.card V : ℝ) * (2 : ℝ) ^ (-k)) := by
  rw [l2NormRatio]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  calc ∑ v : V, (q v).toReal ^ 2
      ≤ ∑ v : V, (q v).toReal * (2 : ℝ) ^ (-k) := by
        refine sum_le_sum fun v _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left ((le_minEntropy_iff q).mp hk v) ENNReal.toReal_nonneg
    _ = (2 : ℝ) ^ (-k) := by rw [← sum_mul, sum_toReal, one_mul]

omit [Nonempty V] in
/-- The indicator-weighted walk decays in `L²` by `((1 - λ) μ + λ)²` per step when every set `B i`
has density at most `μ`. -/
private theorem expect_weightedWalk_indicator_sq_le [DecidableEq V] (G : RotationMap V D)
    {μ : ℝ} (t : ℕ) :
    ∀ B : ℕ → Finset V, (∀ i, (dens (B i) : ℝ) ≤ μ) →
      𝔼 v, G.weightedWalk t (fun i v => if v ∈ B i then (1 : ℝ) else 0) v ^ 2 ≤
        ((1 - G.spectralExpansion) * μ + G.spectralExpansion) ^ (2 * t) * μ := by
  set c := (1 - G.spectralExpansion) * μ + G.spectralExpansion
  induction t with
  | zero =>
    intro B hB
    simpa only [weightedWalk_zero, Fintype.expect_boole_mem_sq, mul_zero, pow_zero, one_mul]
      using hB 0
  | succ t ih =>
    intro B hB
    have hzero (v : V) (hv : v ∉ B 1) :
        G.weightedWalk t (fun i v => if v ∈ B (i + 1) then (1 : ℝ) else 0) v = 0 := by
      cases t with
      | zero => simp [weightedWalk_zero, hv]
      | succ t' => simp [weightedWalk_succ, hv]
    have heq (v : V) :
        G.weightedWalk (t + 1) (fun i v => if v ∈ B i then (1 : ℝ) else 0) v =
          if v ∈ B 0 then G.walk (G.weightedWalk t
            (fun i v => if v ∈ B (i + 1) then (1 : ℝ) else 0)) v else 0 := by
      rw [weightedWalk_succ, Pi.mul_apply]
      split_ifs <;> simp
    simp only [heq]
    calc _ ≤ c ^ 2 * 𝔼 v, G.weightedWalk t
            (fun i v => if v ∈ B (i + 1) then (1 : ℝ) else 0) v ^ 2 :=
          G.expect_ite_mem_walk_sq_le (hB 0) (hB 1) hzero
      _ ≤ c ^ 2 * (c ^ (2 * t) * μ) :=
          mul_le_mul_of_nonneg_left (ih _ fun i => hB (i + 1)) (sq_nonneg c)
      _ = c ^ (2 * (t + 1)) * μ := by ring

/-- **Arbitrary-start expander random-walk hitting bound**: starting from any distribution
`q : PMF V`, a `t`-step walk stays inside sets `B 0, …, B t` of density at most `μ` with
probability at most `l2NormRatio q * √μ * (μ + λ(G) * (1 - μ))^t`. -/
theorem prob_walkPMF_forall_walkAt_mem_le (G : RotationMap V D) (q : PMF V)
    {B : ℕ → Finset V} {μ : ℝ} (hB : ∀ i, (dens (B i) : ℝ) ≤ μ) (t : ℕ) :
    ((walkPMF G q t).toOuterMeasure {p : V × (Fin t → D) | ∀ i ≤ t, G.walkAt p i ∈ B i}).toReal ≤
      l2NormRatio q * Real.sqrt μ * (μ + G.spectralExpansion * (1 - μ)) ^ t := by
  classical
  have hμ : 0 ≤ μ := (by positivity : (0 : ℝ) ≤ dens (B 0)).trans (hB 0)
  have hℓ := G.spectralExpansion_nonneg
  have hℓ1 := G.spectralExpansion_le_one
  set c := (1 - G.spectralExpansion) * μ + G.spectralExpansion
  have hc : 0 ≤ c := by nlinarith
  set h : ℕ → V → ℝ := fun i v => if v ∈ B i then 1 else 0
  rw [toOuterMeasure_toReal_eq_sum_ite, sum_walkPMF_toReal_mul]
  have hinner (v : V) :
      (𝔼 k : Fin t → D, if ∀ i ≤ t, G.walkAt (v, k) i ∈ B i then (1 : ℝ) else 0) =
        G.weightedWalk t h v := by
    rw [← G.expect_prod_walkAt t h v]
    refine expect_congr rfl fun k _ => ?_
    simp only [h, prod_ite_zero, prod_const_one, mem_range, Nat.lt_succ_iff]
  simp_rw [Set.mem_ofPred_eq, hinner]
  have hcs := Real.expect_mul_le_sqrt_mul_sqrt univ
    (fun v : V => (Fintype.card V : ℝ) * (q v).toReal) (G.weightedWalk t h)
  have hsq1 : Real.sqrt (𝔼 v : V, ((Fintype.card V : ℝ) * (q v).toReal) ^ 2) = l2NormRatio q := by
    rw [expect_density_sq_eq_l2NormRatio_sq, Real.sqrt_sq (l2NormRatio_nonneg q)]
  have hsq2 : Real.sqrt (𝔼 v : V, G.weightedWalk t h v ^ 2) ≤ c ^ t * Real.sqrt μ := by
    calc Real.sqrt (𝔼 v : V, G.weightedWalk t h v ^ 2)
        ≤ Real.sqrt (c ^ (2 * t) * μ) :=
          Real.sqrt_le_sqrt (expect_weightedWalk_indicator_sq_le G t B hB)
      _ = Real.sqrt ((c ^ t) ^ 2 * μ) := by rw [mul_comm 2 t, pow_mul]
      _ = c ^ t * Real.sqrt μ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hc t)]
  have hring : c = μ + G.spectralExpansion * (1 - μ) := by simp only [c]; ring
  calc _ ≤ l2NormRatio q * (c ^ t * Real.sqrt μ) := by
          rw [← hsq1]
          exact hcs.trans (mul_le_mul_of_nonneg_left hsq2 (Real.sqrt_nonneg _))
    _ = l2NormRatio q * Real.sqrt μ * (μ + G.spectralExpansion * (1 - μ)) ^ t := by
          rw [hring]; ring

/-- **Arbitrary-start set-avoidance bound**: starting from `q : PMF V`, a `t`-step walk avoids a
set `A` of density `dens A` with probability at most
`l2NormRatio q * √(1 - dens A) * (1 - (1 - λ(G)) * dens A)^t`. -/
theorem prob_walkPMF_forall_walkAt_notMem_le (G : RotationMap V D) (q : PMF V)
    (A : Finset V) (t : ℕ) :
    ((walkPMF G q t).toOuterMeasure {p : V × (Fin t → D) | ∀ i ≤ t, G.walkAt p i ∉ A}).toReal ≤
      l2NormRatio q * Real.sqrt (1 - (dens A : ℝ)) *
        (1 - (1 - G.spectralExpansion) * (dens A : ℝ)) ^ t := by
  classical
  have hsum : (dens Aᶜ : ℝ) + dens A = 1 := by
    exact_mod_cast (by simpa only [compl_eq_univ_sdiff, dens_univ] using
      dens_sdiff_add_dens_eq_dens (subset_univ A) : dens Aᶜ + dens A = 1)
  have hring : 1 - (dens A : ℝ) + G.spectralExpansion * (1 - (1 - dens A)) =
      1 - (1 - G.spectralExpansion) * dens A := by ring
  simpa only [mem_compl, hring] using
    prob_walkPMF_forall_walkAt_mem_le G q (B := fun _ => Aᶜ) (μ := 1 - dens A)
      (fun _ => by linarith) t

/-- **Expander random walk as a hitting sampler**: `expanderWalkSampler G t` is an
`(ε, (1 - ε) * (1 - (1 - λ(G)) * ε)^t)`-hitting sampler for every `0 ≤ ε ≤ 1`. -/
theorem isHittingSampler_expanderWalkSampler (G : RotationMap V D) (t : ℕ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsHittingSampler (expanderWalkSampler G t) ε
      ((1 - ε) * (1 - (1 - G.spectralExpansion) * ε) ^ t) := by
  classical
  intro A hA
  have hdens1 : (dens A : ℝ) ≤ 1 := by exact_mod_cast dens_le_one
  have hgap : 0 ≤ 1 - G.spectralExpansion := sub_nonneg.mpr G.spectralExpansion_le_one
  have hevent : {p : V × (Fin t → D) | ∀ i : Fin (t + 1), expanderWalkSampler G t p i ∉ A} =
      {p : V × (Fin t → D) | ∀ i ≤ t, G.walkAt p i ∉ A} := by
    ext p
    simp only [Set.mem_ofPred_eq, expanderWalkSampler]
    exact ⟨fun hp i hi => hp ⟨i, Nat.lt_succ_of_le hi⟩,
      fun hp i => hp i (Nat.lt_succ_iff.mp i.isLt)⟩
  rw [hevent, uniformOfFintype_toOuterMeasure_toReal_eq_dens]
  refine (G.dens_filter_forall_walkAt_notMem_le A t).trans ?_
  have h1 : 0 ≤ 1 - (dens A : ℝ) := sub_nonneg.mpr hdens1
  have h2 : 0 ≤ 1 - (1 - G.spectralExpansion) * (dens A : ℝ) := by
    nlinarith [G.spectralExpansion_nonneg]
  exact mul_le_mul (by linarith)
    (pow_le_pow_left₀ h2 (by nlinarith) t) (pow_nonneg h2 t) (sub_nonneg.mpr hε1)

/-- **Exponential hitting bound**: `expanderWalkSampler G t` is an
`(ε, exp (-(1 - λ(G)) * ε * t))`-hitting sampler for every `0 ≤ ε ≤ 1`. -/
theorem isHittingSampler_expanderWalkSampler_exp (G : RotationMap V D) (t : ℕ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsHittingSampler (expanderWalkSampler G t) ε
      (Real.exp (-(1 - G.spectralExpansion) * ε * t)) := by
  refine (isHittingSampler_expanderWalkSampler G t hε0 hε1).mono le_rfl ?_
  have hgap : 0 ≤ 1 - G.spectralExpansion := sub_nonneg.mpr G.spectralExpansion_le_one
  have hbase0 : 0 ≤ 1 - (1 - G.spectralExpansion) * ε := by
    nlinarith [G.spectralExpansion_nonneg]
  have hbase_le : 1 - (1 - G.spectralExpansion) * ε ≤
      Real.exp (-(1 - G.spectralExpansion) * ε) := by
    linarith [Real.add_one_le_exp (-(1 - G.spectralExpansion) * ε)]
  calc (1 - ε) * (1 - (1 - G.spectralExpansion) * ε) ^ t
      ≤ 1 * (1 - (1 - G.spectralExpansion) * ε) ^ t :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hbase0 t)
    _ = (1 - (1 - G.spectralExpansion) * ε) ^ t := one_mul _
    _ ≤ (Real.exp (-(1 - G.spectralExpansion) * ε)) ^ t :=
        pow_le_pow_left₀ hbase0 hbase_le t
    _ = Real.exp (-(1 - G.spectralExpansion) * ε * t) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Explicit walk length for hitting samplers**: if `λ(G) < 1`, `0 < ε ≤ 1`, `0 < δ`, and
`log (1 / δ) / ((1 - λ(G)) * ε) ≤ t`, then `expanderWalkSampler G t` is an `(ε, δ)`-hitting
sampler. -/
theorem isHittingSampler_expanderWalkSampler_of_log_le (G : RotationMap V D)
    (hlam : G.spectralExpansion < 1) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    {t : ℕ} (ht : Real.log δ⁻¹ / ((1 - G.spectralExpansion) * ε) ≤ t) :
    IsHittingSampler (expanderWalkSampler G t) ε δ := by
  refine (isHittingSampler_expanderWalkSampler_exp G t hε0.le hε1).mono le_rfl ?_
  have hpos : 0 < (1 - G.spectralExpansion) * ε := mul_pos (sub_pos.mpr hlam) hε0
  have hmul : Real.log δ⁻¹ ≤ (1 - G.spectralExpansion) * ε * t := by
    have := (div_le_iff₀ hpos).mp ht
    linarith
  calc Real.exp (-(1 - G.spectralExpansion) * ε * t)
      ≤ Real.exp (-Real.log δ⁻¹) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := by rw [Real.log_inv, neg_neg, Real.exp_log hδ]

end ExpanderHitting

/-! ### Gillman spectral concentration bounds for `[0, 1]`-valued functions -/

section TiltedWalkOp

variable {V D : Type*} [Fintype D]

/-- The symmetrized tilted walk operator `(E_{r/2} ∘ G.walk ∘ E_{r/2}) x v =
exp (r g(v) / 2) * G.walk (fun w => exp (r g(w) / 2) * x w) v`. -/
private noncomputable def tiltedWalk (G : RotationMap V D) (g : V → ℝ) (r : ℝ) :
    (V → ℝ) →ₗ[ℝ] V → ℝ where
  toFun x v := Real.exp (r / 2 * g v) * G.walk (fun w => Real.exp (r / 2 * g w) * x w) v
  map_add' x y := by
    funext v
    have hadd : (fun w => Real.exp (r / 2 * g w) * (x w + y w)) =
        (fun w => Real.exp (r / 2 * g w) * x w) + (fun w => Real.exp (r / 2 * g w) * y w) :=
      funext fun w => by simp only [Pi.add_apply, mul_add]
    change Real.exp (r / 2 * g v) *
        G.walk (fun w => Real.exp (r / 2 * g w) * (x w + y w)) v = _
    rw [hadd, map_add, Pi.add_apply, mul_add]
    rfl
  map_smul' c x := by
    funext v
    have hsmul : (fun w => Real.exp (r / 2 * g w) * (c * x w)) =
        c • (fun w => Real.exp (r / 2 * g w) * x w) :=
      funext fun w => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    change Real.exp (r / 2 * g v) *
        G.walk (fun w => Real.exp (r / 2 * g w) * (c * x w)) v = _
    rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    change Real.exp (r / 2 * g v) * (c * G.walk (fun w => Real.exp (r / 2 * g w) * x w) v) =
      c * (Real.exp (r / 2 * g v) * G.walk (fun w => Real.exp (r / 2 * g w) * x w) v)
    ring

private theorem weightedWalk_exp_eq_mul_tiltedWalk_pow (G : RotationMap V D) (g : V → ℝ) (r : ℝ)
    (t : ℕ) :
    ∀ v : V, G.weightedWalk t (fun _ w => Real.exp (r * g w)) v =
      Real.exp (r / 2 * g v) * (tiltedWalk G g r ^ t) (fun w => Real.exp (r / 2 * g w)) v := by
  induction t with
  | zero =>
    intro v
    simp only [weightedWalk_zero, pow_zero, one_apply_eq_self, ← Real.exp_add]
    congr 1; ring
  | succ t ih =>
    intro v
    rw [weightedWalk_succ, Pi.mul_apply, pow_succ', mul_apply_eq_comp]
    have hfun : G.weightedWalk t (fun _ w => Real.exp (r * g w)) =
        fun w => Real.exp (r / 2 * g w) *
          (tiltedWalk G g r ^ t) (fun u => Real.exp (r / 2 * g u)) w :=
      funext ih
    rw [hfun]
    simp only [tiltedWalk, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc, ← Real.exp_add]
    congr 2; ring

end TiltedWalkOp

section GillmanConcentration

variable {V D : Type*} [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]

omit [Nonempty V] in
/-- Polarization identity for a self-adjoint operator on `V → ℝ`: an upper bound `ρ ≥ 0` on the
absolute Rayleigh quotient `|𝔼 v, x v * T x v| / 𝔼 v, x v ^ 2` implies
`𝔼 v, T x v ^ 2 ≤ ρ² 𝔼 v, x v ^ 2`. -/
private theorem expect_sq_le_of_selfAdjoint_rayleigh {T : (V → ℝ) →ₗ[ℝ] V → ℝ}
    (hsa : ∀ x y : V → ℝ, 𝔼 v, x v * T y v = 𝔼 v, T x v * y v)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hray : ∀ x : V → ℝ, |𝔼 v, x v * T x v| ≤ ρ * 𝔼 v, x v ^ 2) (x : V → ℝ) :
    𝔼 v, T x v ^ 2 ≤ ρ ^ 2 * 𝔼 v, x v ^ 2 := by
  set y : V → ℝ := T x
  have hpol (s : ℝ) : 4 * s * 𝔼 v, y v ^ 2 ≤ 2 * ρ * (s ^ 2 * 𝔼 v, x v ^ 2 + 𝔼 v, y v ^ 2) := by
    have h1 := (le_abs_self _).trans (hray (s • x + y))
    have h2 := (neg_le_abs _).trans (hray (s • x - y))
    have hxy : 𝔼 v, x v * T y v = 𝔼 v, y v ^ 2 := by
      rw [hsa x y]
      exact expect_congr rfl fun v _ => (sq (y v)).symm
    have hdiff :
        𝔼 v, (s • x + y) v * T (s • x + y) v - 𝔼 v, (s • x - y) v * T (s • x - y) v =
          4 * s * 𝔼 v, y v ^ 2 := by
      have ha (v : V) : T (s • x + y) v = s * y v + T y v := by simp [map_add, map_smul, y]
      have hs (v : V) : T (s • x - y) v = s * y v - T y v := by simp [map_sub, map_smul, y]
      rw [← expect_sub_distrib]
      calc _ = 𝔼 v, 2 * s * (x v * T y v + y v ^ 2) :=
            expect_congr rfl fun v _ => by
              simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha, hs]
              ring
        _ = 2 * s * (𝔼 v, x v * T y v + 𝔼 v, y v ^ 2) := by
            rw [← mul_expect, expect_add_distrib]
        _ = 4 * s * 𝔼 v, y v ^ 2 := by rw [hxy]; ring
    have hsum :
        ρ * 𝔼 v, (s • x + y) v ^ 2 + ρ * 𝔼 v, (s • x - y) v ^ 2 =
          2 * ρ * (s ^ 2 * 𝔼 v, x v ^ 2 + 𝔼 v, y v ^ 2) := by
      rw [← mul_add, ← expect_add_distrib]
      calc _ = ρ * 𝔼 v, 2 * (s ^ 2 * x v ^ 2 + y v ^ 2) := by
            congr 1
            refine expect_congr rfl fun v _ => ?_
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
        _ = 2 * ρ * (s ^ 2 * 𝔼 v, x v ^ 2 + 𝔼 v, y v ^ 2) := by
            rw [← mul_expect, expect_add_distrib, ← mul_expect]
            ring
    linarith
  rcases hρ.eq_or_lt with rfl | hρpos
  · have := hpol 1
    linarith
  · have := hpol ρ
    refine le_of_mul_le_mul_left ?_ (show 0 < 2 * ρ by positivity)
    linarith

omit [Nonempty V] in
/-- Iterating an `L²` operator-norm bound `t` times multiplies second moments by at most
`ρ^(2t)`. -/
private theorem expect_pow_sq_le {T : (V → ℝ) →ₗ[ℝ] V → ℝ} {ρ : ℝ}
    (hT : ∀ x : V → ℝ, 𝔼 v, T x v ^ 2 ≤ ρ ^ 2 * 𝔼 v, x v ^ 2) (t : ℕ) (x : V → ℝ) :
    𝔼 v, (T ^ t) x v ^ 2 ≤ ρ ^ (2 * t) * 𝔼 v, x v ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc 𝔼 v, (T ^ (t + 1)) x v ^ 2
        = 𝔼 v, T ((T ^ t) x) v ^ 2 := by rw [pow_succ', mul_apply_eq_comp]
      _ ≤ ρ ^ 2 * 𝔼 v, (T ^ t) x v ^ 2 := hT _
      _ ≤ ρ ^ 2 * (ρ ^ (2 * t) * 𝔼 v, x v ^ 2) := mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
      _ = ρ ^ (2 * (t + 1)) * 𝔼 v, x v ^ 2 := by ring

omit [Nonempty V] [Nonempty D] in
private theorem tiltedWalk_selfAdjoint (G : RotationMap V D) (g : V → ℝ) (r : ℝ) (x y : V → ℝ) :
    𝔼 v, x v * tiltedWalk G g r y v = 𝔼 v, tiltedWalk G g r x v * y v := by
  have h1 : (𝔼 v, x v * tiltedWalk G g r y v) =
      𝔼 v, (Real.exp (r / 2 * g v) * x v) * G.walk (fun w => Real.exp (r / 2 * g w) * y w) v :=
    expect_congr rfl fun v _ => by simp only [tiltedWalk, LinearMap.coe_mk, AddHom.coe_mk]; ring
  have h2 : (𝔼 v, tiltedWalk G g r x v * y v) =
      𝔼 v, G.walk (fun w => Real.exp (r / 2 * g w) * x w) v * (Real.exp (r / 2 * g v) * y v) :=
    expect_congr rfl fun v _ => by simp only [tiltedWalk, LinearMap.coe_mk, AddHom.coe_mk]; ring
  rw [h1, h2, G.expect_mul_walk_comm]

/-- **Rayleigh-quotient perturbation bound** for the symmetrized tilted walk operator: for a
centered `[0, 1]`-valued observable `g v = f v - 𝔼 f` and `0 ≤ r ≤ (1 - λ(G)) / 3`, the spectral
radius of `tiltedWalk G g r` is at most `1 + 3 r² / (2 (1 - λ(G)))`. -/
private theorem abs_expect_mul_tiltedWalk_le (G : RotationMap V D)
    {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc 0 1) {r : ℝ} (hr : 0 ≤ r)
    (hs : 0 < 1 - G.spectralExpansion) (hrl : 3 * r ≤ 1 - G.spectralExpansion) (x : V → ℝ) :
    |𝔼 v, x v * tiltedWalk G (fun w => f w - 𝔼 u, f u) r x v| ≤
      (1 + 3 * r ^ 2 / (2 * (1 - G.spectralExpansion))) * 𝔼 v, x v ^ 2 := by
  set lam := G.spectralExpansion
  set s := 1 - lam
  have hlam0 : 0 ≤ lam := G.spectralExpansion_nonneg
  have hlam1 : lam ≤ 1 := G.spectralExpansion_le_one
  have hs1 : s ≤ 1 := by linarith only [hlam0]
  have hr3 : r ≤ 1 / 3 := by linarith only [hrl, hs1]
  set g : V → ℝ := fun w => f w - 𝔼 u, f u
  have hg0 : 𝔼 v, g v = 0 := Fintype.expect_balance f
  have hmean_mem : 𝔼 u, f u ∈ Set.Icc 0 1 :=
    ⟨expect_nonneg fun u _ => (hf u).1,
      (expect_le_expect fun u _ => (hf u).2).trans_eq (Fintype.expect_const (1 : ℝ))⟩
  have hg1 (v : V) : |g v| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [(hf v).1, (hf v).2, hmean_mem.1, hmean_mem.2]
  have hg2 : 𝔼 v, g v ^ 2 ≤ 1 / 4 := expect_sq_sub_expect_le_quarter hf
  set eh : V → ℝ := fun v => Real.exp (r / 2 * g v)
  set ef : V → ℝ := fun v => Real.exp (r * g v)
  have heh_sq (v : V) : eh v ^ 2 = ef v := by
    simp only [eh, ef, sq, ← Real.exp_add]; congr 1; ring
  have hexp_f (v : V) : |ef v - 1 - r * g v| ≤ r ^ 2 * g v ^ 2 := by
    have hrg : |r * g v| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hr]
      exact (mul_le_of_le_one_right hr (hg1 v)).trans (by linarith only [hr3])
    exact (Real.abs_exp_sub_one_sub_id_le hrg).trans_eq (mul_pow r (g v) 2)
  have hexp_h (v : V) : |eh v - 1 - r / 2 * g v| ≤ (r / 2) ^ 2 * g v ^ 2 := by
    have hrg : |r / 2 * g v| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hr])]
      exact (mul_le_of_le_one_right (by linarith only [hr]) (hg1 v)).trans (by linarith only [hr3])
    exact (Real.abs_exp_sub_one_sub_id_le hrg).trans_eq (mul_pow (r / 2) (g v) 2)
  have hEef : 𝔼 v, ef v ≤ 1 + r ^ 2 / 4 :=
    expect_exp_mul_sub_le hf hr (by linarith only [hr3])
  have hEeh_le : 𝔼 v, eh v ≤ 2 := by
    have h1 : 𝔼 v, eh v ≤ 1 + (r / 2) ^ 2 / 4 :=
      expect_exp_mul_sub_le hf (by linarith only [hr]) (by linarith only [hr3])
    nlinarith only [h1, hr, hr3]
  have hEeh_nonneg : 0 ≤ 𝔼 v, eh v := expect_nonneg fun v _ => (Real.exp_pos _).le
  have hEeh_sq : (𝔼 v, eh v) ^ 2 ≤ 𝔼 v, ef v := by
    calc (𝔼 v, eh v) ^ 2 ≤ 𝔼 v, eh v ^ 2 := sq_expect_le_expect_sq univ eh
      _ = 𝔼 v, ef v := expect_congr rfl fun v _ => heh_sq v
  have hA1_sq : 𝔼 v, (eh v - 1) ^ 2 ≤ (r / 3) ^ 2 := by
    have hrh : (r / 2) ^ 2 ≤ (1 / 12) * r := by nlinarith only [hr, hr3]
    have hpt (v : V) : |eh v - 1| ≤ (7 / 12) * r * |g v| := by
      have htri : |eh v - 1| ≤ |eh v - 1 - r / 2 * g v| + |r / 2 * g v| := by
        simpa only [sub_add_cancel] using abs_add_le (eh v - 1 - r / 2 * g v) (r / 2 * g v)
      have hterm1 : |eh v - 1 - r / 2 * g v| ≤ (1 / 12) * r * |g v| := by
        have hg_sq : g v ^ 2 ≤ |g v| := by
          rw [← sq_abs]; nlinarith only [abs_nonneg (g v), hg1 v]
        exact (hexp_h v).trans ((mul_le_mul_of_nonneg_left hg_sq (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hrh (abs_nonneg _)))
      have hterm2 : |r / 2 * g v| = r / 2 * |g v| := by
        rw [abs_mul, abs_of_nonneg (by linarith only [hr])]
      linarith only [htri, hterm1, hterm2]
    calc 𝔼 v, (eh v - 1) ^ 2
        ≤ 𝔼 v, ((7 / 12) * r * |g v|) ^ 2 :=
          expect_le_expect fun v _ => by
            rw [← sq_abs (eh v - 1)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hpt v) 2
      _ = ((7 / 12) * r) ^ 2 * 𝔼 v, g v ^ 2 := by
          simp_rw [mul_pow, sq_abs, ← mul_expect]
      _ ≤ ((7 / 12) * r) ^ 2 * (1 / 4) := by gcongr
      _ ≤ (r / 3) ^ 2 := by nlinarith only [sq_nonneg r]
  have hA1 : Real.sqrt (𝔼 v, (eh v - 1) ^ 2) ≤ r / 3 := by
    calc Real.sqrt (𝔼 v, (eh v - 1) ^ 2) ≤ Real.sqrt ((r / 3) ^ 2) := Real.sqrt_le_sqrt hA1_sq
      _ = r / 3 := Real.sqrt_sq (by linarith only [hr])
  have hA2_sq : 𝔼 v, (ef v - 1) ^ 2 ≤ (2 * r / 3) ^ 2 := by
    have hrf : r ^ 2 ≤ (1 / 3) * r := by nlinarith only [hr, hr3]
    have hpt (v : V) : |ef v - 1| ≤ (4 / 3) * r * |g v| := by
      have htri : |ef v - 1| ≤ |ef v - 1 - r * g v| + |r * g v| := by
        simpa only [sub_add_cancel] using abs_add_le (ef v - 1 - r * g v) (r * g v)
      have hterm1 : |ef v - 1 - r * g v| ≤ (1 / 3) * r * |g v| := by
        have hg_sq : g v ^ 2 ≤ |g v| := by
          rw [← sq_abs]; nlinarith only [abs_nonneg (g v), hg1 v]
        exact (hexp_f v).trans ((mul_le_mul_of_nonneg_left hg_sq (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hrf (abs_nonneg _)))
      have hterm2 : |r * g v| = r * |g v| := by rw [abs_mul, abs_of_nonneg hr]
      linarith only [htri, hterm1, hterm2]
    calc 𝔼 v, (ef v - 1) ^ 2
        ≤ 𝔼 v, ((4 / 3) * r * |g v|) ^ 2 :=
          expect_le_expect fun v _ => by
            rw [← sq_abs (ef v - 1)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hpt v) 2
      _ = ((4 / 3) * r) ^ 2 * 𝔼 v, g v ^ 2 := by
          simp_rw [mul_pow, sq_abs, ← mul_expect]
      _ ≤ ((4 / 3) * r) ^ 2 * (1 / 4) := by gcongr
      _ = (2 * r / 3) ^ 2 := by ring
  have hA2 : Real.sqrt (𝔼 v, (ef v - 1) ^ 2) ≤ 2 * r / 3 := by
    calc Real.sqrt (𝔼 v, (ef v - 1) ^ 2) ≤ Real.sqrt ((2 * r / 3) ^ 2) := Real.sqrt_le_sqrt hA2_sq
      _ = 2 * r / 3 := Real.sqrt_sq (by linarith only [hr])
  have hef_pt (v : V) : ef v ≤ 1 + 4 * r / 3 := by
    have h1 := (abs_le.mp (hexp_f v)).2
    have hgv : g v ≤ 1 := (abs_le.mp (hg1 v)).2
    have hgv2 : g v ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [abs_nonneg (g v), hg1 v]
    have hrf : r ^ 2 ≤ r / 3 := by nlinarith only [hr, hr3]
    have hr1 : r * g v ≤ r := mul_le_of_le_one_right hr hgv
    have hr2 : r ^ 2 * g v ^ 2 ≤ r ^ 2 := mul_le_of_le_one_right (sq_nonneg r) hgv2
    linarith only [h1, hrf, hr1, hr2]
  -- Orthogonal decomposition of `x` into constant `a` and zero-mean `u`.
  set a : ℝ := 𝔼 v, x v
  set u : V → ℝ := fun v => x v - a
  have hu0 : 𝔼 v, u v = 0 := Fintype.expect_balance x
  set A : ℝ := |a|
  set B : ℝ := Real.sqrt (𝔼 v, u v ^ 2)
  have hA0 : 0 ≤ A := abs_nonneg a
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = 𝔼 v, u v ^ 2 := Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  have hpyth : 𝔼 v, x v ^ 2 = A ^ 2 + B ^ 2 := by
    rw [hBsq, sq_abs, Fintype.expect_sub_expect_sq]
    ring
  set y : V → ℝ := fun v => eh v * x v
  have hspec : |𝔼 v, x v * tiltedWalk G g r x v| ≤
      s * (𝔼 v, y v) ^ 2 + lam * 𝔼 v, y v ^ 2 := by
    have heq : (𝔼 v, x v * tiltedWalk G g r x v) = 𝔼 v, y v * G.walk y v :=
      expect_congr rfl fun v _ => by
        simp only [tiltedWalk, LinearMap.coe_mk, AddHom.coe_mk, y, eh]; ring
    rw [heq]
    have hcorr := G.expect_mul_walk_pow_eq 1 y y
    simp only [pow_one] at hcorr
    rw [hcorr]
    have hctr : |𝔼 v, (y v - 𝔼 w, y w) * G.walk (fun w => y w - 𝔼 u, y u) v| ≤
        lam * 𝔼 v, (y v - 𝔼 w, y w) ^ 2 :=
      G.abs_expect_mul_walk_le (Fintype.expect_balance y)
    have hvar : 𝔼 v, (y v - 𝔼 w, y w) ^ 2 = 𝔼 v, y v ^ 2 - (𝔼 v, y v) ^ 2 :=
      Fintype.expect_sub_expect_sq y
    calc |(𝔼 v, y v) * (𝔼 v, y v) +
            𝔼 v, (y v - 𝔼 w, y w) * G.walk (fun w => y w - 𝔼 u, y u) v|
        ≤ |(𝔼 v, y v) * (𝔼 v, y v)| +
            |𝔼 v, (y v - 𝔼 w, y w) * G.walk (fun w => y w - 𝔼 u, y u) v| := abs_add_le _ _
      _ = (𝔼 v, y v) ^ 2 +
            |𝔼 v, (y v - 𝔼 w, y w) * G.walk (fun w => y w - 𝔼 u, y u) v| := by
          rw [← sq, abs_of_nonneg (sq_nonneg _)]
      _ ≤ (𝔼 v, y v) ^ 2 + lam * (𝔼 v, y v ^ 2 - (𝔼 v, y v) ^ 2) := by
          linarith only [hvar ▸ hctr]
      _ = s * (𝔼 v, y v) ^ 2 + lam * 𝔼 v, y v ^ 2 := by simp only [s]; ring
  have hEy_abs : |𝔼 v, y v| ≤ A * (𝔼 v, eh v) + (r / 3) * B := by
    have hsplit : 𝔼 v, y v = a * (𝔼 v, eh v) + 𝔼 v, (eh v - 1) * u v := by
      have hx (v : V) : y v = a * eh v + (eh v - 1) * u v + u v := by simp only [y, u]; ring
      simp_rw [hx, expect_add_distrib, ← mul_expect, hu0, add_zero]
    rw [hsplit]
    have hcs : |𝔼 v, (eh v - 1) * u v| ≤ (r / 3) * B := by
      calc |𝔼 v, (eh v - 1) * u v|
          ≤ 𝔼 v, |(eh v - 1) * u v| := abs_expect_le _ _
        _ = 𝔼 v, |eh v - 1| * |u v| := expect_congr rfl fun v _ => abs_mul _ _
        _ ≤ Real.sqrt (𝔼 v, |eh v - 1| ^ 2) * Real.sqrt (𝔼 v, |u v| ^ 2) :=
            Real.expect_mul_le_sqrt_mul_sqrt univ _ _
        _ = Real.sqrt (𝔼 v, (eh v - 1) ^ 2) * B := by simp only [sq_abs, B]
        _ ≤ (r / 3) * B := mul_le_mul_of_nonneg_right hA1 hB0
    calc |a * (𝔼 v, eh v) + 𝔼 v, (eh v - 1) * u v|
        ≤ |a * (𝔼 v, eh v)| + |𝔼 v, (eh v - 1) * u v| := abs_add_le _ _
      _ = A * (𝔼 v, eh v) + |𝔼 v, (eh v - 1) * u v| := by
          rw [abs_mul, abs_of_nonneg hEeh_nonneg]
      _ ≤ A * (𝔼 v, eh v) + (r / 3) * B := by linarith only [hcs]
  have hEy_sq : (𝔼 v, y v) ^ 2 ≤ (A * (𝔼 v, eh v) + (r / 3) * B) ^ 2 := by
    rw [← sq_abs (𝔼 v, y v)]
    exact pow_le_pow_left₀ (abs_nonneg _) hEy_abs 2
  have hEy2 : 𝔼 v, y v ^ 2 ≤
      A ^ 2 * (𝔼 v, ef v) + 2 * (2 * r / 3) * A * B + (1 + 4 * r / 3) * B ^ 2 := by
    have hsplit : 𝔼 v, y v ^ 2 =
        a ^ 2 * (𝔼 v, ef v) + 2 * a * (𝔼 v, (ef v - 1) * u v) + 𝔼 v, ef v * u v ^ 2 := by
      have hpt (v : V) : y v ^ 2 =
          a ^ 2 * ef v + 2 * a * ((ef v - 1) * u v) + 2 * a * u v + ef v * u v ^ 2 := by
        have : y v ^ 2 = ef v * (a + u v) ^ 2 := by simp only [y, u, mul_pow, heh_sq]; ring
        rw [this]; ring
      simp_rw [hpt, expect_add_distrib, ← mul_expect, hu0, mul_zero, add_zero]
    rw [hsplit]
    have hcs : |𝔼 v, (ef v - 1) * u v| ≤ (2 * r / 3) * B := by
      calc |𝔼 v, (ef v - 1) * u v|
          ≤ 𝔼 v, |(ef v - 1) * u v| := abs_expect_le _ _
        _ = 𝔼 v, |ef v - 1| * |u v| := expect_congr rfl fun v _ => abs_mul _ _
        _ ≤ Real.sqrt (𝔼 v, |ef v - 1| ^ 2) * Real.sqrt (𝔼 v, |u v| ^ 2) :=
            Real.expect_mul_le_sqrt_mul_sqrt univ _ _
        _ = Real.sqrt (𝔼 v, (ef v - 1) ^ 2) * B := by simp only [sq_abs, B]
        _ ≤ (2 * r / 3) * B := mul_le_mul_of_nonneg_right hA2 hB0
    have hmid : 2 * a * (𝔼 v, (ef v - 1) * u v) ≤ 2 * (2 * r / 3) * A * B := by
      have h1 : 2 * a * (𝔼 v, (ef v - 1) * u v) ≤ 2 * A * |𝔼 v, (ef v - 1) * u v| := by
        calc 2 * a * (𝔼 v, (ef v - 1) * u v)
            ≤ |2 * a * (𝔼 v, (ef v - 1) * u v)| := le_abs_self _
          _ = 2 * A * |𝔼 v, (ef v - 1) * u v| := by
              rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      have h2 : 2 * A * |𝔼 v, (ef v - 1) * u v| ≤ 2 * A * ((2 * r / 3) * B) :=
        mul_le_mul_of_nonneg_left hcs (by linarith only [hA0])
      linarith only [h1, h2]
    have htail : 𝔼 v, ef v * u v ^ 2 ≤ (1 + 4 * r / 3) * B ^ 2 := by
      rw [hBsq, mul_expect]
      exact expect_le_expect fun v _ => mul_le_mul_of_nonneg_right (hef_pt v) (sq_nonneg _)
    rw [sq_abs]
    linarith only [hmid, htail]
  -- Combine quadratic form bounds with isolated arithmetic.
  have hsum_sl : s + lam = 1 := by simp only [s]; ring
  have hcA : s * (𝔼 v, eh v) ^ 2 + lam * (𝔼 v, ef v) ≤ 1 + r ^ 2 / 4 := by
    have h1 : s * (𝔼 v, eh v) ^ 2 ≤ s * (𝔼 v, ef v) := mul_le_mul_of_nonneg_left hEeh_sq hs.le
    have h2 : (s + lam) * (𝔼 v, ef v) = 𝔼 v, ef v := by rw [hsum_sl, one_mul]
    linarith only [h1, h2, hEef]
  have hcAB : s * (𝔼 v, eh v) * (r / 3) + lam * (2 * r / 3) ≤ 2 * r / 3 := by
    have h1 : (𝔼 v, eh v) * (r / 3) ≤ 2 * (r / 3) :=
      mul_le_mul_of_nonneg_right hEeh_le (by linarith only [hr])
    have h2 : s * ((𝔼 v, eh v) * (r / 3)) ≤ s * (2 * (r / 3)) :=
      mul_le_mul_of_nonneg_left h1 hs.le
    have h3 : s * (2 * (r / 3)) + lam * (2 * r / 3) = (s + lam) * (2 * r / 3) := by ring
    rw [hsum_sl, one_mul] at h3
    linarith only [h2, h3]
  have hcB : s * (r / 3) ^ 2 + lam * (1 + 4 * r / 3) ≤ 1 - s / 2 := by
    have hlam_eq : lam = 1 - s := by linarith only [hsum_sl]
    have h1 : (r / 3) ^ 2 ≤ (s / 9) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hr]) (by linarith only [hrl]) 2
    have h2 : s * (r / 3) ^ 2 ≤ s * (s / 9) ^ 2 := mul_le_mul_of_nonneg_left h1 hs.le
    have h3 : s * (s / 9) ^ 2 ≤ s / 81 := by
      have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs, hs1]
      nlinarith only [hs, hs2]
    have h4 : lam * (1 + 4 * r / 3) ≤ (1 - s) * (1 + 4 * s / 9) := by
      rw [hlam_eq]
      exact mul_le_mul_of_nonneg_left (by linarith only [hrl]) (by linarith only [hs1])
    have h5 : (1 - s) * (1 + 4 * s / 9) ≤ 1 - 5 * s / 9 := by nlinarith only [sq_nonneg s]
    linarith only [h2, h3, h4, h5, hs]
  have hquad : s * (𝔼 v, y v) ^ 2 + lam * 𝔼 v, y v ^ 2 ≤
      (1 + r ^ 2 / 4) * A ^ 2 + 2 * (2 * r / 3) * A * B + (1 - s / 2) * B ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hEy_sq hs.le
    have h2 := mul_le_mul_of_nonneg_left hEy2 hlam0
    have hexpand :
        s * (A * (𝔼 v, eh v) + (r / 3) * B) ^ 2 +
          lam * (A ^ 2 * (𝔼 v, ef v) + 2 * (2 * r / 3) * A * B + (1 + 4 * r / 3) * B ^ 2) =
        (s * (𝔼 v, eh v) ^ 2 + lam * (𝔼 v, ef v)) * A ^ 2 +
          2 * (s * (𝔼 v, eh v) * (r / 3) + lam * (2 * r / 3)) * (A * B) +
          (s * (r / 3) ^ 2 + lam * (1 + 4 * r / 3)) * B ^ 2 := by ring
    have hAterm := mul_le_mul_of_nonneg_right hcA (sq_nonneg A)
    have hABterm := mul_le_mul_of_nonneg_right hcAB (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (mul_nonneg hA0 hB0))
    have hBterm := mul_le_mul_of_nonneg_right hcB (sq_nonneg B)
    linarith only [h1, h2, hexpand, hAterm, hABterm, hBterm]
  have hyoung : 2 * (2 * r / 3) * A * B ≤ (8 * r ^ 2 / (9 * s)) * A ^ 2 + (s / 2) * B ^ 2 := by
    have hsq : 0 ≤ (4 * r / (3 * s) * A - B) ^ 2 * (s / 2) := by positivity
    have hident :
        (8 * r ^ 2 / (9 * s)) * A ^ 2 + (s / 2) * B ^ 2 - 2 * (2 * r / 3) * A * B =
          (4 * r / (3 * s) * A - B) ^ 2 * (s / 2) := by
      field_simp; ring
    linarith only [hsq, hident]
  have hfinalA : 1 + r ^ 2 / 4 + 8 * r ^ 2 / (9 * s) ≤ 1 + 3 * r ^ 2 / (2 * s) := by
    have hr2s : r ^ 2 / 4 ≤ r ^ 2 / (4 * s) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [sq_nonneg r, hs1]
    have hcoef : 3 * r ^ 2 / (2 * s) - (r ^ 2 / (4 * s) + 8 * r ^ 2 / (9 * s)) =
        13 * r ^ 2 / (36 * s) := by field_simp; ring
    have hpos : 0 ≤ 13 * r ^ 2 / (36 * s) := by positivity
    linarith only [hr2s, hcoef, hpos]
  have hfinalB : (1 : ℝ) ≤ 1 + 3 * r ^ 2 / (2 * s) := le_add_of_nonneg_right (by positivity)
  have hAfinal := mul_le_mul_of_nonneg_right hfinalA (sq_nonneg A)
  have hBfinal := mul_le_mul_of_nonneg_right hfinalB (sq_nonneg B)
  rw [hpyth]
  linarith only [hspec, hquad, hyoung, hAfinal, hBfinal]

/-- **Gillman moment-generating bound (uniform start)**: for every `[0, 1]`-valued function `f` and
every `0 ≤ r ≤ (1 - λ(G)) / 3`,
`𝔼 exp (r ∑_{i ≤ t} (f(Xᵢ) - 𝔼 f)) ≤ exp (3 r² (t + 1) / (2 (1 - λ(G))))`. -/
theorem expect_exp_mul_sum_expanderWalk_le (G : RotationMap V D)
    {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc 0 1) {r : ℝ} (hr : 0 ≤ r)
    (hrl : 3 * r ≤ 1 - G.spectralExpansion) (t : ℕ) :
    𝔼 p : V × (Fin t → D),
        Real.exp (r * ∑ i : Fin (t + 1), (f (G.walkAt p i) - 𝔼 v, f v)) ≤
      Real.exp (3 * r ^ 2 * (t + 1) / (2 * (1 - G.spectralExpansion))) := by
  set s := 1 - G.spectralExpansion
  have hs0 : 0 ≤ s := sub_nonneg.mpr G.spectralExpansion_le_one
  set g : V → ℝ := fun v => f v - 𝔼 u, f u
  rcases eq_or_lt_of_le hs0 with hs_eq | hs_pos
  · have hr0 : r = 0 := by linarith
    simp [hr0, ← hs_eq]
  have hmgf :
      𝔼 p : V × (Fin t → D), Real.exp (r * ∑ i : Fin (t + 1), g (G.walkAt p i)) =
        𝔼 v : V, G.weightedWalk t (fun _ w => Real.exp (r * g w)) v := by
    rw [G.expect_weightedWalk]
    refine expect_congr rfl fun p _ => ?_
    rw [mul_sum, Fin.sum_univ_eq_sum_range (fun i => r * g (G.walkAt p i)) (t + 1), Real.exp_sum]
  rw [hmgf]
  set ρ := 1 + 3 * r ^ 2 / (2 * s)
  have hρ : 1 ≤ ρ := le_add_of_nonneg_right (by positivity)
  have hnorm : ∀ x : V → ℝ, 𝔼 v, tiltedWalk G g r x v ^ 2 ≤ ρ ^ 2 * 𝔼 v, x v ^ 2 :=
    expect_sq_le_of_selfAdjoint_rayleigh (tiltedWalk_selfAdjoint G g r) (by linarith)
      (abs_expect_mul_tiltedWalk_le G hf hr hs_pos hrl)
  set eh : V → ℝ := fun v => Real.exp (r / 2 * g v)
  have hEef : 𝔼 v, eh v ^ 2 ≤ ρ := by
    have hs1 : s ≤ 1 := by simp only [s]; linarith [G.spectralExpansion_nonneg]
    have h1 := expect_exp_mul_sub_le hf hr (by linarith)
    have hr2s : r ^ 2 / 4 ≤ 3 * r ^ 2 / (2 * s) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [sq_nonneg r, hs1]
    calc 𝔼 v, eh v ^ 2 = 𝔼 v, Real.exp (r * g v) :=
          expect_congr rfl fun v _ => by simp only [eh, sq, ← Real.exp_add]; congr 1; ring
      _ ≤ 1 + r ^ 2 / 4 := h1
      _ ≤ ρ := by simp only [ρ]; linarith
  have hrewrite :
      𝔼 v : V, G.weightedWalk t (fun _ w => Real.exp (r * g w)) v =
        𝔼 v : V, eh v * (tiltedWalk G g r ^ t) eh v :=
    expect_congr rfl fun v _ => weightedWalk_exp_eq_mul_tiltedWalk_pow G g r t v
  rw [hrewrite]
  have hcs := Real.expect_mul_le_sqrt_mul_sqrt univ eh ((tiltedWalk G g r ^ t) eh)
  have hpow := expect_pow_sq_le hnorm t eh
  have hsqrt : Real.sqrt (𝔼 v, (tiltedWalk G g r ^ t) eh v ^ 2) ≤
      ρ ^ t * Real.sqrt (𝔼 v, eh v ^ 2) := by
    calc Real.sqrt (𝔼 v, (tiltedWalk G g r ^ t) eh v ^ 2)
        ≤ Real.sqrt ((ρ ^ t) ^ 2 * 𝔼 v, eh v ^ 2) := by
          refine Real.sqrt_le_sqrt (hpow.trans_eq ?_)
          rw [mul_comm 2 t, pow_mul]
      _ = ρ ^ t * Real.sqrt (𝔼 v, eh v ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (by linarith) t)]
  calc 𝔼 v : V, eh v * (tiltedWalk G g r ^ t) eh v
      ≤ Real.sqrt (𝔼 v, eh v ^ 2) * (ρ ^ t * Real.sqrt (𝔼 v, eh v ^ 2)) :=
        hcs.trans (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _))
    _ = ρ ^ t * (𝔼 v, eh v ^ 2) := by
        rw [mul_left_comm, Real.mul_self_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ ρ ^ t * ρ := mul_le_mul_of_nonneg_left hEef (pow_nonneg (by linarith) t)
    _ = ρ ^ (t + 1) := (pow_succ ρ t).symm
    _ ≤ Real.exp (3 * r ^ 2 / (2 * s)) ^ (t + 1) := by
        refine pow_le_pow_left₀ (by linarith) ?_ (t + 1)
        linarith [Real.add_one_le_exp (3 * r ^ 2 / (2 * s))]
    _ = Real.exp (3 * r ^ 2 * (t + 1) / (2 * s)) := by
        rw [← Real.exp_nat_mul]; push_cast; congr 1; ring

/-- **Gillman moment-generating bound (arbitrary initial distribution `q : PMF V`)**: starting from
`q`, the moment-generating function of the walk sum is bounded by
`exp (r / 2) * l2NormRatio q * exp (3 r² (t + 1) / (2 (1 - λ(G))))`. -/
theorem sum_walkPMF_exp_mul_sum_le (G : RotationMap V D) (q : PMF V)
    {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc 0 1) {r : ℝ} (hr : 0 ≤ r)
    (hrl : 3 * r ≤ 1 - G.spectralExpansion) (t : ℕ) :
    ∑ p : V × (Fin t → D),
        (walkPMF G q t p).toReal *
          Real.exp (r * ∑ i : Fin (t + 1), (f (G.walkAt p i) - 𝔼 v, f v)) ≤
      Real.exp (r / 2) * l2NormRatio q *
        Real.exp (3 * r ^ 2 * (t + 1) / (2 * (1 - G.spectralExpansion))) := by
  set s := 1 - G.spectralExpansion
  have hs0 : 0 ≤ s := sub_nonneg.mpr G.spectralExpansion_le_one
  set g : V → ℝ := fun v => f v - 𝔼 u, f u
  rcases eq_or_lt_of_le hs0 with hs_eq | hs_pos
  · have hr0 : r = 0 := by linarith
    simp only [hr0, zero_pow two_ne_zero, mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one,
      one_mul, sum_toReal]
    exact one_le_l2NormRatio q
  rw [sum_walkPMF_toReal_mul]
  have hinner (v : V) :
      𝔼 k : Fin t → D, Real.exp (r * ∑ i : Fin (t + 1), (f (G.walkAt (v, k) i) - 𝔼 u, f u)) =
        G.weightedWalk t (fun _ w => Real.exp (r * g w)) v := by
    rw [← G.expect_prod_walkAt t (fun _ w => Real.exp (r * g w)) v]
    refine expect_congr rfl fun k _ => ?_
    rw [mul_sum, Fin.sum_univ_eq_sum_range (fun i => r * g (G.walkAt (v, k) i)) (t + 1),
      Real.exp_sum]
  simp_rw [hinner]
  set ρ := 1 + 3 * r ^ 2 / (2 * s)
  have hρ : 1 ≤ ρ := le_add_of_nonneg_right (by positivity)
  have hnorm : ∀ x : V → ℝ, 𝔼 v, tiltedWalk G g r x v ^ 2 ≤ ρ ^ 2 * 𝔼 v, x v ^ 2 :=
    expect_sq_le_of_selfAdjoint_rayleigh (tiltedWalk_selfAdjoint G g r) (by linarith)
      (abs_expect_mul_tiltedWalk_le G hf hr hs_pos hrl)
  set eh : V → ℝ := fun v => Real.exp (r / 2 * g v)
  have hmean_mem : 𝔼 u, f u ∈ Set.Icc 0 1 :=
    ⟨expect_nonneg fun u _ => (hf u).1,
      (expect_le_expect fun u _ => (hf u).2).trans_eq (Fintype.expect_const (1 : ℝ))⟩
  have hg1 (v : V) : |g v| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [(hf v).1, (hf v).2, hmean_mem.1, hmean_mem.2]
  have hEef : 𝔼 v, eh v ^ 2 ≤ ρ := by
    have hs1 : s ≤ 1 := by simp only [s]; linarith [G.spectralExpansion_nonneg]
    have h1 := expect_exp_mul_sub_le hf hr (by linarith)
    have hr2s : r ^ 2 / 4 ≤ 3 * r ^ 2 / (2 * s) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [sq_nonneg r, hs1]
    calc 𝔼 v, eh v ^ 2 = 𝔼 v, Real.exp (r * g v) :=
          expect_congr rfl fun v _ => by simp only [eh, sq, ← Real.exp_add]; congr 1; ring
      _ ≤ 1 + r ^ 2 / 4 := h1
      _ ≤ ρ := by simp only [ρ]; linarith
  have hrewrite :
      𝔼 v : V, ((Fintype.card V : ℝ) * (q v).toReal) *
          G.weightedWalk t (fun _ w => Real.exp (r * g w)) v =
        𝔼 v : V, ((Fintype.card V : ℝ) * (q v).toReal * eh v) *
          (tiltedWalk G g r ^ t) eh v :=
    expect_congr rfl fun v _ => by
      rw [weightedWalk_exp_eq_mul_tiltedWalk_pow G g r t v]
      simp only [eh]; ring
  rw [hrewrite]
  have hcs := Real.expect_mul_le_sqrt_mul_sqrt univ
    (fun v : V => (Fintype.card V : ℝ) * (q v).toReal * eh v) ((tiltedWalk G g r ^ t) eh)
  have hleft :
      Real.sqrt (𝔼 v : V, ((Fintype.card V : ℝ) * (q v).toReal * eh v) ^ 2) ≤
        Real.exp (r / 2) * l2NormRatio q := by
    have hpt (v : V) : eh v ≤ Real.exp (r / 2) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) (abs_le.mp (hg1 v)).2)
    calc Real.sqrt (𝔼 v : V, ((Fintype.card V : ℝ) * (q v).toReal * eh v) ^ 2)
        ≤ Real.sqrt (Real.exp (r / 2) ^ 2 *
            𝔼 v : V, ((Fintype.card V : ℝ) * (q v).toReal) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [mul_expect]
          refine expect_le_expect fun v _ => ?_
          rw [mul_pow, mul_comm (Real.exp (r / 2) ^ 2)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.exp_pos _).le (hpt v) 2) (sq_nonneg _)
      _ = Real.exp (r / 2) * l2NormRatio q := by
          rw [expect_density_sq_eq_l2NormRatio_sq, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq (l2NormRatio_nonneg q)]
  have hpow := expect_pow_sq_le hnorm t eh
  have hright :
      Real.sqrt (𝔼 v, (tiltedWalk G g r ^ t) eh v ^ 2) ≤ ρ ^ (t + 1) := by
    have hsqrt_le : Real.sqrt (𝔼 v, eh v ^ 2) ≤ ρ := by
      have h1 : Real.sqrt (𝔼 v, eh v ^ 2) ≤ Real.sqrt ρ := Real.sqrt_le_sqrt hEef
      have h2 : Real.sqrt ρ ≤ ρ := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      exact h1.trans h2
    calc Real.sqrt (𝔼 v, (tiltedWalk G g r ^ t) eh v ^ 2)
        ≤ Real.sqrt ((ρ ^ t) ^ 2 * 𝔼 v, eh v ^ 2) := by
          refine Real.sqrt_le_sqrt (hpow.trans_eq ?_)
          rw [mul_comm 2 t, pow_mul]
      _ = ρ ^ t * Real.sqrt (𝔼 v, eh v ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (by linarith) t)]
      _ ≤ ρ ^ t * ρ := mul_le_mul_of_nonneg_left hsqrt_le (pow_nonneg (by linarith) t)
      _ = ρ ^ (t + 1) := (pow_succ ρ t).symm
  have hexp_pow : ρ ^ (t + 1) ≤ Real.exp (3 * r ^ 2 * (t + 1) / (2 * s)) := by
    calc ρ ^ (t + 1)
        ≤ Real.exp (3 * r ^ 2 / (2 * s)) ^ (t + 1) := by
          refine pow_le_pow_left₀ (by linarith) ?_ (t + 1)
          linarith [Real.add_one_le_exp (3 * r ^ 2 / (2 * s))]
      _ = Real.exp (3 * r ^ 2 * (t + 1) / (2 * s)) := by
          rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  have hcoef0 : 0 ≤ Real.exp (r / 2) * l2NormRatio q :=
    mul_nonneg (Real.exp_pos _).le (l2NormRatio_nonneg q)
  calc _ ≤ (Real.exp (r / 2) * l2NormRatio q) * ρ ^ (t + 1) :=
        hcs.trans (mul_le_mul hleft hright (Real.sqrt_nonneg _) hcoef0)
    _ ≤ Real.exp (r / 2) * l2NormRatio q *
          Real.exp (3 * r ^ 2 * (t + 1) / (2 * s)) :=
        mul_le_mul_of_nonneg_left hexp_pow hcoef0

/-- **Gillman spectral concentration (one-sided upper tail, uniform start)**: for any
`[0, 1]`-valued function `f` and `ε > 0`, the empirical average over a uniformly started `t`-step
expander walk exceeds `𝔼 f` by at least `ε` with probability at most
`exp (-(1 - λ(G)) * ε² * (t + 1) / 6)`. -/
theorem prob_expanderWalk_sampleMean_sub_ge_le (G : RotationMap V D) (t : ℕ)
    {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc 0 1) {ε : ℝ} (hε : 0 < ε) :
    ((PMF.uniformOfFintype (V × (Fin t → D))).toOuterMeasure
      {p : V × (Fin t → D) | ε ≤ sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v}).toReal ≤
      Real.exp (-(1 - G.spectralExpansion) * ε ^ 2 * (t + 1) / 6) := by
  classical
  set s := 1 - G.spectralExpansion
  have hs : 0 ≤ s := sub_nonneg.mpr G.spectralExpansion_le_one
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  rw [uniformOfFintype_toOuterMeasure_toReal_eq_dens]
  rcases le_or_gt ε 1 with hε1 | hε1
  · set r := ε * s / 3
    have hr : 0 ≤ r := by positivity
    have hrl : 3 * r ≤ s := by simp only [r]; nlinarith
    have hmgf := expect_exp_mul_sum_expanderWalk_le G hf hr hrl t
    have hmarkov := Fintype.mul_dens_filter_le_expect (𝕜 := ℝ)
      (f := fun p : V × (Fin t → D) =>
        Real.exp (r * ∑ i : Fin (t + 1), (f (G.walkAt p i) - 𝔼 v, f v)))
      (fun _ => (Real.exp_pos _).le) (Real.exp (r * (ε * ((t : ℝ) + 1))))
    have hsub :
        ({p : V × (Fin t → D) |
            ε ≤ sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v} : Finset _) ⊆
        ({p : V × (Fin t → D) |
            Real.exp (r * (ε * ((t : ℝ) + 1))) ≤
              Real.exp (r * ∑ i : Fin (t + 1),
                (f (G.walkAt p i) - 𝔼 v, f v))} : Finset _) := by
      intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hr)
      rw [sum_sub_eq_mul_sampleMean_sub G t f p]
      nlinarith
    have hdens :
        (dens {p : V × (Fin t → D) |
            ε ≤ sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v} : ℝ) ≤
          Real.exp (3 * r ^ 2 * (t + 1) / (2 * s)) / Real.exp (r * (ε * ((t : ℝ) + 1))) := by
      rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
      have hmono : (dens {p : V × (Fin t → D) |
            ε ≤ sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v} : ℝ) ≤
          dens {p : V × (Fin t → D) |
            Real.exp (r * (ε * ((t : ℝ) + 1))) ≤
              Real.exp (r * ∑ i : Fin (t + 1), (f (G.walkAt p i) - 𝔼 v, f v))} := by
        exact_mod_cast dens_le_dens hsub
      exact (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans (hmarkov.trans hmgf)
    refine hdens.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    rcases eq_or_lt_of_le hs with hs0 | hs0
    · simp [r, ← hs0]
    · simp only [r]; field_simp; ring
  · have hempty :
        ({p : V × (Fin t → D) |
            ε ≤ sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v} : Finset _) = ∅ := by
      rw [filter_eq_empty_iff]
      intro p _
      have h1 : sampleMean (expanderWalkSampler G t) f p ≤ 1 := (sampleMean_mem_Icc _ hf p).2
      have h0 : 0 ≤ 𝔼 v, f v := expect_nonneg fun v _ => (hf v).1
      linarith
    rw [hempty, dens_empty, NNRat.cast_zero]
    exact (Real.exp_pos _).le

/-- **Gillman spectral concentration (two-sided, uniform start)**: for any `[0, 1]`-valued function
`f` and `ε > 0`, the empirical average over a uniformly started `t`-step expander walk deviates
from `𝔼 f` by at least `ε` with probability at most `2 exp (-(1 - λ(G)) * ε² * (t + 1) / 6)`. -/
theorem prob_expanderWalk_abs_sampleMean_sub_ge_le (G : RotationMap V D) (t : ℕ)
    {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc 0 1) {ε : ℝ} (hε : 0 < ε) :
    ((PMF.uniformOfFintype (V × (Fin t → D))).toOuterMeasure
      {p : V × (Fin t → D) | ε ≤ |sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v|}).toReal ≤
      2 * Real.exp (-(1 - G.spectralExpansion) * ε ^ 2 * (t + 1) / 6) :=
  prob_abs_sampleMean_sub_ge_le_of_upper (PMF.uniformOfFintype (V × (Fin t → D)))
    (expanderWalkSampler G t) (fun _ hg => prob_expanderWalk_sampleMean_sub_ge_le G t hg hε) hf

/-- **Gillman spectral concentration (one-sided upper tail, arbitrary initial distribution `q`)**:
starting from any distribution `q : PMF V`, the walk average exceeds `𝔼 f` by at least `ε > 0`
with probability at most `exp (1 / 6) * l2NormRatio q * exp (-(1 - λ(G)) * ε² * (t + 1) / 6)`. -/
theorem prob_walkPMF_sampleMean_sub_ge_le (G : RotationMap V D) (q : PMF V) (t : ℕ)
    {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc 0 1) {ε : ℝ} (hε : 0 < ε) :
    ((walkPMF G q t).toOuterMeasure
      {p : V × (Fin t → D) | ε ≤ sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v}).toReal ≤
      Real.exp (1 / 6) * l2NormRatio q *
        Real.exp (-(1 - G.spectralExpansion) * ε ^ 2 * (t + 1) / 6) := by
  classical
  set s := 1 - G.spectralExpansion
  have hs : 0 ≤ s := sub_nonneg.mpr G.spectralExpansion_le_one
  have hs1 : s ≤ 1 := by simp only [s]; linarith [G.spectralExpansion_nonneg]
  rcases le_or_gt ε 1 with hε1 | hε1
  · set r := ε * s / 3
    have hr : 0 ≤ r := by positivity
    have hrl : 3 * r ≤ s := by simp only [r]; nlinarith
    have hr3 : r / 2 ≤ 1 / 6 := by simp only [r]; nlinarith
    have hmgf := sum_walkPMF_exp_mul_sum_le G q hf hr hrl t
    have hmarkov :
        Real.exp (r * (ε * ((t : ℝ) + 1))) *
          ((walkPMF G q t).toOuterMeasure
            {p : V × (Fin t → D) |
              ε ≤ sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v}).toReal ≤
        ∑ p : V × (Fin t → D), (walkPMF G q t p).toReal *
          Real.exp (r * ∑ i : Fin (t + 1), (f (G.walkAt p i) - 𝔼 v, f v)) := by
      rw [toOuterMeasure_toReal_eq_sum_ite, mul_sum]
      refine sum_le_sum fun p _ => ?_
      split_ifs with hp
      · rw [mul_one, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hr))
          ENNReal.toReal_nonneg
        rw [sum_sub_eq_mul_sampleMean_sub G t f p]
        have hp' : ε ≤ sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v := hp
        nlinarith
      · rw [mul_zero, mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
    have hdiv :
        ((walkPMF G q t).toOuterMeasure
          {p : V × (Fin t → D) |
            ε ≤ sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v}).toReal ≤
        Real.exp (r / 2) * l2NormRatio q *
          (Real.exp (3 * r ^ 2 * (t + 1) / (2 * s)) / Real.exp (r * (ε * ((t : ℝ) + 1)))) := by
      rw [← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hmarkov.trans hmgf
    have hexp_eq :
        Real.exp (3 * r ^ 2 * (t + 1) / (2 * s)) / Real.exp (r * (ε * ((t : ℝ) + 1))) =
          Real.exp (-s * ε ^ 2 * (t + 1) / 6) := by
      rw [← Real.exp_sub]
      congr 1
      rcases eq_or_lt_of_le hs with hs0 | hs0
      · simp [r, ← hs0]
      · simp only [r]; field_simp; ring
    rw [hexp_eq] at hdiv
    refine hdiv.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr3) (l2NormRatio_nonneg q))
      (Real.exp_pos _).le
  · have hempty :
        {p : V × (Fin t → D) | ε ≤ sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have h1 : sampleMean (expanderWalkSampler G t) f p ≤ 1 := (sampleMean_mem_Icc _ hf p).2
      have h0 : 0 ≤ 𝔼 v, f v := expect_nonneg fun v _ => (hf v).1
      linarith
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    have := l2NormRatio_nonneg q
    positivity

/-- **Gillman spectral concentration (two-sided, arbitrary initial distribution `q`)**: starting
from any `q : PMF V`, the walk average deviates from `𝔼 f` by at least `ε > 0` with probability at
most `2 exp (1 / 6) * l2NormRatio q * exp (-(1 - λ(G)) * ε² * (t + 1) / 6)`. -/
theorem prob_walkPMF_abs_sampleMean_sub_ge_le (G : RotationMap V D) (q : PMF V) (t : ℕ)
    {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc 0 1) {ε : ℝ} (hε : 0 < ε) :
    ((walkPMF G q t).toOuterMeasure
      {p : V × (Fin t → D) | ε ≤ |sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v|}).toReal ≤
      2 * Real.exp (1 / 6) * l2NormRatio q *
        Real.exp (-(1 - G.spectralExpansion) * ε ^ 2 * (t + 1) / 6) := by
  have h := prob_abs_sampleMean_sub_ge_le_of_upper (walkPMF G q t) (expanderWalkSampler G t)
    (fun _ hg => prob_walkPMF_sampleMean_sub_ge_le G q t hg hε) hf
  linarith

end GillmanConcentration

/-! ### Randomness-efficient expander samplers, derived extractors, and concrete witnesses -/

section RandomnessEfficientSamplers

variable {V D : Type*} [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]

/-- **Expander random-walk averaging sampler**: via Gillman spectral concentration,
`expanderWalkSampler G t` is an `(ε, 2 exp (-(1 - λ(G)) * ε² * (t + 1) / 6))`-averaging sampler
using randomness space of cardinality `|V| * |D|^t`. -/
theorem isAveragingSampler_expanderWalkSampler (G : RotationMap V D) (t : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    IsAveragingSampler (expanderWalkSampler G t) ε
      (2 * Real.exp (-(1 - G.spectralExpansion) * ε ^ 2 * (t + 1) / 6)) := by
  intro f hf
  have hsub :
      {p : V × (Fin t → D) | ε < |sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v|} ⊆
      {p : V × (Fin t → D) | ε ≤ |sampleMean (expanderWalkSampler G t) f p - 𝔼 v, f v|} :=
    fun _ hω => Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hω))
  exact (toOuterMeasure_toReal_mono _ hsub).trans
    (prob_expanderWalk_abs_sampleMean_sub_ge_le G t hf hε)

/-- **Explicit walk length for `(ε, δ)`-averaging samplers**: whenever `λ(G) < 1`, `0 < ε`,
`0 < δ`, and `6 log (2 / δ) / ((1 - λ(G)) * ε²) ≤ t + 1`, `expanderWalkSampler G t` is an
`(ε, δ)`-averaging sampler. -/
theorem isAveragingSampler_expanderWalkSampler_of_log_le (G : RotationMap V D)
    (hlam : G.spectralExpansion < 1) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {t : ℕ}
    (ht : 6 * Real.log (2 / δ) / ((1 - G.spectralExpansion) * ε ^ 2) ≤ (t : ℝ) + 1) :
    IsAveragingSampler (expanderWalkSampler G t) ε δ := by
  refine (isAveragingSampler_expanderWalkSampler G t hε).mono le_rfl ?_
  have hpos : 0 < (1 - G.spectralExpansion) * ε ^ 2 :=
    mul_pos (sub_pos.mpr hlam) (sq_pos_of_pos hε)
  have hmul : 6 * Real.log (2 / δ) ≤ (1 - G.spectralExpansion) * ε ^ 2 * ((t : ℝ) + 1) := by
    have := (div_le_iff₀ hpos).mp ht
    linarith
  have hexp :
      Real.exp (-(1 - G.spectralExpansion) * ε ^ 2 * ((t : ℝ) + 1) / 6) ≤ δ / 2 := by
    calc Real.exp (-(1 - G.spectralExpansion) * ε ^ 2 * ((t : ℝ) + 1) / 6)
        ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  linarith

/-- **Seeded randomness extractor from expander random walks**: combining Gillman concentration
with the sampler-to-extractor theorem, `expanderWalkSampler G t` is a seeded extractor with seed
space `Fin (t + 1)` (only `log₂ (t + 1)` seed bits). -/
theorem isExtractor_expanderWalkSampler (G : RotationMap V D) (t : ℕ) {ε : ℝ} (hε : 0 < ε)
    (k : ℝ) :
    IsExtractor (expanderWalkSampler G t) k
      (ε + 2 * Real.exp (-(1 - G.spectralExpansion) * ε ^ 2 * (t + 1) / 6) *
        (Fintype.card V * (Fintype.card D : ℝ) ^ t) * (2 : ℝ) ^ (-k)) := by
  have hext := (isAveragingSampler_expanderWalkSampler G t hε).isExtractor hε.le k
  have hcard :
      (Fintype.card (V × (Fin t → D)) : ℝ) = Fintype.card V * (Fintype.card D : ℝ) ^ t := by
    simp [Fintype.card_prod]
  simpa only [hcard] using hext

/-- **Universal existence of randomness-efficient averaging samplers**: on every nonempty finite
domain `V` and for every `ε > 0` and `δ > 0`, a walk of length
`t = ⌈2160000 * log (2 / δ) / ε²⌉₊` on the `120`-regular expander `RotationMap.expander V` gives an
`(ε, δ)`-averaging sampler with randomness space of cardinality `|V| * 120^t`. -/
theorem exists_randomnessEfficient_averagingSampler (V : Type*) [Fintype V] [Nonempty V]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ t : ℕ, t ≤ Nat.ceil (2160000 * Real.log (2 / δ) / ε ^ 2) ∧
      IsAveragingSampler (expanderWalkSampler (RotationMap.expander V) t) ε δ ∧
      Fintype.card (V × (Fin t → Fin 120)) = Fintype.card V * 120 ^ t := by
  set G := RotationMap.expander V
  have hspec : G.spectralExpansion ≤ 1 - 1 / 360000 := spectralExpansion_expander_le V
  have hgap : (1 / 360000 : ℝ) ≤ 1 - G.spectralExpansion := by linarith
  have hlam : G.spectralExpansion < 1 := by linarith
  set t := Nat.ceil (2160000 * Real.log (2 / δ) / ε ^ 2)
  refine ⟨t, le_rfl, ?_, by simp [Fintype.card_prod]⟩
  refine isAveragingSampler_expanderWalkSampler_of_log_le G hlam hε hδ ?_
  have hceil : 2160000 * Real.log (2 / δ) / ε ^ 2 ≤ (t : ℝ) := Nat.le_ceil _
  rcases le_or_gt (Real.log (2 / δ)) 0 with hlog | hlog
  · have hneg : 6 * Real.log (2 / δ) / ((1 - G.spectralExpansion) * ε ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) t]
  · have hdiv :
        6 * Real.log (2 / δ) / ((1 - G.spectralExpansion) * ε ^ 2) ≤
          6 * Real.log (2 / δ) / ((1 / 360000) * ε ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hgap (sq_nonneg ε))
    have hcalc : 6 * Real.log (2 / δ) / ((1 / 360000) * ε ^ 2) =
        2160000 * Real.log (2 / δ) / ε ^ 2 := by ring
    linarith

/-- **Explicit computable averaging sampler on `Fin n`**: walks on `RotationMap.arithmeticExpander`
yield a completely constructive `(ε, δ)`-averaging sampler on `Fin n` for every `n ≥ 1`. -/
theorem isAveragingSampler_arithmeticExpanderWalk (n : ℕ) [NeZero n] {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) {t : ℕ}
    (ht : 6 * Real.log (2 / δ) / ((9 / (400 * (257 : ℝ) ^ 16)) * ε ^ 2) ≤ (t : ℝ) + 1) :
    IsAveragingSampler (expanderWalkSampler (arithmeticExpander n) t) ε δ := by
  have hspec := spectralExpansion_arithmeticExpander_le n
  have hgap : (9 / (400 * (257 : ℝ) ^ 16)) ≤ 1 - (arithmeticExpander n).spectralExpansion := by
    linarith
  have hlam : (arithmeticExpander n).spectralExpansion < 1 :=
    spectralExpansion_arithmeticExpander_lt_one n
  refine isAveragingSampler_expanderWalkSampler_of_log_le (arithmeticExpander n) hlam hε hδ ?_
  rcases le_or_gt (Real.log (2 / δ)) 0 with hlog | hlog
  · have hneg :
        6 * Real.log (2 / δ) / ((1 - (arithmeticExpander n).spectralExpansion) * ε ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) t]
  · refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hgap (sq_nonneg ε))).trans ht

/-! ### Concrete non-vacuity witnesses -/

/-- **Concrete positive witness (affine-plane neighborhood sampler)**: over any finite field `K`,
the affine-plane neighborhood sampler on `K × K` is an `(ε, 1 / (4 * |K| * ε²))`-averaging sampler
using `|K|²` seeds and `|K|` samples per seed. -/
theorem isAveragingSampler_affinePlane_neighborSampler (K : Type*) [Field K] [Fintype K]
    {ε : ℝ} (hε : 0 < ε) :
    IsAveragingSampler (neighborSampler (affinePlane K)) ε
      (1 / (4 * (Fintype.card K : ℝ) * ε ^ 2)) := by
  refine (isAveragingSampler_neighborSampler (affinePlane K) hε).mono le_rfl ?_
  have hspec := spectralExpansion_affinePlane_le K
  have hsq : (affinePlane K).spectralExpansion ^ 2 ≤ 1 / (Fintype.card K : ℝ) := by
    calc (affinePlane K).spectralExpansion ^ 2
        ≤ (Real.sqrt (1 / (Fintype.card K : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (affinePlane K).spectralExpansion_nonneg hspec 2
      _ = 1 / (Fintype.card K : ℝ) := Real.sq_sqrt (by positivity)
  calc (affinePlane K).spectralExpansion ^ 2 / (4 * ε ^ 2)
      ≤ (1 / (Fintype.card K : ℝ)) / (4 * ε ^ 2) :=
        div_le_div_of_nonneg_right hsq (by positivity)
    _ = 1 / (4 * (Fintype.card K : ℝ) * ε ^ 2) := by ring

/-- **Concrete numerical witness (neighborhood sampler over `ZMod 101`)**: the explicit
affine-plane graph on `ZMod 101 × ZMod 101` gives a `(1 / 4, 4 / 101)`-averaging sampler. -/
theorem concrete_affinePlane_zmod101_neighborSampler :
    ∃ G : RotationMap (ZMod 101 × ZMod 101) (ZMod 101),
      G.rot = (fun p => ((p.2, p.1.1 * p.2 - p.1.2), p.1.1)) ∧
      IsAveragingSampler (neighborSampler G) (1 / 4) (4 / 101) := by
  have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  refine ⟨affinePlane (ZMod 101), rfl, ?_⟩
  have h := isAveragingSampler_affinePlane_neighborSampler (ZMod 101)
    (by norm_num : (0 : ℝ) < 1 / 4)
  refine h.mono le_rfl ?_
  simp only [ZMod.card, Nat.cast_ofNat]
  norm_num

/-- **Concrete numerical witness (expander walk over `ZMod 17`)**: `t`-step random walks on the
explicit affine-plane graph over `ZMod 17` (289 vertices, degree 17, spectral expansion `≤ 1 / 4`)
form an `(ε, 2 exp (-ε² (t + 1) / 8))`-averaging sampler and a `(1 / 2, (1 / 2) * (5 / 8)^t)`-
hitting sampler. -/
theorem concrete_affinePlane_zmod17_samplers (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : RotationMap (ZMod 17 × ZMod 17) (ZMod 17),
      G.rot = (fun p => ((p.2, p.1.1 * p.2 - p.1.2), p.1.1)) ∧
      IsAveragingSampler (expanderWalkSampler G t) ε
        (2 * Real.exp (-ε ^ 2 * (t + 1) / 8)) ∧
      IsHittingSampler (expanderWalkSampler G t) (1 / 2)
        ((1 / 2) * (5 / 8) ^ t) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  refine ⟨affinePlane (ZMod 17), rfl, ?_, ?_⟩
  · have hspec : (affinePlane (ZMod 17)).spectralExpansion ≤ 1 / 4 := by
      refine (spectralExpansion_affinePlane_le (ZMod 17)).trans ?_
      simp only [ZMod.card, Nat.cast_ofNat]
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    refine (isAveragingSampler_expanderWalkSampler (affinePlane (ZMod 17)) t hε).mono le_rfl ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have hgap : (3 / 4 : ℝ) ≤ 1 - (affinePlane (ZMod 17)).spectralExpansion := by linarith
    have hmul : 0 ≤ ε ^ 2 * ((t : ℝ) + 1) := mul_nonneg (sq_nonneg ε) (by positivity)
    have hprod := mul_le_mul_of_nonneg_right hgap hmul
    linarith
  · have hspec : (affinePlane (ZMod 17)).spectralExpansion ≤ 1 / 4 := by
      refine (spectralExpansion_affinePlane_le (ZMod 17)).trans ?_
      simp only [ZMod.card, Nat.cast_ofNat]
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    refine (isHittingSampler_expanderWalkSampler (affinePlane (ZMod 17)) t (ε := 1 / 2)
      (by norm_num) (by norm_num)).mono le_rfl ?_
    have hbase : 0 ≤ 1 - (1 - (affinePlane (ZMod 17)).spectralExpansion) * (1 / 2) := by
      linarith [(affinePlane (ZMod 17)).spectralExpansion_nonneg]
    have hle : 1 - (1 - (affinePlane (ZMod 17)).spectralExpansion) * (1 / 2) ≤ 5 / 8 := by
      linarith
    have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hle t) (by norm_num)

end RandomnessEfficientSamplers

end Cslib.Derandomization
