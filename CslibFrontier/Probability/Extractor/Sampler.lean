/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CslibFrontier Contributors
-/

module

public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extractors as averaging samplers, hitting sets, and leakage-resilient primitives

A seeded randomness extractor `ext : Input → Seed → Output` is equivalent (up to parameter loss)
to an averaging sampler, yields a hitting-set generator for dense events, and preserves security
under bounded-fiber leakage.

* **Averaging samplers** (`Cslib.Probability.IsAveragingSampler`): cycling over all seeds of a
  `(k, ε)`-extractor estimates the average of any `[0, 1]`-valued test function on `Output` to
  within any `δ > ε` on all but fewer than a `2 · 2 ^ k / |Input|` fraction of inputs
  (`Cslib.Probability.IsExtractor.toReal_toOuterMeasure_bad_sampler_lt`,
  `Cslib.Probability.IsExtractor.isAveragingSampler`). Conversely, any `(δ, ε)`-averaging sampler
  is a `(k, ε + δ · |Input| · 2 ^ (-k))`-extractor
  (`Cslib.Probability.IsAveragingSampler.isExtractor`).
* **Hitting-set generators**: for any event `B` on `Output` of density at most `α` with
  `α + ε < 1`, fewer than a `2 ^ k / |Input|` fraction of inputs land in `B` for every seed
  (`Cslib.Probability.IsExtractor.toReal_toOuterMeasure_all_mem_lt`,
  `Cslib.Probability.IsExtractor.exists_notMem_of_le_card`).
* **Leakage resilience**: a strong `(k, ε)`-extractor retains error at most `ε` conditioned on
  any observation whose fiber has cardinality at least `2 ^ k`
  (`Cslib.Probability.IsStrongExtractor.dist_uniformOfFinset_fiber_le`), and in particular under
  bounded coordinate leakage on product alphabets
  (`Cslib.Probability.IsStrongExtractor.dist_coordinate_leakage_le`).
* **General-alphabet seedless impossibility**: without a random seed, no deterministic map into
  a finite alphabet of size at least `2` extracts from `log₂ K`-sources with `2 · K ≤ |Input|`
  below statistical distance `1 / 3` (or `1 / 2` when `|Output|` is even).

## Main definitions

* `Cslib.Probability.IsAveragingSampler`: `(δ, ε)`-averaging samplers over finite types.

## Main results

* `Cslib.Probability.IsExtractor.isAveragingSampler`: every extractor is an averaging sampler.
* `Cslib.Probability.IsAveragingSampler.isExtractor`: every averaging sampler is an extractor.
* `Cslib.Probability.IsExtractor.toReal_toOuterMeasure_all_mem_lt`: hitting-set bound for
  extractors.
* `Cslib.Probability.IsStrongExtractor.dist_uniformOfFinset_fiber_le`,
  `Cslib.Probability.IsStrongExtractor.dist_coordinate_leakage_le`: leakage-resilient extraction.
* `Cslib.Probability.exists_minEntropy_map_dist_ge_third`,
  `Cslib.Probability.exists_minEntropy_map_dist_ge_half_of_even`,
  `Cslib.Probability.not_isExtractor_of_subsingleton`: general-alphabet seedless impossibility.
-/

@[expose] public section

namespace Cslib.Probability

open Cslib.Probability.PMF Finset
open scoped BigOperators

private theorem rpow_le_card_imp_le_minEntropy {α : Type*} {T : Finset α} (hT : T.Nonempty)
    {k : ℝ} (hk : (2 : ℝ) ^ k ≤ T.card) :
    k ≤ minEntropy (uniformOfFinset T hT) := by
  rw [minEntropy_uniformOfFinset]
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hlog : Real.logb 2 ((2 : ℝ) ^ k) ≤ Real.logb 2 T.card :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hk
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog

section AveragingSampler

variable {Input Seed Output : Type*}
  [Fintype Input] [Nonempty Input] [Fintype Seed] [Nonempty Seed]
  [Fintype Output] [Nonempty Output]

/-- A **`(δ, ε)`-averaging sampler**: for every `[0, 1]`-valued test function `f` on `Output`,
the uniform average `𝔼 s, f (S x s)` lies within `ε` of the global mean `𝔼 z, f z` on all but at
most a `δ` fraction of inputs `x`. -/
def IsAveragingSampler (S : Input → Seed → Output) (δ ε : ℝ) : Prop :=
  ∀ f : Output → ℝ, (∀ z, f z ∈ Set.Icc 0 1) →
    ((uniformOfFintype Input).toOuterMeasure
      {x | ε ≤ |𝔼 s : Seed, f (S x s) - 𝔼 z : Output, f z|}).toReal ≤ δ

omit [Nonempty Seed] [Nonempty Output] in
/-- An averaging sampler remains valid when relaxing either its failure probability `δ` or its
accuracy tolerance `ε`. -/
theorem IsAveragingSampler.mono {S : Input → Seed → Output} {δ δ' ε ε' : ℝ}
    (h : IsAveragingSampler S δ ε) (hδ : δ ≤ δ') (hε : ε ≤ ε') :
    IsAveragingSampler S δ' ε' := fun f hf =>
  (toOuterMeasure_toReal_mono (uniformOfFintype Input) fun _ hx =>
    hε.trans hx).trans ((h f hf).trans hδ)

omit [Nonempty Input] [Nonempty Output] in
private theorem sum_bind_uniformSeed_mul (p : _root_.PMF Input) (S : Input → Seed → Output)
    (f : Output → ℝ) :
    ∑ z : Output,
        ((p.bind fun x => (uniformOfFintype Seed).map (S x)) z).toReal * f z =
      ∑ x : Input, (p x).toReal * 𝔼 s : Seed, f (S x s) := by
  rw [sum_bind_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_map_mul, sum_uniformOfFintype_toReal_mul]

omit [Nonempty Input] in
private theorem abs_expect_seed_sub_expect_le_dist (p : _root_.PMF Input)
    (S : Input → Seed → Output) {f : Output → ℝ} (hf : ∀ z, f z ∈ Set.Icc 0 1) :
    |∑ x : Input, (p x).toReal * (𝔼 s : Seed, f (S x s) - 𝔼 z : Output, f z)| ≤
      dist (p.bind fun x => (uniformOfFintype Seed).map (S x))
        (uniformOfFintype Output) := by
  let out := p.bind fun x => (uniformOfFintype Seed).map (S x)
  let unif := uniformOfFintype Output
  let score : Output → ℝ := fun z => f z - 1 / 2
  have hscore : ∀ z, |score z| ≤ 1 / 2 := fun z => by
    have hz := hf z
    rw [Set.mem_Icc] at hz
    dsimp only [score]
    rw [abs_le]
    constructor <;> linarith
  have hsum_out : ∑ z, (out z).toReal * score z =
      (∑ x : Input, (p x).toReal * 𝔼 s : Seed, f (S x s)) - 1 / 2 := by
    simp only [score, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
      sum_bind_uniformSeed_mul, out]
  have hsum_unif : ∑ z, (unif z).toReal * score z = (𝔼 z : Output, f z) - 1 / 2 := by
    simp only [score, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
      sum_uniformOfFintype_toReal_mul, unif]
  have hdiff : ∑ x : Input, (p x).toReal * (𝔼 s : Seed, f (S x s) - 𝔼 z : Output, f z) =
      (∑ z, (out z).toReal * score z) - ∑ z, (unif z).toReal * score z := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
      hsum_out, hsum_unif]
    ring
  rw [hdiff]
  have hbound := abs_sum_mul_sub_le out unif score hscore
  linarith

/-- **Extractor-to-sampler tail bound**: cycling over all seeds of a `(k, ε)`-extractor
approximates the mean of any `[0, 1]`-valued test function within any `δ > ε` on all but fewer
than `2 · 2 ^ k` inputs. -/
theorem IsExtractor.toReal_toOuterMeasure_bad_sampler_lt
    {ext : Input → Seed → Output} {k ε δ : ℝ} (hExt : IsExtractor ext k ε) (hδ : ε < δ)
    (f : Output → ℝ) (hf : ∀ z, f z ∈ Set.Icc 0 1) :
    ((uniformOfFintype Input).toOuterMeasure
      {x | δ ≤ |𝔼 s : Seed, f (ext x s) - 𝔼 z : Output, f z|}).toReal <
      2 * (2 : ℝ) ^ k / Fintype.card Input := by
  classical
  let avg : Input → ℝ := fun x => 𝔼 s : Seed, f (ext x s)
  let μ : ℝ := 𝔼 z : Output, f z
  let Bad := Finset.univ.filter fun x : Input => δ ≤ |avg x - μ|
  let BadHi := Finset.univ.filter fun x : Input => μ + δ ≤ avg x
  let BadLo := Finset.univ.filter fun x : Input => avg x ≤ μ - δ
  have hSub : Bad ⊆ BadHi ∪ BadLo := fun x hx => by
    simp only [Bad, BadHi, BadLo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    rcases le_abs.mp hx with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hHi_lt : (BadHi.card : ℝ) < (2 : ℝ) ^ k := by
    by_contra! hge
    have hne : BadHi.Nonempty :=
      Finset.card_pos.mp (Nat.cast_pos.mp ((Real.rpow_pos_of_pos two_pos k).trans_le hge))
    let p := uniformOfFinset BadHi hne
    have hp : k ≤ minEntropy p := rpow_le_card_imp_le_minEntropy hne hge
    have hdist := hExt p hp
    have habs := abs_expect_seed_sub_expect_le_dist p ext hf
    have hlower : δ ≤ ∑ x : Input, (p x).toReal * (avg x - μ) := by
      calc δ = ∑ x : Input, (p x).toReal * δ := by rw [← Finset.sum_mul, sum_toReal, one_mul]
        _ ≤ ∑ x : Input, (p x).toReal * (avg x - μ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hx : x ∈ BadHi
            · have hmem : μ + δ ≤ avg x := (Finset.mem_filter.mp hx).2
              exact mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
            · have h0 : (p x).toReal = 0 := by simp [p, uniformOfFinset_apply, hx]
              simp [h0]
    have hle : δ ≤ |∑ x : Input, (p x).toReal * (avg x - μ)| :=
      hlower.trans (le_abs_self _)
    linarith
  have hLo_lt : (BadLo.card : ℝ) < (2 : ℝ) ^ k := by
    by_contra! hge
    have hne : BadLo.Nonempty :=
      Finset.card_pos.mp (Nat.cast_pos.mp ((Real.rpow_pos_of_pos two_pos k).trans_le hge))
    let p := uniformOfFinset BadLo hne
    have hp : k ≤ minEntropy p := rpow_le_card_imp_le_minEntropy hne hge
    have hdist := hExt p hp
    have habs := abs_expect_seed_sub_expect_le_dist p ext hf
    have hupper : ∑ x : Input, (p x).toReal * (avg x - μ) ≤ -δ := by
      calc ∑ x : Input, (p x).toReal * (avg x - μ)
          ≤ ∑ x : Input, (p x).toReal * (-δ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hx : x ∈ BadLo
            · have hmem : avg x ≤ μ - δ := (Finset.mem_filter.mp hx).2
              exact mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
            · have h0 : (p x).toReal = 0 := by simp [p, uniformOfFinset_apply, hx]
              simp [h0]
        _ = -δ := by rw [← Finset.sum_mul, sum_toReal, one_mul]
    have hle : δ ≤ |∑ x : Input, (p x).toReal * (avg x - μ)| :=
      (by linarith : δ ≤ -(∑ x : Input, (p x).toReal * (avg x - μ))).trans (neg_le_abs _)
    linarith
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have hcard_le : (Bad.card : ℝ) ≤ (BadHi.card : ℝ) + (BadLo.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hSub).trans (Finset.card_union_le BadHi BadLo)
  have hcard_lt : (Bad.card : ℝ) < 2 * (2 : ℝ) ^ k := by linarith
  have hIn : (0 : ℝ) < Fintype.card Input := by exact_mod_cast Fintype.card_pos
  have hEq : (Finset.univ.filter (· ∈ {x : Input | δ ≤ |avg x - μ|})).card = Bad.card := rfl
  change ((Finset.univ.filter (· ∈ {x : Input | δ ≤ |avg x - μ|})).card : ℝ) /
      Fintype.card Input < 2 * (2 : ℝ) ^ k / Fintype.card Input
  rw [hEq]
  exact div_lt_div_of_pos_right hcard_lt hIn

/-- **Extractors are averaging samplers**: every `(k, ε)`-extractor is a
`(2 · 2 ^ k / |Input|, δ)`-averaging sampler for every `δ > ε`. -/
theorem IsExtractor.isAveragingSampler
    {ext : Input → Seed → Output} {k ε δ : ℝ} (hExt : IsExtractor ext k ε) (hδ : ε < δ) :
    IsAveragingSampler ext (2 * (2 : ℝ) ^ k / Fintype.card Input) δ := fun f hf =>
  (hExt.toReal_toOuterMeasure_bad_sampler_lt hδ f hf).le

/-- **Averaging samplers are extractors**: every `(δ, ε)`-averaging sampler with `0 ≤ ε` is a
`(k, ε + δ · |Input| · 2 ^ (-k))`-extractor for every min-entropy threshold `k`. -/
theorem IsAveragingSampler.isExtractor
    {S : Input → Seed → Output} {δ ε : ℝ} (hS : IsAveragingSampler S δ ε) (hε : 0 ≤ ε)
    (k : ℝ) :
    IsExtractor S k (ε + δ * Fintype.card Input * (2 : ℝ) ^ (-k)) := by
  classical
  intro p hp
  let out := p.bind fun x => (uniformOfFintype Seed).map (S x)
  let unif := uniformOfFintype Output
  let E : Finset Output := Finset.univ.filter fun z => (unif z).toReal < (out z).toReal
  let f : Output → ℝ := fun z => if z ∈ E then 1 else 0
  have hf : ∀ z, f z ∈ Set.Icc 0 1 := fun z => by
    by_cases hz : z ∈ E <;> simp [f, hz]
  have hdist_eq : dist out unif =
      ∑ x : Input, (p x).toReal * (𝔼 s : Seed, f (S x s) - 𝔼 z : Output, f z) := by
    rw [dist_eq_sum_filter_lt out unif]
    have h1 : ∑ z ∈ E, (out z).toReal = ∑ z : Output, (out z).toReal * f z := by
      simp only [f, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : ∑ z ∈ E, (unif z).toReal = ∑ z : Output, (unif z).toReal * f z := by
      simp only [f, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_sub_distrib, h1, h2, sum_bind_uniformSeed_mul, sum_uniformOfFintype_toReal_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
  let Bad : Finset Input :=
    Finset.univ.filter fun x => ε ≤ |𝔼 s : Seed, f (S x s) - 𝔼 z : Output, f z|
  have hBad_card : (Bad.card : ℝ) ≤ Fintype.card Input * δ := by
    have h := card_filter_univ_le_of_toOuterMeasure_uniformOfFintype_le
      (fun x => ε ≤ |𝔼 s : Seed, f (S x s) - 𝔼 z : Output, f z|) (hS f hf)
    simpa [Bad] using h
  have havg_bound : ∀ x : Input, |𝔼 s : Seed, f (S x s) - 𝔼 z : Output, f z| ≤ 1 := fun x => by
    have h_seed : 0 ≤ 𝔼 s : Seed, f (S x s) ∧ 𝔼 s : Seed, f (S x s) ≤ 1 := by
      rw [Fintype.expect_eq_sum_div_card]
      have hcard : (0 : ℝ) < Fintype.card Seed := by exact_mod_cast Fintype.card_pos
      refine ⟨div_nonneg (Finset.sum_nonneg fun s _ => (hf (S x s)).1) hcard.le, ?_⟩
      rw [div_le_one hcard]
      calc ∑ s : Seed, f (S x s) ≤ ∑ _ : Seed, (1 : ℝ) :=
            Finset.sum_le_sum fun s _ => (hf (S x s)).2
        _ = Fintype.card Seed := by simp
    have h_out : 0 ≤ 𝔼 z : Output, f z ∧ 𝔼 z : Output, f z ≤ 1 := by
      rw [Fintype.expect_eq_sum_div_card]
      have hcard : (0 : ℝ) < Fintype.card Output := by exact_mod_cast Fintype.card_pos
      refine ⟨div_nonneg (Finset.sum_nonneg fun z _ => (hf z).1) hcard.le, ?_⟩
      rw [div_le_one hcard]
      calc ∑ z : Output, f z ≤ ∑ _ : Output, (1 : ℝ) :=
            Finset.sum_le_sum fun z _ => (hf z).2
        _ = Fintype.card Output := by simp
    rw [abs_le]
    constructor <;> linarith
  have hp_le : ∀ x : Input, (p x).toReal ≤ (2 : ℝ) ^ (-k) := (le_minEntropy_iff p).mp hp
  calc dist out unif
      = ∑ x : Input, (p x).toReal * (𝔼 s : Seed, f (S x s) - 𝔼 z : Output, f z) := hdist_eq
    _ ≤ ∑ x : Input, (p x).toReal * |𝔼 s : Seed, f (S x s) - 𝔼 z : Output, f z| := by
        refine Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (le_abs_self _) ENNReal.toReal_nonneg
    _ = (∑ x ∈ Bad, (p x).toReal * |𝔼 s : Seed, f (S x s) - 𝔼 z : Output, f z|) +
          (∑ x ∈ Badᶜ, (p x).toReal * |𝔼 s : Seed, f (S x s) - 𝔼 z : Output, f z|) :=
        (Finset.sum_add_sum_compl Bad _).symm
    _ ≤ (∑ _x ∈ Bad, (2 : ℝ) ^ (-k)) + (∑ x ∈ Badᶜ, (p x).toReal * ε) := by
        refine add_le_add (Finset.sum_le_sum fun x _ => ?_) (Finset.sum_le_sum fun x hx => ?_)
        · calc (p x).toReal * |𝔼 s : Seed, f (S x s) - 𝔼 z : Output, f z|
              ≤ (p x).toReal * 1 := mul_le_mul_of_nonneg_left (havg_bound x) ENNReal.toReal_nonneg
            _ = (p x).toReal := mul_one _
            _ ≤ (2 : ℝ) ^ (-k) := hp_le x
        · have hnot : ¬ε ≤ |𝔼 s : Seed, f (S x s) - 𝔼 z : Output, f z| := by
            simpa [Bad] using hx
          exact mul_le_mul_of_nonneg_left (le_of_not_ge hnot) ENNReal.toReal_nonneg
    _ ≤ (Bad.card : ℝ) * (2 : ℝ) ^ (-k) + (∑ x : Input, (p x).toReal) * ε := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hε)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => ENNReal.toReal_nonneg
    _ ≤ (Fintype.card Input * δ) * (2 : ℝ) ^ (-k) + 1 * ε := by
        rw [sum_toReal]
        gcongr
    _ = ε + δ * Fintype.card Input * (2 : ℝ) ^ (-k) := by ring

/-- Logarithmic-entropy parameterization of `IsAveragingSampler.isExtractor`: for any `η > 0`
and `δ > 0`, a `(δ, ε)`-averaging sampler with `0 ≤ ε` is a `(k, ε + η)`-extractor whenever
`log₂ (δ · |Input| / η) ≤ k`. -/
theorem IsAveragingSampler.isExtractor_of_logb
    {S : Input → Seed → Output} {δ ε η k : ℝ} (hS : IsAveragingSampler S δ ε) (hε : 0 ≤ ε)
    (hδ : 0 < δ) (hη : 0 < η)
    (hk : Real.logb 2 (δ * Fintype.card Input / η) ≤ k) :
    IsExtractor S k (ε + η) := by
  have hIn : (0 : ℝ) < Fintype.card Input := by exact_mod_cast Fintype.card_pos
  have hpow : (2 : ℝ) ^ (-k) ≤ η / (δ * Fintype.card Input) := by
    calc (2 : ℝ) ^ (-k)
        ≤ (2 : ℝ) ^ (-Real.logb 2 (δ * Fintype.card Input / η)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hk)
      _ = (δ * Fintype.card Input / η)⁻¹ := by
          rw [Real.rpow_neg (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      _ = η / (δ * Fintype.card Input) := by rw [inv_div]
  have hle : δ * Fintype.card Input * (2 : ℝ) ^ (-k) ≤ η := by
    calc δ * Fintype.card Input * (2 : ℝ) ^ (-k)
        ≤ δ * Fintype.card Input * (η / (δ * Fintype.card Input)) := by gcongr
      _ = η := by field_simp
  exact (hS.isExtractor hε k).mono le_rfl (by linarith)

end AveragingSampler

section HittingSet

variable {Input Seed Output : Type*}
  [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]

/-- **Extractors as hitting-set generators**: if `ext` is a `(k, ε)`-extractor and `B ⊆ Output`
has uniform probability at most `α` with `α + ε < 1`, then fewer than a `2 ^ k / |Input|`
fraction of inputs `x` map every seed into `B`. -/
theorem IsExtractor.toReal_toOuterMeasure_all_mem_lt
    [Fintype Input] [Nonempty Input]
    {ext : Input → Seed → Output} {k ε α : ℝ} (hExt : IsExtractor ext k ε)
    (B : Set Output)
    (hB : ((uniformOfFintype Output).toOuterMeasure B).toReal ≤ α)
    (hgap : α + ε < 1) :
    ((uniformOfFintype Input).toOuterMeasure
      {x | ∀ s : Seed, ext x s ∈ B}).toReal < (2 : ℝ) ^ k / Fintype.card Input := by
  classical
  let Bad := Finset.univ.filter fun x : Input => ∀ s : Seed, ext x s ∈ B
  rw [toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr Fintype.card_pos)
  by_contra! hcard
  have hBad : Bad.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp ((Real.rpow_pos_of_pos two_pos k).trans_le hcard))
  let p := uniformOfFinset Bad hBad
  have hp : k ≤ minEntropy p := rpow_le_card_imp_le_minEntropy hBad hcard
  have hstat := hExt p hp
  let ν := p.bind fun x => (uniformOfFintype Seed).map (ext x)
  have habs := abs_toOuterMeasure_toReal_sub_le_dist ν (uniformOfFintype Output) B
  have hνB : (ν.toOuterMeasure B).toReal = 1 := by
    have hzero : ∀ z ∈ Bᶜ, ν z = 0 := by
      intro z hz
      simp only [ν, _root_.PMF.bind_apply, _root_.PMF.map_apply, tsum_eq_zero_iff]
      intro x
      by_cases hx : x ∈ Bad
      · have hExtB : ∀ s : Seed, ext x s ∈ B := (Finset.mem_filter.mp hx).2
        rw [mul_eq_zero]
        right
        rw [tsum_eq_zero_iff]
        intro s
        split_ifs with h
        · exact False.elim (hz (h ▸ hExtB s))
        · rfl
      · have hpx : p x = 0 := by simp [p, uniformOfFinset_apply, hx]
        simp [hpx]
    have hcompl : (ν.toOuterMeasure Bᶜ).toReal = 0 := by
      rw [toOuterMeasure_apply_toReal]
      exact Finset.sum_eq_zero fun z _ => by
        split_ifs with hz
        · simp [hzero z hz]
        · rfl
    linarith [toOuterMeasure_toReal_add_compl ν B]
  linarith [le_abs_self ((ν.toOuterMeasure B).toReal -
    ((uniformOfFintype Output).toOuterMeasure B).toReal)]

/-- Every subset `T ⊆ Input` of size at least `2 ^ k` contains an input `x` and a seed `s`
escaping any event `B ⊆ Output` of uniform probability less than `1 - ε`. -/
theorem IsExtractor.exists_notMem_of_le_card
    [Finite Input]
    {ext : Input → Seed → Output} {k ε : ℝ} (hExt : IsExtractor ext k ε)
    {T : Finset Input} (hT : (2 : ℝ) ^ k ≤ T.card) (B : Set Output)
    (hB : ((uniformOfFintype Output).toOuterMeasure B).toReal + ε < 1) :
    ∃ x ∈ T, ∃ s : Seed, ext x s ∉ B := by
  classical
  let := Fintype.ofFinite Input
  have hT_ne : T.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp ((Real.rpow_pos_of_pos two_pos k).trans_le hT))
  have : Nonempty Input := ⟨hT_ne.choose⟩
  by_contra! hAll
  let Bad := Finset.univ.filter fun x : Input => ∀ s : Seed, ext x s ∈ B
  have hsub : T ⊆ Bad := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hAll x hx⟩
  have hlt := hExt.toReal_toOuterMeasure_all_mem_lt B le_rfl hB
  rw [toOuterMeasure_uniformOfFintype_toReal] at hlt
  have hIn : (0 : ℝ) < Fintype.card Input := by exact_mod_cast Fintype.card_pos
  have hBad_lt : (Bad.card : ℝ) < (2 : ℝ) ^ k := by
    have := (div_lt_div_iff_of_pos_right hIn).mp hlt
    simpa [Bad] using this
  have hT_le : (T.card : ℝ) ≤ Bad.card := by exact_mod_cast Finset.card_le_card hsub
  linarith

end HittingSet

section LeakageResilience

variable {Input Seed Output View : Type*}
  [Fintype Input] [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]

/-- **Fiber-based leakage-resilient extraction**: if `ext` is a strong `(k, ε)`-extractor and an
adversary observes `leak x = v` whose fiber `F` has size at least `2 ^ k`, then conditioned on
`v`, `(seed, ext x seed)` remains within statistical distance `ε` of uniform. -/
theorem IsStrongExtractor.dist_uniformOfFinset_fiber_le
    [DecidableEq View] {ext : Input → Seed → Output} {k ε : ℝ}
    (hExt : IsStrongExtractor ext k ε) (leak : Input → View) (v : View)
    (hF : (Finset.univ.filter fun x => leak x = v).Nonempty)
    (hfiber : (2 : ℝ) ^ k ≤ ((Finset.univ.filter fun x => leak x = v).card : ℝ)) :
    dist ((uniformOfFinset (Finset.univ.filter fun x => leak x = v) hF).bind
        fun x => (uniformOfFintype Seed).map fun s => (s, ext x s))
      (uniformOfFintype (Seed × Output)) ≤ ε :=
  hExt _ (rpow_le_card_imp_le_minEntropy hF hfiber)

/-- Observing at most `L` out of `N` coordinates of a word over a nonempty finite alphabet `Alph`
leaves every fiber of cardinality at least `|Alph| ^ (N - L)`. -/
theorem card_filter_restrict_ge_card_pow {N L : ℕ} {Alph : Type*} [Fintype Alph] [Nonempty Alph]
    (I : Finset (Fin N)) (hI : I.card ≤ L) (v : I → Alph)
    [DecidablePred (fun x : Fin N → Alph => (fun i : I => x i) = v)] :
    (Fintype.card Alph) ^ (N - L) ≤
      (Finset.univ.filter fun x : Fin N → Alph => (fun i : I => x i) = v).card := by
  have hcard :
      (Finset.univ.filter fun x : Fin N → Alph => (fun i : I => x i) = v).card =
        Fintype.card ({i : Fin N // i ∉ I} → Alph) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨x, _⟩ i => x i.1
        invFun := fun w => ⟨fun i => if hi : i ∈ I then v ⟨i, hi⟩ else w ⟨i, hi⟩, by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          ext i
          simp [i.2]⟩
        left_inv := fun ⟨x, hx⟩ => by
          ext i
          by_cases hi : i ∈ I
          · simp only [hi, ↓reduceDIte]
            exact (congr_fun (Finset.mem_filter.mp hx).2 ⟨i, hi⟩).symm
          · simp [hi]
        right_inv := fun w => by
          ext ⟨i, hi⟩
          simp [hi] }
  rw [hcard, Fintype.card_fun]
  have hsub : Fintype.card {i : Fin N // i ∉ I} = N - I.card := by
    rw [Fintype.card_subtype, Finset.filter_not, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
    simp
  rw [hsub]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

/-- **Coordinate leakage resilience**: if `ext` is a strong `(k, ε)`-extractor on `N`-symbol
words over `Alph` and `k ≤ (N - L) · log₂ |Alph|`, then revealing any `L` or fewer coordinates
keeps `(seed, ext x seed)` within statistical distance `ε` of uniform conditioned on the leak. -/
theorem IsStrongExtractor.dist_coordinate_leakage_le
    {N L : ℕ} {Alph : Type*} [Fintype Alph] [Nonempty Alph] [DecidableEq Alph]
    {ext : (Fin N → Alph) → Seed → Output} {k ε : ℝ}
    (hExt : IsStrongExtractor ext k ε) (I : Finset (Fin N)) (hI : I.card ≤ L) (v : I → Alph)
    (hk : k ≤ ((N - L : ℕ) : ℝ) * Real.logb 2 (Fintype.card Alph)) :
    let F := Finset.univ.filter fun x : Fin N → Alph => (fun i : I => x i) = v
    ∃ hF : F.Nonempty,
      dist ((uniformOfFinset F hF).bind
          fun x => (uniformOfFintype Seed).map fun s => (s, ext x s))
        (uniformOfFintype (Seed × Output)) ≤ ε := by
  classical
  let F := Finset.univ.filter fun x : Fin N → Alph => (fun i : I => x i) = v
  have hpow : (Fintype.card Alph) ^ (N - L) ≤ F.card :=
    card_filter_restrict_ge_card_pow I hI v
  have hF_pos : 0 < F.card :=
    lt_of_lt_of_le (pow_pos Fintype.card_pos (N - L)) hpow
  have hF : F.Nonempty := Finset.card_pos.mp hF_pos
  refine ⟨hF, hExt.dist_uniformOfFinset_fiber_le (fun x (i : I) => x i) v hF ?_⟩
  have hA : (0 : ℝ) < Fintype.card Alph := by exact_mod_cast Fintype.card_pos
  have hpow_real : (2 : ℝ) ^ k ≤ (Fintype.card Alph : ℝ) ^ (N - L) := by
    calc (2 : ℝ) ^ k
        ≤ (2 : ℝ) ^ (((N - L : ℕ) : ℝ) * Real.logb 2 (Fintype.card Alph)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
      _ = ((2 : ℝ) ^ Real.logb 2 (Fintype.card Alph)) ^ (N - L) := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ = (Fintype.card Alph : ℝ) ^ (N - L) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hA]
  exact hpow_real.trans (by exact_mod_cast hpow)

end LeakageResilience

section SeedlessImpossibility

variable {Input Seed Output : Type*} [Fintype Input] [Fintype Output]

open Classical in
private theorem exists_half_pullback_ge {K : ℕ} (hcard : 2 * K ≤ Fintype.card Input)
    (f : Input → Output) :
    ∃ B : Finset Output, B.card = Fintype.card Output / 2 ∧
      (K ≤ (Finset.univ.filter fun x => f x ∈ B).card ∨
        K ≤ (Finset.univ.filter fun x => f x ∉ B).card) := by
  obtain ⟨B, -, hB⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset Output))
      (Nat.div_le_self (Fintype.card Output) 2)
  refine ⟨B, hB, ?_⟩
  have hsum : (Finset.univ.filter fun x => f x ∈ B).card +
      (Finset.univ.filter fun x => f x ∉ B).card = Fintype.card Input := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_univ]
    · congr 1
      ext x
      simp [Classical.em]
    · rw [Finset.disjoint_left]
      simp
  omega

/-- **General-alphabet seedless impossibility**: for any deterministic map `f : Input → Output`
with `|Output| ≥ 2` and any `1 ≤ K` with `2 · K ≤ |Input|`, there exists a flat source `μ` of
min-entropy at least `log₂ K` whose image `μ.map f` is at statistical distance at least `1 / 3`
from uniform. -/
theorem exists_minEntropy_map_dist_ge_third {K : ℕ} (hK : 1 ≤ K)
    (hcard : 2 * K ≤ Fintype.card Input) (hOut : 2 ≤ Fintype.card Output)
    (f : Input → Output) :
    ∃ μ : _root_.PMF Input, Real.logb 2 K ≤ minEntropy μ ∧
      1 / 3 ≤ dist (μ.map f)
        (@uniformOfFintype Output _ (Fintype.card_pos_iff.mp (by omega))) := by
  classical
  have : Nonempty Output := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨B, hB_card, hB_pull⟩ := exists_half_pullback_ge hcard f
  have h_unif_B : ((uniformOfFintype Output).toOuterMeasure (↑B : Set Output)).toReal =
      ((Fintype.card Output / 2 : ℕ) : ℝ) / Fintype.card Output := by
    rw [toOuterMeasure_uniformOfFintype_toReal]
    simp [hB_card]
  have hn_pos : (0 : ℝ) < Fintype.card Output := by
    exact_mod_cast (by omega : 0 < Fintype.card Output)
  have h_half_ge : (1 / 3 : ℝ) ≤ ((Fintype.card Output / 2 : ℕ) : ℝ) / Fintype.card Output := by
    rw [div_le_div_iff₀ (by norm_num) hn_pos]
    have h_nat : Fintype.card Output ≤ 3 * (Fintype.card Output / 2) := by omega
    have h_real : (Fintype.card Output : ℝ) ≤ 3 * ((Fintype.card Output / 2 : ℕ) : ℝ) := by
      exact_mod_cast h_nat
    linarith
  have h_half_le : ((Fintype.card Output / 2 : ℕ) : ℝ) / Fintype.card Output ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have h_nat : 2 * (Fintype.card Output / 2) ≤ Fintype.card Output := by omega
    have h_real : 2 * ((Fintype.card Output / 2 : ℕ) : ℝ) ≤ Fintype.card Output := by
      exact_mod_cast h_nat
    linarith
  have hK_pow : (2 : ℝ) ^ Real.logb 2 K = K :=
    Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hK)
  rcases hB_pull with h_in | h_out
  · set S := Finset.univ.filter fun x : Input => f x ∈ B
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨uniformOfFinset S hS,
      rpow_le_card_imp_le_minEntropy hS (by rw [hK_pow]; exact_mod_cast h_in), ?_⟩
    have h_prob_map :
        (((uniformOfFinset S hS).map f).toOuterMeasure (↑B : Set Output)).toReal = 1 := by
      rw [← toOuterMeasure_toReal_add_compl ((uniformOfFinset S hS).map f) (↑B : Set Output)]
      have h0 :
          (((uniformOfFinset S hS).map f).toOuterMeasure (↑B : Set Output)ᶜ).toReal = 0 := by
        rw [toOuterMeasure_apply_toReal]
        apply Finset.sum_eq_zero
        intro y _
        split_ifs with hy
        · simp only [Set.mem_compl_iff, Finset.mem_coe] at hy
          rw [map_apply_toReal]
          apply Finset.sum_eq_zero
          intro x _
          split_ifs with hfx
          · have hfx' : x ∉ S := fun hxS => hy (hfx ▸ (Finset.mem_filter.mp hxS).2)
            simp [uniformOfFinset_apply, hfx']
          · rfl
        · rfl
      linarith
    have h_abs := abs_toOuterMeasure_toReal_sub_le_dist
      ((uniformOfFinset S hS).map f) (uniformOfFintype Output) (↑B : Set Output)
    rw [h_prob_map, h_unif_B] at h_abs
    linarith [le_abs_self (1 - ((Fintype.card Output / 2 : ℕ) : ℝ) / Fintype.card Output)]
  · set S := Finset.univ.filter fun x : Input => f x ∉ B
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨uniformOfFinset S hS,
      rpow_le_card_imp_le_minEntropy hS (by rw [hK_pow]; exact_mod_cast h_out), ?_⟩
    have h_prob_map :
        (((uniformOfFinset S hS).map f).toOuterMeasure (↑B : Set Output)).toReal = 0 := by
      rw [toOuterMeasure_apply_toReal]
      apply Finset.sum_eq_zero
      intro y _
      split_ifs with hy
      · simp only [Finset.mem_coe] at hy
        rw [map_apply_toReal]
        apply Finset.sum_eq_zero
        intro x _
        split_ifs with hfx
        · have hfx' : x ∉ S := fun hxS => (Finset.mem_filter.mp hxS).2 (hfx ▸ hy)
          simp [uniformOfFinset_apply, hfx']
        · rfl
      · rfl
    have h_abs := abs_toOuterMeasure_toReal_sub_le_dist
      ((uniformOfFinset S hS).map f) (uniformOfFintype Output) (↑B : Set Output)
    rw [h_prob_map, h_unif_B, zero_sub, abs_neg] at h_abs
    linarith [le_abs_self (((Fintype.card Output / 2 : ℕ) : ℝ) / Fintype.card Output)]

/-- **Seedless impossibility for even output alphabets**: when `|Output|` is even and at least
`2`, any deterministic map fails to extract from some `log₂ K`-source by statistical distance
at least `1 / 2`. -/
theorem exists_minEntropy_map_dist_ge_half_of_even {K : ℕ} (hK : 1 ≤ K)
    (hcard : 2 * K ≤ Fintype.card Input) (hOut : 2 ≤ Fintype.card Output)
    (hEven : Even (Fintype.card Output)) (f : Input → Output) :
    ∃ μ : _root_.PMF Input, Real.logb 2 K ≤ minEntropy μ ∧
      1 / 2 ≤ dist (μ.map f)
        (@uniformOfFintype Output _ (Fintype.card_pos_iff.mp (by omega))) := by
  classical
  have : Nonempty Output := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨B, hB_card, hB_pull⟩ := exists_half_pullback_ge hcard f
  have h_even_div : Fintype.card Output / 2 + Fintype.card Output / 2 = Fintype.card Output := by
    obtain ⟨m, hm⟩ := hEven
    omega
  have ⟨E, S, hE_card, hS_card, hSE⟩ :
      ∃ (E : Finset Output) (S : Finset Input),
        E.card = Fintype.card Output / 2 ∧ K ≤ S.card ∧ ∀ x ∈ S, f x ∈ E := by
    rcases hB_pull with h | h
    · refine ⟨B, Finset.univ.filter (fun x => f x ∈ B), hB_card, h, fun x hx => ?_⟩
      exact (Finset.mem_filter.mp hx).2
    · refine ⟨Finset.univ \ B, Finset.univ.filter (fun x => f x ∉ B), ?_, h, fun x hx => ?_⟩
      · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hB_card]
        omega
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hK_pow : (2 : ℝ) ^ Real.logb 2 K = K :=
    Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hK)
  refine ⟨uniformOfFinset S hS,
    rpow_le_card_imp_le_minEntropy hS (by rw [hK_pow]; exact_mod_cast hS_card), ?_⟩
  have h_map_prob :
      (((uniformOfFinset S hS).map f).toOuterMeasure (↑E : Set Output)).toReal = 1 := by
    rw [← toOuterMeasure_toReal_add_compl ((uniformOfFinset S hS).map f) (↑E : Set Output)]
    have h0 :
        (((uniformOfFinset S hS).map f).toOuterMeasure (↑E : Set Output)ᶜ).toReal = 0 := by
      rw [toOuterMeasure_apply_toReal]
      apply Finset.sum_eq_zero
      intro y _
      split_ifs with hy
      · simp only [Set.mem_compl_iff, Finset.mem_coe] at hy
        rw [map_apply_toReal]
        apply Finset.sum_eq_zero
        intro x _
        split_ifs with hfx
        · have hfx' : x ∉ S := fun hxS => hy (hfx ▸ hSE x hxS)
          simp [uniformOfFinset_apply, hfx']
        · rfl
      · rfl
    linarith
  have h_unif_prob : ((uniformOfFintype Output).toOuterMeasure (↑E : Set Output)).toReal =
      1 / 2 := by
    rw [toOuterMeasure_uniformOfFintype_toReal]
    simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter, hE_card]
    have h_cast : (Fintype.card Output : ℝ) = 2 * ((Fintype.card Output / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Fintype.card Output = 2 * (Fintype.card Output / 2))
    have h_pos : (0 : ℝ) < Fintype.card Output := by
      exact_mod_cast (by omega : 0 < Fintype.card Output)
    rw [h_cast]
    have h_half_pos : ((Fintype.card Output / 2 : ℕ) : ℝ) ≠ 0 := by linarith
    field_simp
  have h_abs := abs_toOuterMeasure_toReal_sub_le_dist
    ((uniformOfFinset S hS).map f) (uniformOfFintype Output) (↑E : Set Output)
  rw [h_map_prob, h_unif_prob] at h_abs
  linarith [show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num]

/-- With a singleton seed, no map into a finite alphabet of size at least `2` is a
`(log₂ K, ε)`-extractor for `ε < 1 / 3` whenever `2 · K ≤ |Input|`. -/
theorem not_isExtractor_of_subsingleton [Fintype Seed] [Nonempty Seed] [Subsingleton Seed]
    [Nonempty Output] {K : ℕ} (hK : 1 ≤ K) (hcard : 2 * K ≤ Fintype.card Input)
    (hOut : 2 ≤ Fintype.card Output) (ext : Input → Seed → Output) {ε : ℝ} (hε : ε < 1 / 3) :
    ¬ IsExtractor ext (Real.logb 2 K) ε := by
  intro h
  obtain ⟨s₀⟩ := (inferInstance : Nonempty Seed)
  obtain ⟨μ, hμ, hdist⟩ := exists_minEntropy_map_dist_ge_third hK hcard hOut (fun x => ext x s₀)
  have hseed : uniformOfFintype Seed = _root_.PMF.pure s₀ := by
    ext s
    rw [uniformOfFintype_apply, _root_.PMF.pure_apply,
      Fintype.card_eq_one_iff.mpr ⟨s₀, fun y => Subsingleton.elim y s₀⟩]
    simp [Subsingleton.elim s s₀]
  have hupper := h μ hμ
  rw [hseed] at hupper
  simp only [_root_.PMF.map, _root_.PMF.pure_bind, Function.comp_def] at hupper hdist
  linarith

/-- With a singleton seed and an even-size output alphabet of size at least `2`, no map is a
`(log₂ K, ε)`-extractor for `ε < 1 / 2` whenever `2 · K ≤ |Input|`. -/
theorem not_isExtractor_even_of_subsingleton [Fintype Seed] [Nonempty Seed] [Subsingleton Seed]
    [Nonempty Output] {K : ℕ} (hK : 1 ≤ K) (hcard : 2 * K ≤ Fintype.card Input)
    (hOut : 2 ≤ Fintype.card Output) (hEven : Even (Fintype.card Output))
    (ext : Input → Seed → Output) {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ IsExtractor ext (Real.logb 2 K) ε := by
  intro h
  obtain ⟨s₀⟩ := (inferInstance : Nonempty Seed)
  obtain ⟨μ, hμ, hdist⟩ :=
    exists_minEntropy_map_dist_ge_half_of_even hK hcard hOut hEven (fun x => ext x s₀)
  have hseed : uniformOfFintype Seed = _root_.PMF.pure s₀ := by
    ext s
    rw [uniformOfFintype_apply, _root_.PMF.pure_apply,
      Fintype.card_eq_one_iff.mpr ⟨s₀, fun y => Subsingleton.elim y s₀⟩]
    simp [Subsingleton.elim s s₀]
  have hupper := h μ hμ
  rw [hseed] at hupper
  simp only [_root_.PMF.map, _root_.PMF.pure_bind, Function.comp_def] at hupper hdist
  linarith

end SeedlessImpossibility

end Cslib.Probability
