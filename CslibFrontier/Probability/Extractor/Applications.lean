/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CslibFrontier Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Extractor.Existence
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event

/-!
# Bipartite expansion, averaging samplers, and weak-randomness simulation from extractors

Seeded `(k, ε)`-extractors exhibit several fundamental pseudorandom properties and algorithmic
applications, developed here for arbitrary finite input, seed, and output types with
specializations to bit strings:

1. **Bipartite expansion and output-length bounds**: viewing `ext : Input → Seed → Output` as a
   left-regular bipartite graph of degree `|Seed|`, every input subset `S` with `k ≤ log₂ |S|`
   expands to at least `(1 - ε) |Output|` output neighbors (`IsExtractor.bipartite_expansion`),
   yielding the elementary support-size bound `(1 - ε) |Output| ≤ K |Seed|`
   (`IsExtractor.card_output_le`, `IsExtractor.output_length_bound_bitString`).
2. **Equivalence with averaging samplers**: for any `[0, 1]`-valued test function `f`, strictly
   fewer than `2^k` inputs overestimate or underestimate `𝔼 f` by more than `ε`
   (`IsExtractor.card_seedAverage_tail_lt`), so every `(k, ε)`-extractor is a
   `(2 · 2^k / |Input|, ε)`-averaging sampler (`IsExtractor.isAveragingSampler`). Conversely,
   every `(δ, ε)`-averaging sampler is a `(k, ε + δ · |Input| · 2⁻ᵏ)`-extractor
   (`IsAveragingSampler.isExtractor`).
3. **Simulating probabilistic algorithms with weak randomness**: running a randomized Boolean
   algorithm `alg` on a single uniform seed and a `k`-source increases error probability by at
   most `ε` (`IsExtractor.single_seed_error_le`). Taking a deterministic majority vote over all
   seeds eliminates the seed completely: when `δ + ε < 1/2`, the error probability on any source
   of min-entropy `k'` is strictly less than `2^(k - k')` (`IsExtractor.majorityVote_error_lt`).

## Main definitions

* `Cslib.Probability.extractorNeighbors`: the bipartite neighborhood of a subset of inputs.
* `Cslib.Probability.seedAverage`: the average of a real test function over all seeds at a fixed
  input.
* `Cslib.Probability.IsAveragingSampler`: `(δ, ε)`-averaging samplers.
* `Cslib.Probability.seedMajorityVote`: deterministic majority vote of a Boolean algorithm over
  all seeds.

## Main results

* `Cslib.Probability.IsExtractor.bipartite_expansion`,
  `Cslib.Probability.IsExtractor.bipartite_expansion_bitString`: bipartite expansion of extractors.
* `Cslib.Probability.IsExtractor.card_output_le`,
  `Cslib.Probability.IsExtractor.output_length_bound_bitString`: support-size output-length upper
  bound.
* `Cslib.Probability.abs_sum_mul_sub_le_of_mem_Icc`: `[0, 1]`-valued expectation difference is at
  most statistical distance.
* `Cslib.Probability.IsExtractor.card_seedAverage_tail_lt`,
  `Cslib.Probability.IsExtractor.card_seedAverage_bad_lt`,
  `Cslib.Probability.IsExtractor.isAveragingSampler`: extractors are averaging samplers.
* `Cslib.Probability.IsAveragingSampler.isExtractor`: averaging samplers are extractors.
* `Cslib.Probability.IsExtractor.single_seed_error_le`: single-seed weak-randomness simulation.
* `Cslib.Probability.IsExtractor.majorityVote_error_lt`: deterministic seed-enumeration
  majority-vote simulation from weak random sources.
-/

@[expose] public section

namespace Cslib.Probability

open Cslib.Probability.PMF Cslib.BitString Finset
open scoped BigOperators

/-! ### Bipartite expansion and output-length bounds -/

section Expansion

/-- The bipartite neighborhood `{ext x s | x ∈ S, s : Seed}` of a subset `S ⊆ Input`. -/
def extractorNeighbors {Input Seed Output : Type*} [Fintype Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (S : Finset Input) : Finset Output :=
  (S ×ˢ (Finset.univ : Finset Seed)).image (Function.uncurry ext)

/-- The bipartite neighborhood of `S` has size at most `|S| * |Seed|`. -/
theorem card_extractorNeighbors_le {Input Seed Output : Type*} [Fintype Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (S : Finset Input) :
    (extractorNeighbors ext S).card ≤ S.card * Fintype.card Seed := by
  calc
    (extractorNeighbors ext S).card
      ≤ (S ×ˢ (Finset.univ : Finset Seed)).card := Finset.card_image_le
    _ = S.card * Fintype.card Seed := by rw [Finset.card_product, Finset.card_univ]

variable {Input Seed Output : Type*} [Fintype Seed] [Nonempty Seed]
  [Fintype Output] [Nonempty Output]

/-- **Bipartite expansion of seeded extractors.** Every nonempty input subset `S` with
`k ≤ log₂ |S|` has at least `(1 - ε) * |Output|` neighbors under a `(k, ε)`-extractor. -/
theorem IsExtractor.bipartite_expansion [Finite Input] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} (hE : IsExtractor ext k ε)
    (S : Finset Input) (hS : S.Nonempty) (hk : k ≤ Real.logb 2 S.card) :
    (1 - ε) * (Fintype.card Output : ℝ) ≤ (extractorNeighbors ext S).card := by
  classical
  let := Fintype.ofFinite Input
  have hmin : k ≤ minEntropy (uniformOfFinset S hS) := by
    rwa [minEntropy_uniformOfFinset]
  have hdist : dist (extractorOutput ext (uniformOfFinset S hS))
      (PMF.uniformOfFintype Output) ≤ ε :=
    hE (uniformOfFinset S hS) hmin
  let T : Finset Output := extractorNeighbors ext S
  have hdiff := abs_toOuterMeasure_toReal_sub_le_dist
    (extractorOutput ext (uniformOfFinset S hS)) (PMF.uniformOfFintype Output) (T : Set Output)
  have hunif : ((PMF.uniformOfFintype Output).toOuterMeasure (T : Set Output)).toReal =
      (T.card : ℝ) / (Fintype.card Output : ℝ) := by
    rw [toOuterMeasure_uniformOfFintype_toReal]
    have hfilt : (Finset.univ.filter fun a : Output => a ∈ (T : Set Output)) = T := by
      ext a; simp
    rw [hfilt]
  have hout : ((extractorOutput ext (uniformOfFinset S hS)).toOuterMeasure
      (T : Set Output)).toReal = 1 := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    unfold extractorOutput
    rw [sum_bind_mul]
    have hterm (x : Input) :
        ((uniformOfFinset S hS) x).toReal *
            ∑ z : Output,
              (((PMF.uniformOfFintype Seed).map fun s => ext x s) z).toReal *
                (if z ∈ (T : Set Output) then (1 : ℝ) else 0) =
          ((uniformOfFinset S hS) x).toReal := by
      by_cases hx : x ∈ S
      · rw [sum_map_mul]
        have hall (s : Seed) : ext x s ∈ (T : Set Output) :=
          Finset.mem_image.mpr ⟨(x, s), Finset.mem_product.mpr ⟨hx, Finset.mem_univ s⟩, rfl⟩
        simp only [hall, ↓reduceIte, mul_one, sum_toReal]
      · simp [uniformOfFinset_apply, hx]
    simp_rw [hterm]
    exact sum_toReal (uniformOfFinset S hS)
  rw [hout, hunif] at hdiff
  have hle : 1 - ε ≤ (T.card : ℝ) / (Fintype.card Output : ℝ) := by
    linarith [(abs_le.mp (hdiff.trans hdist)).2]
  have hpos : (0 : ℝ) < (Fintype.card Output : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact (le_div_iff₀ hpos).mp hle

/-- Bit-string bipartite expansion: every subset `S ⊆ BitString n` of size at least `2^k` has
neighborhood of size at least `(1 - ε) * 2^m`. -/
theorem IsExtractor.bipartite_expansion_bitString {n d m k : ℕ} {ε : ℝ}
    {ext : BitString n → BitString d → BitString m} (hE : IsExtractor ext (k : ℝ) ε)
    (S : Finset (BitString n)) (hS : 2 ^ k ≤ S.card) :
    (1 - ε) * (2 ^ m : ℝ) ≤ (extractorNeighbors ext S).card := by
  have hSne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hS)
  have hk : (k : ℝ) ≤ Real.logb 2 S.card := by
    rw [← Real.logb_two_pow k]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hS)
  have h := hE.bipartite_expansion S hSne hk
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using h

/-- **Elementary support-size output-length upper bound.** For any `(log₂ K, ε)`-extractor with
`0 < K ≤ |Input|`, the output alphabet satisfies `(1 - ε) * |Output| ≤ K * |Seed|`. -/
theorem IsExtractor.card_output_le [Fintype Input] {ext : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hE : IsExtractor ext (Real.logb 2 K) ε) (hKpos : 0 < K) (hKcard : K ≤ Fintype.card Input) :
    (1 - ε) * (Fintype.card Output : ℝ) ≤ (K : ℝ) * (Fintype.card Seed : ℝ) := by
  classical
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Input))
    (by simpa using hKcard)
  have hSne : S.Nonempty := Finset.card_pos.mp (hScard.symm ▸ hKpos)
  have hexp := hE.bipartite_expansion S hSne (by rw [hScard])
  have hnb : ((extractorNeighbors ext S).card : ℝ) ≤ (K : ℝ) * (Fintype.card Seed : ℝ) := by
    have h := card_extractorNeighbors_le ext S
    rw [hScard] at h
    exact_mod_cast h
  exact hexp.trans hnb

/-- Elementary output-length upper bound for bit-string extractors: if `k ≤ n` and `ext` is a
`(k, ε)`-extractor, then `(1 - ε) * 2^m ≤ 2^(k + d)`. -/
theorem IsExtractor.output_length_bound_bitString {n d m k : ℕ} (hk : k ≤ n) {ε : ℝ}
    {ext : BitString n → BitString d → BitString m} (hE : IsExtractor ext (k : ℝ) ε) :
    (1 - ε) * (2 ^ m : ℝ) ≤ (2 ^ (k + d) : ℝ) := by
  have hlog : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
  have hE' : IsExtractor ext (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ε := by rwa [hlog]
  have hKcard : 2 ^ k ≤ Fintype.card (BitString n) := by
    rw [BitString.card]
    exact Nat.pow_le_pow_right (by norm_num) hk
  have h := hE'.card_output_le (by positivity) hKcard
  simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at h
  simpa only [pow_add] using h

end Expansion

/-! ### Averaging samplers and equivalence with extractors -/

section AveragingSamplers

/-- For any `[0, 1]`-valued test function `f`, the difference of expectations under two finite
distributions `p` and `q` is at most their statistical distance `dist p q`. -/
theorem abs_sum_mul_sub_le_of_mem_Icc {α : Type*} [Fintype α] (p q : PMF α) (f : α → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    |(∑ a, (p a).toReal * f a) - ∑ a, (q a).toReal * f a| ≤ dist p q := by
  let score : α → ℝ := fun a => f a - 1 / 2
  have hscore (a : α) : |score a| ≤ 1 / 2 := by
    dsimp only [score]
    rw [abs_le]
    constructor <;> linarith [hf0 a, hf1 a]
  have hmean (r : PMF α) :
      ∑ a, (r a).toReal * score a = (∑ a, (r a).toReal * f a) - 1 / 2 := by
    simp only [score, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
  have h := abs_sum_mul_sub_le p q score hscore
  rwa [hmean, hmean, sub_sub_sub_cancel_right, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    one_mul] at h

/-- Average of a test function `f : Output → ℝ` over all seeds at a fixed input `x`. -/
noncomputable def seedAverage {Input Seed Output : Type*} [Fintype Seed]
    (ext : Input → Seed → Output) (f : Output → ℝ) (x : Input) : ℝ :=
  𝔼 y : Seed, f (ext x y)

/-- A **`(δ, ε)`-averaging sampler** `samp : Input → Seed → Output`: for every `[0, 1]`-valued
test function `f`, at most a `δ`-fraction of inputs `x` have seed-average deviating from the
global uniform average `𝔼 z, f z` by more than `ε`. -/
def IsAveragingSampler {Input Seed Output : Type*} [Fintype Input] [Fintype Seed] [Fintype Output]
    (samp : Input → Seed → Output) (δ ε : ℝ) : Prop :=
  ∀ f : Output → ℝ, (∀ z, 0 ≤ f z) → (∀ z, f z ≤ 1) →
    (open Classical in
      ((Finset.univ.filter fun x : Input =>
          ε < |seedAverage samp f x - 𝔼 z : Output, f z|).card : ℝ)) ≤
      δ * (Fintype.card Input : ℝ)

variable {Input Seed Output : Type*} [Fintype Input] [Fintype Seed] [Nonempty Seed]
  [Fintype Output] [Nonempty Output]

omit [Nonempty Output] in
/-- Expectation of `f` under `extractorOutput ext source` equals the `source`-expectation of
`seedAverage ext f`. -/
theorem sum_extractorOutput_mul (ext : Input → Seed → Output) (source : PMF Input)
    (f : Output → ℝ) :
    ∑ z, ((extractorOutput ext source) z).toReal * f z =
      ∑ x, (source x).toReal * seedAverage ext f x := by
  unfold extractorOutput seedAverage
  rw [sum_bind_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_map_mul, sum_uniformOfFintype_toReal_mul]

/-- **One-sided averaging sampler property of seeded extractors.** For any `(k, ε)`-extractor
(with arbitrary real `k`) and any `[0, 1]`-valued test function `f`, strictly fewer than `2^k`
inputs overestimate `𝔼 f` by more than `ε`, and strictly fewer than `2^k` underestimate it by
more than `ε`. -/
theorem IsExtractor.card_seedAverage_tail_lt {ext : Input → Seed → Output} {k ε : ℝ}
    (hE : IsExtractor ext k ε) (f : Output → ℝ) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1) :
    (open Classical in
      ((Finset.univ.filter fun x : Input =>
          (𝔼 z : Output, f z) + ε < seedAverage ext f x).card : ℝ) < (2 : ℝ) ^ k) ∧
    (open Classical in
      ((Finset.univ.filter fun x : Input =>
          seedAverage ext f x < (𝔼 z : Output, f z) - ε).card : ℝ) < (2 : ℝ) ^ k) := by
  classical
  have hbound : ∀ (B : Finset Input), (2 : ℝ) ^ k ≤ (B.card : ℝ) →
      |(𝔼 x ∈ B, seedAverage ext f x) - (𝔼 z : Output, f z)| ≤ ε := by
    intro B hBcard
    have hBpos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hBcard
    have hBne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hBpos)
    have hmin : k ≤ minEntropy (uniformOfFinset B hBne) := by
      rw [minEntropy_uniformOfFinset]
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hBcard
      rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
    have hstat := hE (uniformOfFinset B hBne) hmin
    have hexp := abs_sum_mul_sub_le_of_mem_Icc
      (extractorOutput ext (uniformOfFinset B hBne)) (PMF.uniformOfFintype Output) f hf0 hf1
    rw [sum_extractorOutput_mul, sum_uniformOfFinset_toReal_mul,
      sum_uniformOfFintype_toReal_mul] at hexp
    exact hexp.trans hstat
  constructor
  · by_contra hge
    push Not at hge
    let B := Finset.univ.filter fun x : Input => (𝔼 z : Output, f z) + ε < seedAverage ext f x
    have hBpos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hge
    have hBne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hBpos)
    have hlt : (𝔼 z : Output, f z) + ε < 𝔼 x ∈ B, seedAverage ext f x := by
      rw [Finset.expect_eq_sum_div_card B, lt_div_iff₀ hBpos]
      have hsum : ∑ _x ∈ B, ((𝔼 z : Output, f z) + ε) < ∑ x ∈ B, seedAverage ext f x :=
        Finset.sum_lt_sum_of_nonempty hBne fun x hx => (Finset.mem_filter.mp hx).2
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum
    have hle := (abs_le.mp (hbound B hge)).2
    linarith
  · by_contra hge
    push Not at hge
    let B := Finset.univ.filter fun x : Input => seedAverage ext f x < (𝔼 z : Output, f z) - ε
    have hBpos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hge
    have hBne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hBpos)
    have hlt : 𝔼 x ∈ B, seedAverage ext f x < (𝔼 z : Output, f z) - ε := by
      rw [Finset.expect_eq_sum_div_card B, div_lt_iff₀ hBpos]
      have hsum : ∑ x ∈ B, seedAverage ext f x < ∑ _x ∈ B, ((𝔼 z : Output, f z) - ε) :=
        Finset.sum_lt_sum_of_nonempty hBne fun x hx => (Finset.mem_filter.mp hx).2
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum
    have hle := (abs_le.mp (hbound B hge)).1
    linarith

/-- **Two-sided averaging sampler bound for seeded extractors.** Strictly fewer than `2 * 2^k`
inputs have seed-average deviating from the global uniform average `𝔼 f` by more than `ε`. -/
theorem IsExtractor.card_seedAverage_bad_lt {ext : Input → Seed → Output} {k ε : ℝ}
    (hE : IsExtractor ext k ε) (f : Output → ℝ) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1) :
    (open Classical in
      ((Finset.univ.filter fun x : Input =>
          ε < |seedAverage ext f x - 𝔼 z : Output, f z|).card : ℝ)) < 2 * (2 : ℝ) ^ k := by
  classical
  obtain ⟨h1, h2⟩ := hE.card_seedAverage_tail_lt f hf0 hf1
  have hsub : (Finset.univ.filter fun x : Input =>
        ε < |seedAverage ext f x - 𝔼 z : Output, f z|) ⊆
      (Finset.univ.filter fun x : Input => (𝔼 z : Output, f z) + ε < seedAverage ext f x) ∪
      (Finset.univ.filter fun x : Input => seedAverage ext f x < (𝔼 z : Output, f z) - ε) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases lt_abs.mp hx with h | h
    · left; linarith
    · right; linarith
  have hcard : ((Finset.univ.filter fun x : Input =>
        ε < |seedAverage ext f x - 𝔼 z : Output, f z|).card : ℝ) ≤
      ((Finset.univ.filter fun x : Input =>
          (𝔼 z : Output, f z) + ε < seedAverage ext f x).card : ℝ) +
      ((Finset.univ.filter fun x : Input =>
          seedAverage ext f x < (𝔼 z : Output, f z) - ε).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith

/-- **Every seeded extractor is an averaging sampler.** A `(k, ε)`-extractor on a nonempty finite
input type is a `(2 * 2^k / |Input|, ε)`-averaging sampler. -/
theorem IsExtractor.isAveragingSampler [Nonempty Input] {ext : Input → Seed → Output} {k ε : ℝ}
    (hE : IsExtractor ext k ε) :
    IsAveragingSampler ext (2 * (2 : ℝ) ^ k / (Fintype.card Input : ℝ)) ε := by
  intro f hf0 hf1
  have hpos : (Fintype.card Input : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_mul_cancel₀ _ hpos]
  exact le_of_lt (hE.card_seedAverage_bad_lt f hf0 hf1)

/-- **Every averaging sampler is a seeded extractor.** A `(δ, ε)`-averaging sampler with `0 ≤ ε`
is a `(k, ε + δ * |Input| * 2⁻ᵏ)`-extractor for every real min-entropy threshold `k`. -/
theorem IsAveragingSampler.isExtractor {samp : Input → Seed → Output} {δ ε : ℝ}
    (hsamp : IsAveragingSampler samp δ ε) (hε : 0 ≤ ε) (k : ℝ) :
    IsExtractor samp k (ε + δ * (Fintype.card Input : ℝ) * (2 : ℝ) ^ (-k)) := by
  classical
  intro source hsource
  rw [dist_le_iff_forall_finset]
  intro T
  let f : Output → ℝ := fun z => if z ∈ T then 1 else 0
  have hf0 (z : Output) : 0 ≤ f z := by dsimp only [f]; split_ifs <;> norm_num
  have hf1 (z : Output) : f z ≤ 1 := by dsimp only [f]; split_ifs <;> norm_num
  have hexp_out : ((extractorOutput samp source).toOuterMeasure (T : Set Output)).toReal =
      ∑ x, (source x).toReal * seedAverage samp f x := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    simpa only [f, Finset.mem_coe] using sum_extractorOutput_mul samp source f
  have hexp_unif : ((PMF.uniformOfFintype Output).toOuterMeasure (T : Set Output)).toReal =
      𝔼 z : Output, f z := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    simpa only [f, Finset.mem_coe] using sum_uniformOfFintype_toReal_mul f
  have hdiff : ((extractorOutput samp source).toOuterMeasure (T : Set Output)).toReal -
      ((PMF.uniformOfFintype Output).toOuterMeasure (T : Set Output)).toReal =
      ∑ x, (source x).toReal * (seedAverage samp f x - 𝔼 z : Output, f z) := by
    rw [hexp_out, hexp_unif]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
  let bad : Finset Input := Finset.univ.filter fun x : Input =>
    ε < |seedAverage samp f x - 𝔼 z : Output, f z|
  have hbad_card : (bad.card : ℝ) ≤ δ * (Fintype.card Input : ℝ) := hsamp f hf0 hf1
  have habs_le_one (x : Input) : |seedAverage samp f x - 𝔼 z : Output, f z| ≤ 1 := by
    have havg0 : 0 ≤ seedAverage samp f x := by
      unfold seedAverage
      exact Finset.expect_nonneg fun y _ => hf0 (samp x y)
    have havg1 : seedAverage samp f x ≤ 1 := by
      unfold seedAverage
      exact Finset.expect_le Finset.univ_nonempty fun y _ => hf1 (samp x y)
    have hu0 : 0 ≤ 𝔼 z : Output, f z := Finset.expect_nonneg fun z _ => hf0 z
    have hu1 : 𝔼 z : Output, f z ≤ 1 :=
      Finset.expect_le Finset.univ_nonempty fun z _ => hf1 z
    rw [abs_le]
    constructor <;> linarith
  have hbad_sum : ∑ x ∈ bad, (source x).toReal * |seedAverage samp f x - 𝔼 z : Output, f z| ≤
      δ * (Fintype.card Input : ℝ) * (2 : ℝ) ^ (-k) := by
    calc
      ∑ x ∈ bad, (source x).toReal * |seedAverage samp f x - 𝔼 z : Output, f z|
        ≤ ∑ x ∈ bad, (source x).toReal * 1 :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (habs_le_one x) ENNReal.toReal_nonneg
      _ ≤ ∑ _x ∈ bad, (2 : ℝ) ^ (-k) :=
          Finset.sum_le_sum fun x _ => by
            rw [mul_one]
            exact (le_minEntropy_iff source).mp hsource x
      _ = (bad.card : ℝ) * (2 : ℝ) ^ (-k) := by simp [Finset.sum_const]
      _ ≤ δ * (Fintype.card Input : ℝ) * (2 : ℝ) ^ (-k) :=
          mul_le_mul_of_nonneg_right hbad_card (by positivity)
  have hgood_sum : ∑ x ∈ badᶜ, (source x).toReal * |seedAverage samp f x - 𝔼 z : Output, f z| ≤
      ε := by
    calc
      ∑ x ∈ badᶜ, (source x).toReal * |seedAverage samp f x - 𝔼 z : Output, f z|
        ≤ ∑ x ∈ badᶜ, (source x).toReal * ε := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hnot : ¬ (ε < |seedAverage samp f x - 𝔼 z : Output, f z|) := by
            simpa only [bad, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
              true_and] using hx
          exact mul_le_mul_of_nonneg_left (not_lt.mp hnot) ENNReal.toReal_nonneg
      _ = (∑ x ∈ badᶜ, (source x).toReal) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ x : Input, (source x).toReal) * ε :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg) hε
      _ = ε := by rw [sum_toReal, one_mul]
  change |((extractorOutput samp source).toOuterMeasure (T : Set Output)).toReal -
      ((PMF.uniformOfFintype Output).toOuterMeasure (T : Set Output)).toReal| ≤ _
  rw [hdiff]
  calc
    |∑ x, (source x).toReal * (seedAverage samp f x - 𝔼 z : Output, f z)|
      ≤ ∑ x, |(source x).toReal * (seedAverage samp f x - 𝔼 z : Output, f z)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, (source x).toReal * |seedAverage samp f x - 𝔼 z : Output, f z| :=
        Finset.sum_congr rfl fun x _ => by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = (∑ x ∈ bad, (source x).toReal * |seedAverage samp f x - 𝔼 z : Output, f z|) +
        (∑ x ∈ badᶜ, (source x).toReal * |seedAverage samp f x - 𝔼 z : Output, f z|) :=
        (Finset.sum_add_sum_compl bad _).symm
    _ ≤ ε + δ * (Fintype.card Input : ℝ) * (2 : ℝ) ^ (-k) := by linarith

end AveragingSamplers

/-! ### Simulating probabilistic algorithms with weak random sources -/

section WeakRandomness

variable {Input Seed Output : Type*} [Fintype Seed] [Nonempty Seed]
  [Fintype Output] [Nonempty Output]

/-- Deterministic majority vote of a Boolean randomized algorithm `alg : Output → Bool` over all
seeds at a fixed input `x`. -/
def seedMajorityVote (ext : Input → Seed → Output) (alg : Output → Bool) (x : Input) : Bool :=
  decide (Fintype.card Seed < 2 * (Finset.univ.filter fun y : Seed => alg (ext x y) = true).card)

/-- **Single-seed weak-randomness simulation.** If a Boolean algorithm `alg` errs with probability
at most `δ` under the uniform distribution and `ext` is a `(k, ε)`-extractor, then running `alg`
on `ext(source, U)` errs with probability at most `δ + ε` for every `k`-source `source`. -/
theorem IsExtractor.single_seed_error_le {ext : Input → Seed → Output} {k ε δ : ℝ}
    (hE : IsExtractor ext k ε) (alg : Output → Bool)
    (halg : ((PMF.uniformOfFintype Output).toOuterMeasure {z | alg z = false}).toReal ≤ δ)
    (source : PMF Input) (hsource : k ≤ minEntropy source) :
    ((extractorOutput ext source).toOuterMeasure {z | alg z = false}).toReal ≤ δ + ε := by
  have h1 := abs_toOuterMeasure_toReal_sub_le_dist
    (extractorOutput ext source) (PMF.uniformOfFintype Output) {z | alg z = false}
  have h2 : dist (extractorOutput ext source) (PMF.uniformOfFintype Output) ≤ ε :=
    hE source hsource
  have h3 := le_abs_self
    (((extractorOutput ext source).toOuterMeasure {z | alg z = false}).toReal -
      ((PMF.uniformOfFintype Output).toOuterMeasure {z | alg z = false}).toReal)
  linarith

/-- **Deterministic majority-vote simulation with weak randomness.** Enumerating all seeds of a
`(k, ε)`-extractor and taking a majority vote eliminates the seed completely: when `δ + ε < 1/2`,
for every source `source` of min-entropy at least `k'`, the error probability of `seedMajorityVote`
is strictly less than `2^(k - k')`. -/
theorem IsExtractor.majorityVote_error_lt [Finite Input] {ext : Input → Seed → Output}
    {k ε δ k' : ℝ} (hE : IsExtractor ext k ε) (alg : Output → Bool)
    (halg : ((PMF.uniformOfFintype Output).toOuterMeasure {z | alg z = false}).toReal ≤ δ)
    (hδε : δ + ε < 1 / 2)
    (source : PMF Input) (hsource : k' ≤ minEntropy source) :
    (source.toOuterMeasure {x | seedMajorityVote ext alg x = false}).toReal <
      (2 : ℝ) ^ (k - k') := by
  classical
  let := Fintype.ofFinite Input
  let f : Output → ℝ := fun z => if alg z = false then 1 else 0
  have hf0 (z : Output) : 0 ≤ f z := by dsimp only [f]; split_ifs <;> norm_num
  have hf1 (z : Output) : f z ≤ 1 := by dsimp only [f]; split_ifs <;> norm_num
  have havg : 𝔼 z : Output, f z ≤ δ := by
    have heq : 𝔼 z : Output, f z =
        ((PMF.uniformOfFintype Output).toOuterMeasure {z | alg z = false}).toReal := by
      rw [← sum_uniformOfFintype_toReal_mul, toOuterMeasure_toReal_eq_sum_ite]
      rfl
    rw [heq]
    exact halg
  let B : Finset Input := Finset.univ.filter fun x => seedMajorityVote ext alg x = false
  let B' : Finset Input :=
    Finset.univ.filter fun x => (𝔼 z : Output, f z) + ε < seedAverage ext f x
  have hsub : B ⊆ B' := by
    intro x hx
    simp only [B, B', Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    unfold seedMajorityVote at hx
    rw [decide_eq_false_iff_not, not_lt] at hx
    have hcomp : (Finset.univ.filter fun y : Seed => alg (ext x y) = false) =
        (Finset.univ.filter fun y : Seed => alg (ext x y) = true)ᶜ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      cases alg (ext x y) <;> simp
    have hsum_card :
        (Finset.univ.filter fun y : Seed => alg (ext x y) = true).card +
          (Finset.univ.filter fun y : Seed => alg (ext x y) = false).card =
        Fintype.card Seed := by
      rw [hcomp, Finset.card_add_card_compl]
    have hfalse_ge :
        Fintype.card Seed ≤
          2 * (Finset.univ.filter fun y : Seed => alg (ext x y) = false).card := by
      omega
    have hseed : (1 / 2 : ℝ) ≤ seedAverage ext f x := by
      unfold seedAverage
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      have hsum_f : (∑ y : Seed, f (ext x y)) =
          ((Finset.univ.filter fun y : Seed => alg (ext x y) = false).card : ℝ) := by
        simp only [f, Finset.sum_boole]
      rw [hsum_f]
      have hpos : (0 : ℝ) < (Fintype.card Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [div_le_div_iff₀ (by norm_num) hpos]
      have hfalse_ge' : (Fintype.card Seed : ℝ) ≤
          2 * ((Finset.univ.filter fun y : Seed => alg (ext x y) = false).card : ℝ) := by
        exact_mod_cast hfalse_ge
      linarith
    linarith
  have hcard : (B.card : ℝ) < (2 : ℝ) ^ k :=
    lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (hE.card_seedAverage_tail_lt f hf0 hf1).1
  have hmeas : (source.toOuterMeasure {x | seedMajorityVote ext alg x = false}).toReal =
      ∑ x ∈ B, (source x).toReal := by
    rw [toOuterMeasure_apply_toReal]
    simp only [B, Set.mem_ofPred_eq, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
  rw [hmeas]
  calc
    ∑ x ∈ B, (source x).toReal
      ≤ ∑ _x ∈ B, (2 : ℝ) ^ (-k') :=
        Finset.sum_le_sum fun x _ => (le_minEntropy_iff source).mp hsource x
    _ = (B.card : ℝ) * (2 : ℝ) ^ (-k') := by simp [Finset.sum_const]
    _ < (2 : ℝ) ^ k * (2 : ℝ) ^ (-k') := by gcongr
    _ = (2 : ℝ) ^ (k - k') := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]

end WeakRandomness

end Cslib.Probability
