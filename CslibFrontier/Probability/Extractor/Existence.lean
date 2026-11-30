/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CslibFrontier Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.Extractor.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.MinEntropy.Flat
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Flat-source characterization and existence of seeded extractors

Every distribution of min-entropy at least `log₂ K` on a finite type is a convex combination of
flat distributions on `K`-element subsets. Because statistical distance is convex in its first
argument, verifying that a function is a seeded `(log₂ K, ε)`-extractor (or a strong seeded
`(log₂ K, ε)`-extractor) reduces to checking uniform distributions on `K`-element subsets
(`isExtractor_iff_uniformOfFinset`, `isStrongExtractor_iff_uniformOfFinset`), and via the
variational characterization of statistical distance (`dist_le_iff_forall_finset`), to checking
every `K`-element subset against every output event (`isExtractor_iff_forall_flat_event`).

Combining the flat-source reduction with a two-sided counting Hoeffding bound for independent
uniform outputs (`card_filter_abs_event_count_gt_le`) and a union bound over all `K`-element
input subsets and all output events (`card_not_isExtractor_le`) establishes the existence of
seeded extractors via the probabilistic method (`exists_isExtractor_of_mul_exp_lt_one`). On bit
strings this yields optimal `(k, ε)`-extractors (`exists_optimal_bitString_extractor`), including
extractors with output length `m = k` and seed length `d = O(log (n / ε²))`
(`exists_optimal_bitString_extractor_eq`).

## Main definitions

* `Cslib.Probability.extractorOutput`: the output distribution of a seeded extractor on a source
  and an independent uniform seed.

## Main results

* `Cslib.Probability.dist_le_iff_forall_finset`: variational characterization of statistical
  distance via all finite events.
* `Cslib.Probability.isExtractor_iff_uniformOfFinset`: flat-source characterization of seeded
  extractors.
* `Cslib.Probability.isStrongExtractor_iff_uniformOfFinset`: flat-source characterization of
  strong seeded extractors.
* `Cslib.Probability.isExtractor_nat_iff_uniformOfFinset`: flat-source characterization for
  integer min-entropy.
* `Cslib.Probability.isExtractor_iff_forall_flat_event`: verification via flat sources and output
  events.
* `Cslib.Probability.card_filter_abs_event_count_gt_le`: two-sided counting Hoeffding bound for
  random functions tested against a fixed event.
* `Cslib.Probability.card_not_isExtractor_le`: union bound on the number of functions failing the
  extractor condition.
* `Cslib.Probability.exists_isExtractor_of_mul_exp_lt_one`: probabilistic-method existence of
  seeded extractors on general finite types.
* `Cslib.Probability.exists_optimal_bitString_extractor`: existence of optimal bit-string
  extractors.
* `Cslib.Probability.exists_optimal_bitString_extractor_eq`: existence of optimal extractors with
  output length equal to min-entropy and logarithmic seed length.
* `Cslib.Probability.exists_nontrivial_bitString_extractor`: concrete non-vacuity witness.
-/

@[expose] public section

namespace Cslib.Probability

open Cslib.Probability.PMF Cslib.BitString Finset
open scoped BigOperators

section Definitions

variable {Input Seed Output : Type*} [Fintype Seed] [Nonempty Seed]

/-- The output distribution of a seeded extractor `ext` on a source `source` and an independent
uniform seed. -/
noncomputable def extractorOutput (ext : Input → Seed → Output) (source : PMF Input) : PMF Output :=
  source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => ext x s

end Definitions

section FlatCharacterization

variable {Input Seed Output : Type*} [Finite Input] [Fintype Seed] [Nonempty Seed]
  [Fintype Output] [Nonempty Output]

/-- Variational characterization of statistical distance on a finite type: `dist p q ≤ ε` if and
only if the event probabilities of `p` and `q` differ by at most `ε` on every `Finset`. -/
theorem dist_le_iff_forall_finset {α : Type*} [Fintype α] (p q : PMF α) (ε : ℝ) :
    dist p q ≤ ε ↔
      ∀ T : Finset α,
        |(p.toOuterMeasure (T : Set α)).toReal - (q.toOuterMeasure (T : Set α)).toReal| ≤ ε := by
  classical
  constructor
  · intro h T
    exact (abs_toOuterMeasure_toReal_sub_le_dist p q (T : Set α)).trans h
  · intro h
    let T : Finset α := Finset.univ.filter fun a => (q a).toReal < (p a).toReal
    have hT : dist p q =
        (p.toOuterMeasure (T : Set α)).toReal - (q.toOuterMeasure (T : Set α)).toReal := by
      rw [dist_eq_sum_filter_lt, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
        Finset.sum_sub_distrib]
      simp only [Finset.mem_coe, Finset.sum_ite_mem, Finset.univ_inter]
      rfl
    rw [hT]
    exact (le_abs_self _).trans (h T)

/-- **Flat-source characterization of seeded extractors.** For any `K ≠ 0`, a function `ext` is a
`(log₂ K, ε)`-extractor if and only if its output is within statistical distance `ε` of uniform
on every flat distribution of support size `K`. -/
theorem isExtractor_iff_uniformOfFinset (ext : Input → Seed → Output) {K : ℕ} (hK : K ≠ 0)
    (ε : ℝ) :
    IsExtractor ext (Real.logb 2 K) ε ↔
      ∀ (S : Finset Input) (hS : S.card = K),
        dist (extractorOutput ext (uniformOfFinset S (Finset.card_ne_zero.mp (hS.trans_ne hK))))
          (PMF.uniformOfFintype Output) ≤ ε := by
  constructor
  · intro hE S hS
    apply hE
    rw [minEntropy_uniformOfFinset, hS]
  · intro hflat source hsource
    have hmass : ∀ a, (source a).toReal ≤ (K : ℝ)⁻¹ := by
      intro a
      have ha := (le_minEntropy_iff source).mp hsource a
      have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
      rwa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hKpos] at ha
    obtain ⟨mix, hmix⟩ := exists_eq_bind_uniformOfFinset source hK hmass
    rw [hmix, PMF.bind_bind]
    exact dist_bind_left_le_of_le mix
      (fun S => extractorOutput ext (uniformOfFinset S.1
        (Finset.card_ne_zero.mp (S.2.trans_ne hK))))
      (PMF.uniformOfFintype Output)
      (fun S _ => hflat S.1 S.2)

/-- **Flat-source characterization of strong seeded extractors.** For any `K ≠ 0`, a function
`ext` is a strong `(log₂ K, ε)`-extractor if and only if pairing the seed with the output is
within statistical distance `ε` of uniform on every flat distribution of support size `K`. -/
theorem isStrongExtractor_iff_uniformOfFinset (ext : Input → Seed → Output) {K : ℕ} (hK : K ≠ 0)
    (ε : ℝ) :
    IsStrongExtractor ext (Real.logb 2 K) ε ↔
      ∀ (S : Finset Input) (hS : S.card = K),
        dist ((uniformOfFinset S (Finset.card_ne_zero.mp (hS.trans_ne hK))).bind fun x =>
            (PMF.uniformOfFintype Seed).map fun s => (s, ext x s))
          (PMF.uniformOfFintype (Seed × Output)) ≤ ε := by
  constructor
  · intro hE S hS
    apply hE
    rw [minEntropy_uniformOfFinset, hS]
  · intro hflat source hsource
    have hmass : ∀ a, (source a).toReal ≤ (K : ℝ)⁻¹ := by
      intro a
      have ha := (le_minEntropy_iff source).mp hsource a
      have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
      rwa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hKpos] at ha
    obtain ⟨mix, hmix⟩ := exists_eq_bind_uniformOfFinset source hK hmass
    rw [hmix, PMF.bind_bind]
    exact dist_bind_left_le_of_le mix
      (fun S => (uniformOfFinset S.1 (Finset.card_ne_zero.mp (S.2.trans_ne hK))).bind fun x =>
        (PMF.uniformOfFintype Seed).map fun s => (s, ext x s))
      (PMF.uniformOfFintype (Seed × Output))
      (fun S _ => hflat S.1 S.2)

/-- Flat-source characterization of seeded extractors for integer min-entropy `k`. -/
theorem isExtractor_nat_iff_uniformOfFinset (ext : Input → Seed → Output) (k : ℕ) (ε : ℝ) :
    IsExtractor ext (k : ℝ) ε ↔
      ∀ (S : Finset Input) (hS : S.card = 2 ^ k),
        dist (extractorOutput ext (uniformOfFinset S
            (Finset.card_ne_zero.mp (hS.trans_ne (pow_ne_zero k two_ne_zero)))))
          (PMF.uniformOfFintype Output) ≤ ε := by
  have hlog : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
  simpa only [hlog] using
    isExtractor_iff_uniformOfFinset ext (K := 2 ^ k) (pow_ne_zero k two_ne_zero) ε

/-- A function `ext` is a `(log₂ K, ε)`-extractor if and only if for every `K`-element subset `S`
and every output event `T`, the probability that `ext` maps `(uniformOfFinset S, U)` into `T`
lies within `ε` of the uniform measure of `T`. -/
theorem isExtractor_iff_forall_flat_event (ext : Input → Seed → Output) {K : ℕ} (hK : K ≠ 0)
    (ε : ℝ) :
    IsExtractor ext (Real.logb 2 K) ε ↔
      ∀ (S : Finset Input) (hS : S.card = K) (T : Finset Output),
        |((extractorOutput ext (uniformOfFinset S
              (Finset.card_ne_zero.mp (hS.trans_ne hK)))).toOuterMeasure (T : Set Output)).toReal -
          ((PMF.uniformOfFintype Output).toOuterMeasure (T : Set Output)).toReal| ≤ ε := by
  rw [isExtractor_iff_uniformOfFinset ext hK ε]
  exact forall₂_congr fun S hS => dist_le_iff_forall_finset _ _ ε

end FlatCharacterization

section ProbabilisticExistence

/-- **Two-sided counting Hoeffding bound for random functions.** Among all functions `g : I → Ω`,
at most a `2 exp (-2 ε² |I|)` fraction deviate from the expected hit count `|I| * |T| / |Ω|` in
a fixed event `T ⊆ Ω` by more than `ε |I|`. -/
theorem card_filter_abs_event_count_gt_le {I Ω : Type*} [Fintype I] [DecidableEq I]
    [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] (T : Finset Ω) {ε : ℝ} (hε : 0 < ε) :
    ((Finset.univ.filter fun g : I → Ω =>
        ε * (Fintype.card I : ℝ) <
          |(∑ i : I, (if g i ∈ T then (1 : ℝ) else 0)) -
            (Fintype.card I : ℝ) * ((T.card : ℝ) / (Fintype.card Ω : ℝ))|).card : ℝ) ≤
      2 * (Fintype.card Ω : ℝ) ^ Fintype.card I *
        Real.exp (-2 * ε ^ 2 * (Fintype.card I : ℝ)) := by
  by_cases hI : Fintype.card I = 0
  · have : IsEmpty I := Fintype.card_eq_zero_iff.mp hI
    have hempty : (Finset.univ.filter fun g : I → Ω =>
        ε * (Fintype.card I : ℝ) <
          |(∑ i : I, (if g i ∈ T then (1 : ℝ) else 0)) -
            (Fintype.card I : ℝ) * ((T.card : ℝ) / (Fintype.card Ω : ℝ))|) = ∅ := by
      ext g
      simp
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hIpos : (0 : ℝ) < (Fintype.card I : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI)
    let f : (I → Ω) → ℝ := fun g => ∑ i : I, (if g i ∈ T then (1 : ℝ) else 0)
    have hbd : HasBoundedDifferences (α := fun _ : I => Ω) f (fun _ => (1 : ℝ)) :=
      hasBoundedDifferences_sum (α := fun _ : I => Ω)
        (score := fun _ ω => if ω ∈ T then (1 : ℝ) else 0) (c := fun _ => (1 : ℝ)) fun _ a b => by
          by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> norm_num [ha, hb]
    have hmean : ∑ g : I → Ω,
        ((PMF.pi fun _ : I => PMF.uniformOfFintype Ω) g).toReal * f g =
        (Fintype.card I : ℝ) * ((T.card : ℝ) / (Fintype.card Ω : ℝ)) := by
      rw [sum_pi_mul_sum (score := fun (_ : I) (ω : Ω) => if ω ∈ T then (1 : ℝ) else 0)]
      have hcoord : ∑ ω : Ω,
          ((PMF.uniformOfFintype Ω) ω).toReal * (if ω ∈ T then (1 : ℝ) else 0) =
          (T.card : ℝ) / (Fintype.card Ω : ℝ) := by
        simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ← Finset.mul_sum, Finset.sum_boole, div_eq_inv_mul, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      simp only [hcoord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have htail := hbd.pi_abs_sub_mean_ge (fun _ : I => PMF.uniformOfFintype Ω)
      (ε := ε * (Fintype.card I : ℝ)) (by positivity)
    rw [hmean] at htail
    have hsub : {g : I → Ω | ε * (Fintype.card I : ℝ) <
          |f g - (Fintype.card I : ℝ) * ((T.card : ℝ) / (Fintype.card Ω : ℝ))|} ⊆
        {g : I → Ω | ε * (Fintype.card I : ℝ) ≤
          |f g - (Fintype.card I : ℝ) * ((T.card : ℝ) / (Fintype.card Ω : ℝ))|} :=
      fun _ hg => le_of_lt (show ε * (Fintype.card I : ℝ) < _ from hg)
    have htail' : ((PMF.pi fun _ : I => PMF.uniformOfFintype Ω).toOuterMeasure
        {g : I → Ω | ε * (Fintype.card I : ℝ) <
          |f g - (Fintype.card I : ℝ) * ((T.card : ℝ) / (Fintype.card Ω : ℝ))|}).toReal ≤
        2 * Real.exp (-2 * ε ^ 2 * (Fintype.card I : ℝ)) := by
      refine (toOuterMeasure_toReal_mono _ hsub).trans (htail.trans_eq ?_)
      congr 2
      simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [hIpos.ne']
    have hcount := card_filter_pi_le_of_toOuterMeasure_le
      (fun g : I → Ω => ε * (Fintype.card I : ℝ) <
        |f g - (Fintype.card I : ℝ) * ((T.card : ℝ) / (Fintype.card Ω : ℝ))|) htail'
    calc
      ((Finset.univ.filter fun g : I → Ω =>
          ε * (Fintype.card I : ℝ) <
            |(∑ i : I, (if g i ∈ T then (1 : ℝ) else 0)) -
              (Fintype.card I : ℝ) * ((T.card : ℝ) / (Fintype.card Ω : ℝ))|).card : ℝ)
        ≤ (Fintype.card Ω : ℝ) ^ Fintype.card I *
            (2 * Real.exp (-2 * ε ^ 2 * (Fintype.card I : ℝ))) := hcount
      _ = 2 * (Fintype.card Ω : ℝ) ^ Fintype.card I *
            Real.exp (-2 * ε ^ 2 * (Fintype.card I : ℝ)) := by ring

/-- Explicit formula for the probability that `extractorOutput (Function.curry E)` on a flat
source `S` lands in `T`. -/
private theorem extractorOutput_uniformOfFinset_event_eq
    {Input Seed Output : Type*} [Fintype Input] [DecidableEq Input]
    [Fintype Seed] [Nonempty Seed]
    [Finite Output] [DecidableEq Output]
    (E : Input × Seed → Output) (S : Finset Input) (hS : S.Nonempty) (T : Finset Output) :
    ((extractorOutput (Function.curry E) (uniformOfFinset S hS)).toOuterMeasure
        (T : Set Output)).toReal =
      ((S.card * Fintype.card Seed : ℕ) : ℝ)⁻¹ *
        ∑ p : {p : Input × Seed // p.1 ∈ S}, (if E p.1 ∈ T then (1 : ℝ) else 0) := by
  classical
  let := Fintype.ofFinite Output
  rw [toOuterMeasure_toReal_eq_sum_ite]
  unfold extractorOutput
  rw [sum_bind_mul]
  have hinner (x : Input) :
      ∑ z : Output,
        (((PMF.uniformOfFintype Seed).map fun s => Function.curry E x s) z).toReal *
          (if z ∈ (T : Set Output) then (1 : ℝ) else 0) =
        (Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed, (if E (x, s) ∈ T then (1 : ℝ) else 0) := by
    rw [sum_map_mul]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, Finset.mem_coe, Function.curry_apply]
  simp_rw [hinner]
  have houter :
      ∑ x : Input, ((uniformOfFinset S hS) x).toReal *
          ((Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed, (if E (x, s) ∈ T then (1 : ℝ) else 0)) =
        ((S.card * Fintype.card Seed : ℕ) : ℝ)⁻¹ *
          ∑ x ∈ S, ∑ s : Seed, (if E (x, s) ∈ T then (1 : ℝ) else 0) := by
    have hterm (x : Input) :
        ((uniformOfFinset S hS) x).toReal *
            ((Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed, (if E (x, s) ∈ T then (1 : ℝ) else 0)) =
          if x ∈ S then ((S.card * Fintype.card Seed : ℕ) : ℝ)⁻¹ *
            ∑ s : Seed, (if E (x, s) ∈ T then (1 : ℝ) else 0) else 0 := by
      rw [uniformOfFinset_apply]
      split_ifs with hx
      · simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_mul, mul_inv, mul_assoc]
      · simp
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  rw [houter]
  congr 1
  rw [← Finset.sum_product']
  have hfilt : S ×ˢ (Finset.univ : Finset Seed) =
      Finset.univ.filter fun p : Input × Seed => p.1 ∈ S := by
    ext p
    simp
  rw [hfilt]
  exact Finset.sum_subtype (Finset.univ.filter fun p : Input × Seed => p.1 ∈ S)
    (fun p => by simp) (fun p => if E p ∈ T then (1 : ℝ) else 0)

/-- Number of functions `E : Input × Seed → Output` failing the extractor error bound `ε` on a
fixed flat source `S` of size `K` and a fixed output event `T`. -/
theorem card_bad_extractors_fixed_le
    {Input Seed Output : Type*} [Fintype Input] [DecidableEq Input]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    [Fintype Output] [Nonempty Output]
    {K : ℕ} (hK : K ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (S : Finset Input) (hS : S.card = K) (T : Finset Output) :
    ((Finset.univ.filter fun E : Input × Seed → Output =>
        ε < |((extractorOutput (Function.curry E)
            (uniformOfFinset S (Finset.card_ne_zero.mp (hS.trans_ne hK)))).toOuterMeasure
              (T : Set Output)).toReal -
          ((PMF.uniformOfFintype Output).toOuterMeasure (T : Set Output)).toReal|).card : ℝ) ≤
      2 * (Fintype.card Output : ℝ) ^ (Fintype.card Input * Fintype.card Seed) *
        Real.exp (-2 * ε ^ 2 * ((K * Fintype.card Seed : ℕ) : ℝ)) := by
  classical
  let hS_ne : S.Nonempty := Finset.card_ne_zero.mp (hS.trans_ne hK)
  let I := {p : Input × Seed // p.1 ∈ S}
  let J := {p : Input × Seed // p.1 ∉ S}
  have hI_card : Fintype.card I = K * Fintype.card Seed := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun p : Input × Seed => p.1 ∈ S) =
        S ×ˢ (Finset.univ : Finset Seed) := by
      ext p; simp
    rw [hfilt, Finset.card_product, Finset.card_univ, hS]
  have hIJ_card : Fintype.card I + Fintype.card J = Fintype.card Input * Fintype.card Seed := by
    have h := Fintype.card_subtype_compl (fun p : Input × Seed => p.1 ∈ S)
    have hle := Fintype.card_subtype_le (fun p : Input × Seed => p.1 ∈ S)
    have htot : Fintype.card (Input × Seed) = Fintype.card Input * Fintype.card Seed :=
      Fintype.card_prod Input Seed
    change Fintype.card {p : Input × Seed // p.1 ∈ S} +
      Fintype.card {p : Input × Seed // ¬ p.1 ∈ S} = Fintype.card Input * Fintype.card Seed
    omega
  have hposI : (0 : ℝ) < (Fintype.card I : ℝ) := by
    rw [hI_card]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hK) Fintype.card_pos)
  have hdiff_eq (E : Input × Seed → Output) :
      ((extractorOutput (Function.curry E) (uniformOfFinset S hS_ne)).toOuterMeasure
          (T : Set Output)).toReal -
        ((PMF.uniformOfFintype Output).toOuterMeasure (T : Set Output)).toReal =
      (Fintype.card I : ℝ)⁻¹ *
        ((∑ i : I, (if E i.1 ∈ T then (1 : ℝ) else 0)) -
          (Fintype.card I : ℝ) * ((T.card : ℝ) / (Fintype.card Output : ℝ))) := by
    rw [extractorOutput_uniformOfFinset_event_eq E S hS_ne T,
      toOuterMeasure_uniformOfFintype_toReal, hS, ← hI_card]
    have hfilter : (Finset.univ.filter fun a : Output => a ∈ (T : Set Output)) = T := by
      ext a; simp
    rw [hfilter, mul_sub, ← mul_assoc, inv_mul_cancel₀ hposI.ne', one_mul]
  let e : (Input × Seed → Output) ≃ (I → Output) × (J → Output) :=
    { toFun := fun E => (fun i => E i.1, fun j => E j.1)
      invFun := fun fg p => if h : p.1 ∈ S then fg.1 ⟨p, h⟩ else fg.2 ⟨p, h⟩
      left_inv := fun E => by ext p; by_cases h : p.1 ∈ S <;> simp [h]
      right_inv := fun fg => by
        ext p
        · simp [p.2]
        · simp [p.2] }
  let badE := Finset.univ.filter fun E : Input × Seed → Output =>
    ε < |((extractorOutput (Function.curry E) (uniformOfFinset S hS_ne)).toOuterMeasure
        (T : Set Output)).toReal -
      ((PMF.uniformOfFintype Output).toOuterMeasure (T : Set Output)).toReal|
  let badI := Finset.univ.filter fun g : I → Output =>
    ε * (Fintype.card I : ℝ) <
      |(∑ i : I, (if g i ∈ T then (1 : ℝ) else 0)) -
        (Fintype.card I : ℝ) * ((T.card : ℝ) / (Fintype.card Output : ℝ))|
  have hcard_eq : badE.card = badI.card * (Fintype.card Output) ^ (Fintype.card J) := by
    have hbij : badE.card = (badI ×ˢ (Finset.univ : Finset (J → Output))).card := by
      refine Finset.card_bij (fun E _ => e E) ?_ ?_ ?_
      · intro E hE
        simp only [badE, Finset.mem_filter, Finset.mem_univ, true_and] at hE
        simp only [Finset.mem_product, badI, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true, e, Equiv.coe_fn_mk]
        rw [hdiff_eq E, abs_mul, abs_of_pos (inv_pos.mpr hposI)] at hE
        rwa [← div_eq_inv_mul, lt_div_iff₀ hposI] at hE
      · intro E₁ _ E₂ _ h
        exact e.injective h
      · intro fg hfg
        refine ⟨e.symm fg, ?_, e.apply_symm_apply fg⟩
        simp only [Finset.mem_product, badI, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hfg
        simp only [badE, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hdiff_eq (e.symm fg), abs_mul, abs_of_pos (inv_pos.mpr hposI), ← div_eq_inv_mul,
          lt_div_iff₀ hposI]
        have hfg1 : ∀ i : I, e.symm fg i.1 = fg.1 i := fun i => by simp [e, i.2]
        simpa [hfg1] using hfg
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun]
  have hhoeff := card_filter_abs_event_count_gt_le (I := I) (Ω := Output) T hε
  change (badE.card : ℝ) ≤ _
  rw [hcard_eq, Nat.cast_mul, Nat.cast_pow]
  calc
    (badI.card : ℝ) * (Fintype.card Output : ℝ) ^ Fintype.card J
      ≤ (2 * (Fintype.card Output : ℝ) ^ Fintype.card I *
          Real.exp (-2 * ε ^ 2 * (Fintype.card I : ℝ))) *
          (Fintype.card Output : ℝ) ^ Fintype.card J :=
        mul_le_mul_of_nonneg_right hhoeff (by positivity)
    _ = 2 * (Fintype.card Output : ℝ) ^ (Fintype.card I + Fintype.card J) *
          Real.exp (-2 * ε ^ 2 * (Fintype.card I : ℝ)) := by
        rw [pow_add]; ring
    _ = 2 * (Fintype.card Output : ℝ) ^ (Fintype.card Input * Fintype.card Seed) *
          Real.exp (-2 * ε ^ 2 * ((K * Fintype.card Seed : ℕ) : ℝ)) := by
        rw [hIJ_card, hI_card]

/-- **Union bound on non-extractors.** The number of functions `E : Input × Seed → Output` failing
to be a `(log₂ K, ε)`-extractor is bounded by summing the Hoeffding tail over all `K`-element
subsets of `Input` and all subsets of `Output`. -/
theorem card_not_isExtractor_le
    {Input Seed Output : Type*} [Fintype Input] [DecidableEq Input]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    [Fintype Output] [Nonempty Output]
    {K : ℕ} (hK : K ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (open Classical in
      ((Finset.univ.filter fun E : Input × Seed → Output =>
        ¬ IsExtractor (Function.curry E) (Real.logb 2 K) ε).card : ℝ)) ≤
      2 * (((Fintype.card Input).choose K : ℕ) : ℝ) * (2 ^ Fintype.card Output : ℝ) *
        (Fintype.card Output : ℝ) ^ (Fintype.card Input * Fintype.card Seed) *
        Real.exp (-2 * ε ^ 2 * ((K * Fintype.card Seed : ℕ) : ℝ)) := by
  classical
  let flats : Finset (Finset Input) := Finset.univ.powersetCard K
  let bad (S : Finset Input) (T : Finset Output) : Finset (Input × Seed → Output) :=
    if hS : S.card = K then
      Finset.univ.filter fun E : Input × Seed → Output =>
        ε < |((extractorOutput (Function.curry E)
            (uniformOfFinset S (Finset.card_ne_zero.mp (hS.trans_ne hK)))).toOuterMeasure
              (T : Set Output)).toReal -
          ((PMF.uniformOfFintype Output).toOuterMeasure (T : Set Output)).toReal|
    else ∅
  have hsub : (Finset.univ.filter fun E : Input × Seed → Output =>
      ¬ IsExtractor (Function.curry E) (Real.logb 2 K) ε) ⊆
      flats.biUnion fun S =>
        (Finset.univ : Finset (Finset Output)).biUnion fun T => bad S T := by
    intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
    rw [Finset.mem_biUnion]
    by_contra h
    push Not at h
    apply hE
    rw [isExtractor_iff_forall_flat_event _ hK ε]
    intro S hS T
    have hmem : S ∈ flats := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩
    have hnot : E ∉ bad S T := by
      have h1 := h S hmem
      rw [Finset.mem_biUnion] at h1
      push Not at h1
      exact h1 T (Finset.mem_univ T)
    simp only [bad, hS, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hnot
  have hcard_le : ((Finset.univ.filter fun E : Input × Seed → Output =>
      ¬ IsExtractor (Function.curry E) (Real.logb 2 K) ε).card : ℝ) ≤
      ∑ S ∈ flats, ∑ T : Finset Output, ((bad S T).card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 : (flats.biUnion fun S =>
        (Finset.univ : Finset (Finset Output)).biUnion fun T => bad S T).card ≤
        ∑ S ∈ flats, ((Finset.univ : Finset (Finset Output)).biUnion fun T => bad S T).card :=
      Finset.card_biUnion_le
    have h3 : ∑ S ∈ flats,
        ((Finset.univ : Finset (Finset Output)).biUnion fun T => bad S T).card ≤
        ∑ S ∈ flats, ∑ T : Finset Output, (bad S T).card :=
      Finset.sum_le_sum fun S _ => Finset.card_biUnion_le
    exact_mod_cast le_trans h1 (le_trans h2 h3)
  calc
    ((Finset.univ.filter fun E : Input × Seed → Output =>
        ¬ IsExtractor (Function.curry E) (Real.logb 2 K) ε).card : ℝ)
      ≤ ∑ S ∈ flats, ∑ T : Finset Output, ((bad S T).card : ℝ) := hcard_le
    _ ≤ ∑ _S ∈ flats, ∑ _T : Finset Output,
          (2 * (Fintype.card Output : ℝ) ^ (Fintype.card Input * Fintype.card Seed) *
            Real.exp (-2 * ε ^ 2 * ((K * Fintype.card Seed : ℕ) : ℝ))) := by
        refine Finset.sum_le_sum fun S hS_mem => Finset.sum_le_sum fun T _ => ?_
        have hS : S.card = K := (Finset.mem_powersetCard.mp hS_mem).2
        simp only [bad, hS, ↓reduceDIte]
        exact card_bad_extractors_fixed_le hK hε S hS T
    _ = (flats.card : ℝ) * (Fintype.card (Finset Output) : ℝ) *
          (2 * (Fintype.card Output : ℝ) ^ (Fintype.card Input * Fintype.card Seed) *
            Real.exp (-2 * ε ^ 2 * ((K * Fintype.card Seed : ℕ) : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = 2 * (((Fintype.card Input).choose K : ℕ) : ℝ) * (2 ^ Fintype.card Output : ℝ) *
          (Fintype.card Output : ℝ) ^ (Fintype.card Input * Fintype.card Seed) *
          Real.exp (-2 * ε ^ 2 * ((K * Fintype.card Seed : ℕ) : ℝ)) := by
        have hflats : flats.card = (Fintype.card Input).choose K := by
          simp [flats, Finset.card_powersetCard]
        have hTcard : (Fintype.card (Finset Output) : ℝ) = (2 ^ Fintype.card Output : ℝ) := by
          rw [Fintype.card_finset]
          push_cast
          rfl
        rw [hflats, hTcard]
        ring

/-- **Probabilistic-method existence of seeded extractors on finite types.** Whenever the union
bound factor `2 * C(|Input|, K) * 2^|Output| * exp (-2 ε² K |Seed|)` is strictly less than `1`,
there exists a `(log₂ K, ε)`-extractor `Input → Seed → Output`. -/
theorem exists_isExtractor_of_mul_exp_lt_one
    {Input Seed Output : Type*} [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {K : ℕ} (hK : K ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hparam : 2 * (((Fintype.card Input).choose K : ℕ) : ℝ) * (2 ^ Fintype.card Output : ℝ) *
      Real.exp (-2 * ε ^ 2 * ((K * Fintype.card Seed : ℕ) : ℝ)) < 1) :
    ∃ ext : Input → Seed → Output, IsExtractor ext (Real.logb 2 K) ε := by
  classical
  by_contra h
  push Not at h
  let bad : Finset (Input × Seed → Output) :=
    Finset.univ.filter fun E => ¬ IsExtractor (Function.curry E) (Real.logb 2 K) ε
  have hbad_eq : bad = Finset.univ := by
    ext E
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact h (Function.curry E)
  have hcard : (bad.card : ℝ) =
      (Fintype.card Output : ℝ) ^ (Fintype.card Input * Fintype.card Seed) := by
    rw [hbad_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_prod]
    push_cast
    rfl
  have hbound := card_not_isExtractor_le (Input := Input) (Seed := Seed) (Output := Output) hK hε
  have hpos : (0 : ℝ) <
      (Fintype.card Output : ℝ) ^ (Fintype.card Input * Fintype.card Seed) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hlt : (bad.card : ℝ) <
      (Fintype.card Output : ℝ) ^ (Fintype.card Input * Fintype.card Seed) := by
    calc
      (bad.card : ℝ)
        ≤ 2 * (((Fintype.card Input).choose K : ℕ) : ℝ) * (2 ^ Fintype.card Output : ℝ) *
            (Fintype.card Output : ℝ) ^ (Fintype.card Input * Fintype.card Seed) *
            Real.exp (-2 * ε ^ 2 * ((K * Fintype.card Seed : ℕ) : ℝ)) := hbound
      _ = (2 * (((Fintype.card Input).choose K : ℕ) : ℝ) * (2 ^ Fintype.card Output : ℝ) *
            Real.exp (-2 * ε ^ 2 * ((K * Fintype.card Seed : ℕ) : ℝ))) *
            (Fintype.card Output : ℝ) ^ (Fintype.card Input * Fintype.card Seed) := by ring
      _ < 1 * (Fintype.card Output : ℝ) ^ (Fintype.card Input * Fintype.card Seed) :=
            mul_lt_mul_of_pos_right hparam hpos
      _ = (Fintype.card Output : ℝ) ^ (Fintype.card Input * Fintype.card Seed) := one_mul _
  linarith

/-- **Existence of optimal bit-string extractors.** For `k ≤ n`, `0 < ε`, and parameters
satisfying `(2^k * n + 2^m + 1) * log 2 < 2 ε² * 2^(k + d)`, there exists a `(k, ε)`-extractor
`BitString n → BitString d → BitString m`. -/
theorem exists_optimal_bitString_extractor {n d m k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hparam : ((2 ^ k * n + 2 ^ m + 1 : ℕ) : ℝ) * Real.log 2 <
      2 * ε ^ 2 * (2 ^ (k + d) : ℝ)) :
    ∃ ext : BitString n → BitString d → BitString m, IsExtractor ext (k : ℝ) ε := by
  have hlog : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
  rw [← hlog]
  refine exists_isExtractor_of_mul_exp_lt_one (K := 2 ^ k) (pow_ne_zero k two_ne_zero) hε ?_
  rw [BitString.card, BitString.card, BitString.card]
  have hchoose : (((2 ^ n).choose (2 ^ k) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 ^ k * n) := by
    calc
      (((2 ^ n).choose (2 ^ k) : ℕ) : ℝ)
        ≤ ((2 ^ n : ℕ) : ℝ) ^ (2 ^ k) / (((2 ^ k).factorial : ℕ) : ℝ) :=
          Nat.choose_le_pow_div (2 ^ k) (2 ^ n)
      _ ≤ ((2 ^ n : ℕ) : ℝ) ^ (2 ^ k) :=
          div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (2 ^ k))
      _ = ((2 : ℝ) ^ n) ^ (2 ^ k) := by push_cast; rfl
      _ = (2 : ℝ) ^ (2 ^ k * n) := by rw [← pow_mul, mul_comm]
  have h1 : 2 * (((2 ^ n).choose (2 ^ k) : ℕ) : ℝ) * (2 ^ (2 ^ m) : ℝ) ≤
      (2 : ℝ) ^ (2 ^ k * n + 2 ^ m + 1) := by
    have hpow : 2 * (2 : ℝ) ^ (2 ^ k * n) * (2 ^ (2 ^ m) : ℝ) =
        (2 : ℝ) ^ (2 ^ k * n + 2 ^ m + 1) := by
      rw [pow_add, pow_add, pow_one]; ring
    rw [← hpow]
    gcongr
  have h2 : (2 : ℝ) ^ (2 ^ k * n + 2 ^ m + 1) =
      Real.exp (((2 ^ k * n + 2 ^ m + 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hkd : ((2 ^ k * 2 ^ d : ℕ) : ℝ) = (2 ^ (k + d) : ℝ) := by
    rw [← pow_add]; push_cast; rfl
  rw [hkd]
  calc
    2 * (((2 ^ n).choose (2 ^ k) : ℕ) : ℝ) * (2 ^ (2 ^ m) : ℝ) *
        Real.exp (-2 * ε ^ 2 * (2 ^ (k + d) : ℝ))
      ≤ (2 : ℝ) ^ (2 ^ k * n + 2 ^ m + 1) *
          Real.exp (-2 * ε ^ 2 * (2 ^ (k + d) : ℝ)) := by gcongr
    _ = Real.exp (((2 ^ k * n + 2 ^ m + 1 : ℕ) : ℝ) * Real.log 2) *
          Real.exp (-2 * ε ^ 2 * (2 ^ (k + d) : ℝ)) := by rw [h2]
    _ = Real.exp (((2 ^ k * n + 2 ^ m + 1 : ℕ) : ℝ) * Real.log 2 +
          (-2 * ε ^ 2 * (2 ^ (k + d) : ℝ))) := by rw [← Real.exp_add]
    _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)

/-- **Optimal extractors with output length equal to min-entropy.** Whenever `0 < ε` and the seed
length satisfies `(n + 2) / ε² ≤ 2^d`, there exists a `(k, ε)`-extractor extracting `k` bits from
`n`-bit sources using `d` seed bits. -/
theorem exists_optimal_bitString_extractor_eq {n d k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hd : ((n + 2 : ℕ) : ℝ) / ε ^ 2 ≤ (2 ^ d : ℝ)) :
    ∃ ext : BitString n → BitString d → BitString k, IsExtractor ext (k : ℝ) ε := by
  refine exists_optimal_bitString_extractor hε ?_
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h1 : 2 ^ k * n + 2 ^ k + 1 ≤ 2 ^ k * (n + 2) := by
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    linarith
  have h1R : ((2 ^ k * n + 2 ^ k + 1 : ℕ) : ℝ) ≤ (2 ^ k : ℝ) * ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have hd' : ((n + 2 : ℕ) : ℝ) ≤ ε ^ 2 * (2 ^ d : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hd
    linarith
  have hpos1 : (0 : ℝ) < ((2 ^ k * n + 2 ^ k + 1 : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ε ^ 2 * (2 ^ (k + d) : ℝ) := by positivity
  calc
    ((2 ^ k * n + 2 ^ k + 1 : ℕ) : ℝ) * Real.log 2
      < ((2 ^ k * n + 2 ^ k + 1 : ℕ) : ℝ) * 1 := by gcongr
    _ = ((2 ^ k * n + 2 ^ k + 1 : ℕ) : ℝ) := mul_one _
    _ ≤ (2 ^ k : ℝ) * ((n + 2 : ℕ) : ℝ) := h1R
    _ ≤ (2 ^ k : ℝ) * (ε ^ 2 * (2 ^ d : ℝ)) := by gcongr
    _ = ε ^ 2 * (2 ^ (k + d) : ℝ) := by rw [pow_add]; ring
    _ ≤ 2 * ε ^ 2 * (2 ^ (k + d) : ℝ) := by linarith

/-- Concrete non-vacuity witness: there exists a nontrivial `(1, 1/4)`-extractor from `2`-bit
sources with a `6`-bit seed to `1`-bit outputs. -/
theorem exists_nontrivial_bitString_extractor :
    ∃ ext : BitString 2 → BitString 6 → BitString 1, IsExtractor ext (1 : ℝ) (1 / 4 : ℝ) := by
  simpa using exists_optimal_bitString_extractor_eq (n := 2) (d := 6) (k := 1) (ε := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)

end ProbabilisticExistence

end Cslib.Probability
