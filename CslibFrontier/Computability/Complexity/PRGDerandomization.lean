/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CslibFrontier Contributors
-/

module

public import CslibFrontier.Init
public import Cslib.Crypto.Primitives.PRG.Defs
public import CslibFrontier.Probability.Extractor.Sampler
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-domain derandomization via pseudorandom generators and samplers

Deterministic enumeration over the seeds of a pseudorandom generator, a hitting-set generator, or
an averaging sampler converts randomized decision procedures into deterministic ones or amplifies
their success probability.

* **Two-sided error derandomization**: if a randomized decider `D : Input → Rand → Bool` computes
  `P : Input → Bool` with two-sided error at most `α`, and a generator `G : Seed → Rand` fools
  `D x` within `ε` with `α + ε < 1 / 2`, then deterministic majority voting over `Seed` computes
  `P x` with zero error (`Cslib.Complexity.majorityVote_eq_of_abs_sub_le`,
  `Cslib.Complexity.majorityVote_eq_of_advantage_le`).
* **One-sided error derandomization**: if `D` has one-sided error at most `α` and `G` fools `D x`
  within `ε` with `α + ε < 1`, then existential seed search computes `P x` with zero error
  (`Cslib.Complexity.existsVote_eq_of_advantage_le`).
* **Randomness-efficient error reduction**: using a `(δ, ε)`-averaging sampler (or a
  `(k, ε)`-extractor) with `α + ε < 1 / 2`, majority voting over the sampled seeds fails on at
  most a `δ` fraction of witnesses (`Cslib.Complexity.toReal_toOuterMeasure_majorityVote_ne_le`,
  `Cslib.Complexity.toReal_toOuterMeasure_majorityVote_ne_lt_of_isExtractor`,
  `Cslib.Complexity.exists_witness_majorityVote_eq_of_isExtractor`).

## Main definitions

* `Cslib.Complexity.majorityVote`: deterministic majority vote over the outputs of a seed map.
* `Cslib.Complexity.existsVote`: deterministic existential search over the outputs of a seed map.

## Main results

* `Cslib.Complexity.majorityVote_eq_of_abs_sub_le`: zero-error majority derandomization.
* `Cslib.Complexity.majorityVote_eq_of_advantage_le`: majority derandomization from `Generator`
  advantage.
* `Cslib.Complexity.existsVote_eq_of_advantage_le`: one-sided error derandomization.
* `Cslib.Complexity.toReal_toOuterMeasure_majorityVote_ne_le`,
  `Cslib.Complexity.toReal_toOuterMeasure_majorityVote_ne_lt_of_isExtractor`: error reduction via
  averaging samplers and extractors.
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.Probability Cslib.Probability.PMF Cslib.Crypto.PRG Finset
open scoped BigOperators

/-- Deterministic majority vote of a Boolean predicate `D` over the image of a seed map `G`.
Returns `true` if strictly more than half of the seeds yield `true`. -/
def majorityVote {Seed Rand : Type*} [Fintype Seed] (G : Seed → Rand) (D : Rand → Bool) : Bool :=
  decide (Fintype.card Seed < 2 * #{s : Seed | D (G s) = true})

/-- Deterministic existential search of a Boolean predicate `D` over the image of a seed map `G`.
Returns `true` if at least one seed yields `true`. -/
def existsVote {Seed Rand : Type*} [Fintype Seed] (G : Seed → Rand) (D : Rand → Bool) : Bool :=
  decide (∃ s : Seed, D (G s) = true)

private theorem majorityVote_eq_of_abs_sub_le_aux {Rand Seed : Type*}
    [Fintype Rand] [Nonempty Rand] [Fintype Seed] [Nonempty Seed]
    (D : Rand → Bool) (P : Bool) (G : Seed → Rand) {α ε : ℝ} (hgap : α + ε < 1 / 2)
    (hD : ((uniformOfFintype Rand).toOuterMeasure {r | D r ≠ P}).toReal ≤ α)
    (hG : |((uniformOfFintype Seed).toOuterMeasure {s | D (G s) = true}).toReal -
      ((uniformOfFintype Rand).toOuterMeasure {r | D r = true}).toReal| ≤ ε) :
    majorityVote G D = P := by
  have hSeed_pos : (0 : ℝ) < Fintype.card Seed := Nat.cast_pos.mpr Fintype.card_pos
  have hG' := abs_sub_le_iff.mp hG
  cases hP : P
  · simp only [majorityVote, decide_eq_false_iff_not, not_lt]
    have hD' : ((uniformOfFintype Rand).toOuterMeasure {r | D r = true}).toReal ≤ α := by
      simpa [hP] using hD
    have hprob : ((uniformOfFintype Seed).toOuterMeasure {s | D (G s) = true}).toReal < 1 / 2 := by
      linarith [hG'.1, hD', hgap]
    rw [toOuterMeasure_uniformOfFintype_toReal, div_lt_div_iff₀ hSeed_pos (by norm_num)] at hprob
    simp only [Set.mem_ofPred_eq] at hprob
    have hnat : 2 * #{s : Seed | D (G s) = true} < Fintype.card Seed := by
      exact_mod_cast (by linarith :
        (2 : ℝ) * #{s : Seed | D (G s) = true} < Fintype.card Seed)
    omega
  · simp only [majorityVote, decide_eq_true_eq]
    have hD' : ((uniformOfFintype Rand).toOuterMeasure {r | D r ≠ true}).toReal ≤ α := by
      simpa [hP] using hD
    have hpart : ((uniformOfFintype Rand).toOuterMeasure {r | D r = true}).toReal +
        ((uniformOfFintype Rand).toOuterMeasure {r | D r ≠ true}).toReal = 1 := by
      simpa [Set.compl_def, ne_eq] using
        toOuterMeasure_toReal_add_compl (uniformOfFintype Rand) {r | D r = true}
    have hprob : 1 / 2 < ((uniformOfFintype Seed).toOuterMeasure {s | D (G s) = true}).toReal := by
      linarith [hG'.2, hD', hpart, hgap]
    rw [toOuterMeasure_uniformOfFintype_toReal, div_lt_div_iff₀ (by norm_num) hSeed_pos] at hprob
    simp only [Set.mem_ofPred_eq] at hprob
    exact_mod_cast (by linarith :
      (Fintype.card Seed : ℝ) < 2 * #{s : Seed | D (G s) = true})

/-- **Two-sided error derandomization**: if a randomized decider `D` computes `P` with two-sided
error at most `α` and `G` fools `D x` within `ε` where `α + ε < 1 / 2`, then majority voting
over `Seed` computes `P x` with zero error. -/
theorem majorityVote_eq_of_abs_sub_le {Input Rand Seed : Type*}
    [Fintype Rand] [Nonempty Rand] [Fintype Seed] [Nonempty Seed]
    (D : Input → Rand → Bool) (P : Input → Bool) (G : Seed → Rand) {α ε : ℝ}
    (hgap : α + ε < 1 / 2)
    (hD : ∀ x : Input, ((uniformOfFintype Rand).toOuterMeasure {r | D x r ≠ P x}).toReal ≤ α)
    (hG : ∀ x : Input,
      |((uniformOfFintype Seed).toOuterMeasure {s | D x (G s) = true}).toReal -
        ((uniformOfFintype Rand).toOuterMeasure {r | D x r = true}).toReal| ≤ ε)
    (x : Input) :
    majorityVote G (D x) = P x :=
  majorityVote_eq_of_abs_sub_le_aux (D x) (P x) G hgap (hD x) (hG x)

private theorem generator_advantage_pure_eq {Seed Rand : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Rand] [Nonempty Rand]
    (G : Generator Seed Rand) (D : Rand → Bool) :
    G.advantage (fun r => _root_.PMF.pure (D r)) =
      |((uniformOfFintype Seed).toOuterMeasure {s | D (G s) = true}).toReal -
        ((uniformOfFintype Rand).toOuterMeasure {r | D r = true}).toReal| := by
  rw [Generator.advantage, Generator.realExperiment, Generator.idealExperiment,
    Generator.outputDist, _root_.PMF.bind_map,
    show ((fun r => _root_.PMF.pure (D r)) ∘ ⇑G) = (_root_.PMF.pure ∘ fun s => D (G s)) from rfl,
    show (fun r => _root_.PMF.pure (D r)) = (_root_.PMF.pure ∘ D) from rfl,
    _root_.PMF.bind_pure_comp, _root_.PMF.bind_pure_comp,
    toReal_uniformOfFintype_map_apply_true, toReal_uniformOfFintype_map_apply_true,
    toOuterMeasure_uniformOfFintype_toReal, toOuterMeasure_uniformOfFintype_toReal,
    Finset.dens_eq_card_div_card, Finset.dens_eq_card_div_card]
  simp only [Set.mem_ofPred_eq]
  push_cast
  rfl

/-- **Two-sided error derandomization via `Generator`**: if `D` has two-sided error at most `α`
and `G : Generator Seed Rand` has advantage at most `ε` against `D x` with `α + ε < 1 / 2`,
then `majorityVote G (D x) = P x`. -/
theorem majorityVote_eq_of_advantage_le {Input Rand Seed : Type*}
    [Fintype Rand] [Nonempty Rand] [Fintype Seed] [Nonempty Seed]
    (D : Input → Rand → Bool) (P : Input → Bool) (G : Generator Seed Rand) {α ε : ℝ}
    (hgap : α + ε < 1 / 2)
    (hD : ∀ x : Input, ((uniformOfFintype Rand).toOuterMeasure {r | D x r ≠ P x}).toReal ≤ α)
    (hG : ∀ x : Input, G.advantage (fun r => _root_.PMF.pure (D x r)) ≤ ε)
    (x : Input) :
    majorityVote G (D x) = P x := by
  refine majorityVote_eq_of_abs_sub_le D P G hgap hD (fun y => ?_) x
  rw [← generator_advantage_pure_eq G (D y)]
  exact hG y

/-- **One-sided error derandomization via `Generator`**: if `D` never accepts when `P x = false`
and errs with probability at most `α` when `P x = true`, and `G` has advantage at most `ε`
against `D x` with `α + ε < 1`, then `existsVote G (D x) = P x`. -/
theorem existsVote_eq_of_advantage_le {Input Rand Seed : Type*}
    [Fintype Rand] [Nonempty Rand] [Fintype Seed] [Nonempty Seed]
    (D : Input → Rand → Bool) (P : Input → Bool) (G : Generator Seed Rand) {α ε : ℝ}
    (hgap : α + ε < 1)
    (hfalse : ∀ x r, P x = false → D x r = false)
    (htrue : ∀ x, P x = true →
      ((uniformOfFintype Rand).toOuterMeasure {r | D x r = false}).toReal ≤ α)
    (hG : ∀ x : Input, G.advantage (fun r => _root_.PMF.pure (D x r)) ≤ ε)
    (x : Input) :
    existsVote G (D x) = P x := by
  cases hP : P x
  · simp only [existsVote, decide_eq_false_iff_not, not_exists]
    intro s
    rw [hfalse x (G s) hP]
    decide
  · simp only [existsVote, decide_eq_true_eq]
    have hpart : ((uniformOfFintype Rand).toOuterMeasure {r | D x r = true}).toReal +
        ((uniformOfFintype Rand).toOuterMeasure {r | D x r = false}).toReal = 1 := by
      have hcompl : {r : Rand | D x r = false} = {r : Rand | D x r = true}ᶜ := by
        ext r
        cases D x r <;> simp
      rw [hcompl]
      exact toOuterMeasure_toReal_add_compl (uniformOfFintype Rand) {r | D x r = true}
    have hadv := hG x
    rw [generator_advantage_pure_eq] at hadv
    have hle := (abs_sub_le_iff.mp hadv).2
    have hpos : 0 < ((uniformOfFintype Seed).toOuterMeasure {s | D x (G s) = true}).toReal := by
      linarith [htrue x hP]
    rw [toOuterMeasure_uniformOfFintype_toReal] at hpos
    simp only [Set.mem_ofPred_eq] at hpos
    have hcard_pos : 0 < #{s : Seed | D x (G s) = true} := by
      have hSeed : (0 : ℝ) < Fintype.card Seed := Nat.cast_pos.mpr Fintype.card_pos
      have : (0 : ℝ) < #{s : Seed | D x (G s) = true} := by
        by_contra! h0
        have hdiv : (#{s : Seed | D x (G s) = true} : ℝ) / Fintype.card Seed ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg h0 hSeed.le
        linarith
      exact_mod_cast this
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨s, by simpa using hs⟩

/-- **Randomness-efficient error reduction via averaging samplers**: if `S` is a
`(δ, ε)`-averaging sampler and `D` computes `b` with two-sided error at most `α` where
`α + ε < 1 / 2`, then `majorityVote (S w) D` errs for at most a `δ` fraction of witnesses `w`. -/
theorem toReal_toOuterMeasure_majorityVote_ne_le {Witness Seed Rand : Type*}
    [Fintype Witness] [Nonempty Witness] [Fintype Seed] [Nonempty Seed]
    [Fintype Rand] [Nonempty Rand]
    {S : Witness → Seed → Rand} {δ ε α : ℝ} (hS : IsAveragingSampler S δ ε)
    (D : Rand → Bool) (b : Bool) (hgap : α + ε < 1 / 2)
    (hD : ((uniformOfFintype Rand).toOuterMeasure {r | D r ≠ b}).toReal ≤ α) :
    ((uniformOfFintype Witness).toOuterMeasure {w | majorityVote (S w) D ≠ b}).toReal ≤ δ := by
  let f : Rand → ℝ := fun r => if D r = true then 1 else 0
  have hf : ∀ r, f r ∈ Set.Icc 0 1 := fun r => by
    by_cases hr : D r = true <;> simp [f, hr]
  have hsub : {w : Witness | majorityVote (S w) D ≠ b} ⊆
      {w : Witness | ε ≤ |𝔼 s : Seed, f (S w s) - 𝔼 r : Rand, f r|} := by
    intro w hw
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    have hSeed_exp : 𝔼 s : Seed, f (S w s) =
        ((uniformOfFintype Seed).toOuterMeasure {s | D (S w s) = true}).toReal := by
      rw [toOuterMeasure_uniformOfFintype_toReal, Fintype.expect_eq_sum_div_card]
      congr 1
      simp [f, Finset.sum_boole]
    have hRand_exp : 𝔼 r : Rand, f r =
        ((uniformOfFintype Rand).toOuterMeasure {r | D r = true}).toReal := by
      rw [toOuterMeasure_uniformOfFintype_toReal, Fintype.expect_eq_sum_div_card]
      congr 1
      simp [f, Finset.sum_boole]
    rw [hSeed_exp, hRand_exp] at hlt
    exact hw (majorityVote_eq_of_abs_sub_le_aux D b (S w) hgap hD hlt.le)
  exact (toOuterMeasure_toReal_mono (uniformOfFintype Witness) hsub).trans (hS f hf)

/-- **Error reduction via extractors**: if `ext : Witness → Seed → Rand` is a `(k, ε)`-extractor,
`ε < δ`, and `α + δ < 1 / 2`, then `majorityVote (ext w) D ≠ b` holds on strictly fewer than a
`2 · 2 ^ k / |Witness|` fraction of witnesses `w`. -/
theorem toReal_toOuterMeasure_majorityVote_ne_lt_of_isExtractor {Witness Seed Rand : Type*}
    [Fintype Witness] [Nonempty Witness] [Fintype Seed] [Nonempty Seed]
    [Fintype Rand] [Nonempty Rand]
    {ext : Witness → Seed → Rand} {k ε δ α : ℝ} (hExt : IsExtractor ext k ε)
    (hδ : ε < δ) (D : Rand → Bool) (b : Bool) (hgap : α + δ < 1 / 2)
    (hD : ((uniformOfFintype Rand).toOuterMeasure {r | D r ≠ b}).toReal ≤ α) :
    ((uniformOfFintype Witness).toOuterMeasure {w | majorityVote (ext w) D ≠ b}).toReal <
      2 * (2 : ℝ) ^ k / Fintype.card Witness := by
  let f : Rand → ℝ := fun r => if D r = true then 1 else 0
  have hf : ∀ r, f r ∈ Set.Icc 0 1 := fun r => by
    by_cases hr : D r = true <;> simp [f, hr]
  have hsub : {w : Witness | majorityVote (ext w) D ≠ b} ⊆
      {w : Witness | δ ≤ |𝔼 s : Seed, f (ext w s) - 𝔼 r : Rand, f r|} := by
    intro w hw
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    have hSeed_exp : 𝔼 s : Seed, f (ext w s) =
        ((uniformOfFintype Seed).toOuterMeasure {s | D (ext w s) = true}).toReal := by
      rw [toOuterMeasure_uniformOfFintype_toReal, Fintype.expect_eq_sum_div_card]
      congr 1
      simp [f, Finset.sum_boole]
    have hRand_exp : 𝔼 r : Rand, f r =
        ((uniformOfFintype Rand).toOuterMeasure {r | D r = true}).toReal := by
      rw [toOuterMeasure_uniformOfFintype_toReal, Fintype.expect_eq_sum_div_card]
      congr 1
      simp [f, Finset.sum_boole]
    rw [hSeed_exp, hRand_exp] at hlt
    exact hw (majorityVote_eq_of_abs_sub_le_aux D b (ext w) hgap hD hlt.le)
  exact (toOuterMeasure_toReal_mono (uniformOfFintype Witness) hsub).trans_lt
    (hExt.toReal_toOuterMeasure_bad_sampler_lt hδ f hf)

/-- Existence of a derandomizing witness from an extractor: if `2 · 2 ^ k ≤ |Witness|`,
`ext` is a `(k, ε)`-extractor with `ε < δ` and `α + δ < 1 / 2`, then at least one witness `w`
makes `majorityVote (ext w) D = b`. -/
theorem exists_witness_majorityVote_eq_of_isExtractor {Witness Seed Rand : Type*}
    [Fintype Witness] [Nonempty Witness] [Fintype Seed] [Nonempty Seed]
    [Fintype Rand] [Nonempty Rand]
    {ext : Witness → Seed → Rand} {k ε δ α : ℝ} (hExt : IsExtractor ext k ε)
    (hδ : ε < δ) (hW : 2 * (2 : ℝ) ^ k ≤ Fintype.card Witness)
    (D : Rand → Bool) (b : Bool) (hgap : α + δ < 1 / 2)
    (hD : ((uniformOfFintype Rand).toOuterMeasure {r | D r ≠ b}).toReal ≤ α) :
    ∃ w : Witness, majorityVote (ext w) D = b := by
  by_contra! hAll
  have hlt := toReal_toOuterMeasure_majorityVote_ne_lt_of_isExtractor hExt hδ D b hgap hD
  have hset : {w : Witness | majorityVote (ext w) D ≠ b} = Set.univ := by
    ext w
    simp [hAll w]
  rw [hset] at hlt
  have h1 : ((uniformOfFintype Witness).toOuterMeasure Set.univ).toReal = 1 := by simp
  have hWpos : (0 : ℝ) < Fintype.card Witness := Nat.cast_pos.mpr Fintype.card_pos
  have hle : 2 * (2 : ℝ) ^ k / Fintype.card Witness ≤ 1 := (div_le_one hWpos).mpr hW
  linarith

/-- Concrete non-vacuity witness for majority derandomization: a randomized decider with error
`1 / 5` on `Fin 5` is derandomized by a `Fin 4 → Fin 5` generator of advantage `1 / 5`. -/
theorem majorityVote_fin4_fin5_witness :
    majorityVote (Generator.mk fun s : Fin 4 => (⟨s.val, by omega⟩ : Fin 5))
      (fun r : Fin 5 => decide (r.val < 4)) = true := by
  refine majorityVote_eq_of_advantage_le
    (fun (_ : Unit) (r : Fin 5) => decide (r.val < 4)) (fun _ => true)
    (Generator.mk fun s : Fin 4 => (⟨s.val, by omega⟩ : Fin 5))
    (α := 1 / 5) (ε := 1 / 5) (by norm_num) (fun _ => ?_) (fun _ => ?_) ()
  · rw [toOuterMeasure_uniformOfFintype_toReal]
    have hcard : #{r : Fin 5 | decide (r.val < 4) ≠ true} = 1 := by decide
    simp only [Set.mem_ofPred_eq, ne_eq, Fintype.card_fin]
    rw [hcard]
    norm_num
  · rw [generator_advantage_pure_eq, toOuterMeasure_uniformOfFintype_toReal,
      toOuterMeasure_uniformOfFintype_toReal]
    have hc1 : #{s : Fin 4 | decide (s.val < 4) = true} = 4 := by decide
    have hc2 : #{r : Fin 5 | decide (r.val < 4) = true} = 4 := by decide
    simp only [Set.mem_ofPred_eq, Generator.coe_mk, Fintype.card_fin]
    rw [hc1, hc2]
    norm_num

end Cslib.Complexity
