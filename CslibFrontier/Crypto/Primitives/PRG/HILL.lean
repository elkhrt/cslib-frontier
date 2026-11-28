/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.GoldreichLevin.Decoding
public import CslibFrontier.Crypto.Computational.GoldreichLevin.HardCore
public import CslibFrontier.Crypto.Computational.HardCore
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.Prediction
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Game.StatisticalIndistinguishability
public import CslibFrontier.Crypto.Primitives.PRG.NextBit
public import CslibFrontier.Languages.Probabilistic.LinearHash
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.PairwiseIndependentHash
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import CslibFrontier.Probability.UniformNat
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Crypto.Computational.Hybrid.Sequence
import CslibFrontier.Crypto.Computational.OneWayToPRG
import CslibFrontier.Crypto.Computational.PRGToOneWay
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Crypto.Computational.Stretch
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.Extractor.LeftoverHash
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Computational pseudoentropy, next-bit unpredictability, and PRG construction

This module develops five tightly linked foundations of pseudorandomness and computational
entropy in the uniform strict-PPT and finite-distribution frameworks:

1. **Concrete computational indistinguishability of distributions** (`IndistinguishableOn`),
   including closure under Markov-kernel postprocessing, statistical closeness, multi-hop hybrid
   telescoping, and exact identification with finite PRG security
   (`Cslib.Crypto.PRG.Generator.Secure`).
2. **Yao's uniform strict-PPT equivalence between pseudorandomness and next-bit
   unpredictability**: an ensemble of polynomial-time length-`ℓ n` bit strings is computationally
   indistinguishable from uniform if and only if no uniform strict-PPT next-bit predictor can guess
   a uniformly random bit position from its prefix with non-negligible advantage
   (`computationallyIndistinguishable_uniformList_iff_nextBitUnpredictable`,
   `pseudorandomGenerator_iff_nextBitUnpredictable`). Both reductions are explicit uniform
   strict-PPT programs with certified polynomial-time bounds.
3. **Goldreich–Levin inner-product extraction**: two-sided list decoding for predictors with
   arbitrary signed or anticorrelated parity bias (`twoSidedDecode`), together with exact
   min-entropy accounting showing that appending a hard-core bit—in particular the Goldreich–Levin
   inner-product predicate of any one-way function—yields a strict one-bit gain in computational
   pseudoentropy.
4. **HILL computational pseudoentropy**: both concrete (`HasConcreteHILLPseudoentropy`) and
   asymptotic uniform strict-PPT (`HasHILLPseudoentropy`, `HasFixedLengthHILLPseudoentropy`),
   length-filtering of arbitrary witnesses at a cost of at most one bit of min-entropy
   (`HasHILLPseudoentropy.toFixedLength`), exact product and concatenation additivity of
   min-entropy, repetition amplification of HILL pseudoentropy for samplable witnesses, strict
   separation from real min-entropy, and impossibility for efficiently computable deterministic
   ensembles.
5. **Pairwise-independent and leftover-hash extraction stretching HILL pseudoentropy into a
   length-expanding PRG**: every pairwise-independent hash family is two-universal and hence a
   strong extractor; applying linear-hash extraction to any polynomial-time generator whose output
   has HILL pseudoentropy exceeding the target output length plus superlogarithmic extraction
   slack produces a strictly length-expanding uniform strict-PPT PRG
   (`hillExtractFamily_indistinguishable`, `exists_pseudorandomGenerator_of_hillPseudoentropy`),
   completing a four-way equivalence between one-way functions, pseudorandom generators, uniform
   next-bit unpredictable expanding generators, and generators with super-seed HILL pseudoentropy.

## Main definitions

* `Cslib.Crypto.PRG.HILL.IndistinguishableOn`: concrete indistinguishability against a class of
  randomized tests.
* `Cslib.Crypto.PRG.HILL.NextBitPredictor`, `Cslib.Crypto.PRG.HILL.IsPPTNextBitPredictor`,
  `Cslib.Crypto.PRG.HILL.nextBitGameAt`, `Cslib.Crypto.PRG.HILL.uniformNextBitGame`,
  `Cslib.Crypto.PRG.HILL.UniformNextBitUnpredictable`: uniform strict-PPT next-bit prediction.
* `Cslib.Crypto.PRG.HILL.yaoPredictor`, `Cslib.Crypto.PRG.HILL.nextBitDistinguisher`: explicit
  uniform strict-PPT reductions between distinguishers and next-bit predictors.
* `Cslib.Crypto.PRG.HILL.twoSidedDecode`: two-sided Goldreich–Levin list decoding.
* `Cslib.Crypto.PRG.HILL.HasConcreteHILLPseudoentropy`,
  `Cslib.Crypto.PRG.HILL.HasHILLPseudoentropy`,
  `Cslib.Crypto.PRG.HILL.HasFixedLengthHILLPseudoentropy`: concrete and asymptotic HILL
  computational pseudoentropy.
* `Cslib.Crypto.PRG.HILL.hillExtractFamily`: explicit polynomial-time leftover-hash extraction
  from a generator with HILL pseudoentropy.

## Main results

* `Cslib.Crypto.PRG.HILL.IndistinguishableOn.hybrid`: concrete multi-hop hybrid inequality.
* `Cslib.Crypto.PRG.HILL.computationallyIndistinguishable_uniformList_iff_nextBitUnpredictable`,
  `Cslib.Crypto.PRG.HILL.pseudorandomGenerator_iff_nextBitUnpredictable`: Yao's uniform
  strict-PPT equivalence between pseudorandomness and next-bit unpredictability.
* `Cslib.Crypto.PRG.HILL.twoSidedDecode_failure_le`: quantitative two-sided Goldreich–Levin list
  decoding bound.
* `Cslib.Crypto.PRG.HILL.goldreichLevin_hasFixedLengthHILLPseudoentropy`: one-bit HILL
  pseudoentropy gain from Goldreich–Levin on any one-way function.
* `Cslib.Crypto.PRG.HILL.HasHILLPseudoentropy.toFixedLength`: restricting a HILL witness to the
  declared word length loses at most one bit of min-entropy.
* `Cslib.Crypto.PRG.HILL.isTwoUniversal_of_isPairwiseIndependentHash`,
  `Cslib.Crypto.PRG.HILL.leftover_hash_of_isPairwiseIndependentHash`: pairwise-independent hash
  families are two-universal strong extractors.
* `Cslib.Crypto.PRG.HILL.HasConcreteHILLPseudoentropy.leftover_hash_extract`: concrete extraction
  from concrete HILL pseudoentropy.
* `Cslib.Crypto.PRG.HILL.hillExtractFamily_indistinguishable`,
  `Cslib.Crypto.PRG.HILL.exists_pseudorandomGenerator_of_hillPseudoentropy`: leftover-hash
  extraction stretches HILL pseudoentropy into a length-expanding uniform strict-PPT PRG.
* `Cslib.Crypto.PRG.HILL.oneWay_prg_nextBit_hill_equivalences`: equivalence of one-way functions,
  pseudorandom generators, uniform next-bit unpredictable expanding generators, and generators
  with super-seed HILL pseudoentropy.
-/

@[expose] public section

namespace Cslib.Crypto.PRG.HILL

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString
open Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability

/-! ### : Concrete computational indistinguishability of ensembles -/

section ConcreteIndistinguishability

/-- The Boolean game advantage is bounded by statistical distance on `PMF Bool`. -/
private theorem coe_advantage_le_dist (g₁ g₂ : Game) :
    (Game.advantage g₁ g₂ : ℝ) ≤ dist g₁ g₂ := by
  have hclose : CloseTo g₁ g₂ (Real.toNNReal (dist g₁ g₂)) := by
    refine closeTo_of_dist_le ?_
    rw [Real.coe_toNNReal _ dist_nonneg]
  have hadv : Game.advantage g₁ g₂ ≤ Real.toNNReal (dist g₁ g₂) :=
    Game.closeTo_iff_advantage_le.mp hclose
  have hreal : (Game.advantage g₁ g₂ : ℝ) ≤ (Real.toNNReal (dist g₁ g₂) : ℝ) := by
    exact_mod_cast hadv
  simpa only [Real.coe_toNNReal _ dist_nonneg] using hreal

/-- Concrete computational indistinguishability of two distributions `p, q : PMF α` against
an admissible class `D` of randomized Boolean tests with error bound `ε`. -/
def IndistinguishableOn {α : Type*} (p q : PMF α) (D : (α → PMF Bool) → Prop) (ε : ℝ) : Prop :=
  ∀ d, D d → (Game.advantage (p.bind d) (q.bind d) : ℝ) ≤ ε

/-- Every distribution is `0`-indistinguishable from itself against any test class. -/
theorem IndistinguishableOn.refl {α : Type*} (p : PMF α) (D : (α → PMF Bool) → Prop) :
    IndistinguishableOn p p D 0 := fun d _ => by
  simp

/-- Concrete computational indistinguishability is symmetric. -/
theorem IndistinguishableOn.symm {α : Type*} {p q : PMF α} {D : (α → PMF Bool) → Prop} {ε : ℝ}
    (h : IndistinguishableOn p q D ε) : IndistinguishableOn q p D ε := fun d hd => by
  rw [Game.advantage_comm]
  exact h d hd

/-- Concrete computational indistinguishability is transitive with additive error bounds. -/
theorem IndistinguishableOn.trans {α : Type*} {p q r : PMF α} {D : (α → PMF Bool) → Prop}
    {ε₁ ε₂ : ℝ} (h₁ : IndistinguishableOn p q D ε₁) (h₂ : IndistinguishableOn q r D ε₂) :
    IndistinguishableOn p r D (ε₁ + ε₂) := fun d hd => by
  have htri : (Game.advantage (p.bind d) (r.bind d) : ℝ) ≤
      (Game.advantage (p.bind d) (q.bind d) : ℝ) +
        (Game.advantage (q.bind d) (r.bind d) : ℝ) := by
    exact_mod_cast Game.advantage_triangle (p.bind d) (q.bind d) (r.bind d)
  exact htri.trans (add_le_add (h₁ d hd) (h₂ d hd))

/-- Enlarging the error bound or restricting the test class preserves indistinguishability. -/
theorem IndistinguishableOn.mono {α : Type*} {p q : PMF α} {D D' : (α → PMF Bool) → Prop}
    {ε ε' : ℝ} (h : IndistinguishableOn p q D ε) (hD : ∀ d, D' d → D d) (hε : ε ≤ ε') :
    IndistinguishableOn p q D' ε' :=
  fun d hd => (h d (hD d hd)).trans hε

/-- Concrete multi-hop hybrid inequality: chaining `m` adjacent `ε`-indistinguishable hops
yields `(m * ε)`-indistinguishability between endpoints. -/
theorem IndistinguishableOn.hybrid {α : Type*} (H : ℕ → PMF α) (D : (α → PMF Bool) → Prop)
    (m : ℕ) {ε : ℝ} (hstep : ∀ i < m, IndistinguishableOn (H i) (H (i + 1)) D ε) :
    IndistinguishableOn (H 0) (H m) D (m * ε) := by
  induction m with
  | zero =>
    simpa using IndistinguishableOn.refl (H 0) D
  | succ k ih =>
    have hprev := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hlast := hstep k (Nat.lt_succ_self k)
    have hcomb := hprev.trans hlast
    have hmul : ((k + 1 : ℕ) : ℝ) * ε = (k : ℝ) * ε + ε := by
      push_cast
      ring
    rwa [hmul]

/-- Markov-kernel postprocessing pulls back concrete indistinguishability along a kernel `K`. -/
theorem IndistinguishableOn.postprocess {α β : Type*} {p q : PMF α}
    {D : (α → PMF Bool) → Prop} {D' : (β → PMF Bool) → Prop} {ε : ℝ}
    (h : IndistinguishableOn p q D ε) (K : α → PMF β)
    (hclosed : ∀ d, D' d → D (fun x => (K x).bind d)) :
    IndistinguishableOn (p.bind K) (q.bind K) D' ε := fun d hd => by
  rw [PMF.bind_bind, PMF.bind_bind]
  exact h (fun x => (K x).bind d) (hclosed d hd)

/-- Statistical distance bounds concrete indistinguishability against arbitrary randomized
tests. -/
theorem IndistinguishableOn.of_dist_le {α : Type*} [Fintype α] {p q : PMF α} {ε : ℝ}
    (h : dist p q ≤ ε) (D : (α → PMF Bool) → Prop) :
    IndistinguishableOn p q D ε := fun d _ =>
  (coe_advantage_le_dist (p.bind d) (q.bind d)).trans ((PMF.dist_bind_le p q d).trans h)

/-- Concrete PRG security is exact indistinguishability of `G.outputDist` from uniform. -/
theorem indistinguishableOn_uniform_iff_prgSecure {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : PRG.Generator Seed Output) (D : PRG.Adversary Output → Prop) (ε : ℝ≥0) :
    IndistinguishableOn G.outputDist (PMF.uniformOfFintype Output) D ε ↔ G.Secure D ε := by
  constructor <;> intro h d hd
  · rw [PRG.Generator.advantage_eq_game]
    exact h d hd
  · change (Game.advantage (G.realExperiment d) (PRG.Generator.idealExperiment d) : ℝ) ≤ ε
    rw [← PRG.Generator.advantage_eq_game]
    exact h d hd

/-- Re-index a fixed-length word distribution as a distribution on `BitString len`. -/
noncomputable def ofLengthSupport (dist : PMF (List Bool)) (len : ℕ) : PMF (BitString len) :=
  dist.map (BitString.ofList len)

/-- A word distribution supported on length-`len` words is recovered by mapping `List.ofFn`
over `ofLengthSupport`. -/
theorem map_ofFn_ofLengthSupport {dist : PMF (List Bool)} {len : ℕ}
    (hsupp : ∀ w ∈ dist.support, w.length = len) :
    (ofLengthSupport dist len).map List.ofFn = dist := by
  rw [ofLengthSupport, PMF.map_comp]
  trans dist.map id
  · refine PMF.map_congr_on_support dist _ _ fun w hw => ?_
    simp [BitString.ofFn_ofList (hsupp w hw)]
  · exact PMF.map_id dist

/-- Negligible finite-type statistical distance between fixed-length bit-string distributions
implies uniform computational indistinguishability of their list encodings. -/
theorem computationallyIndistinguishable_of_dist_le {len : ℕ → ℕ}
    {X Y : ∀ n, PMF (BitString (len n))} {ε : ℕ → ℝ≥0} (hε : Negligible ε)
    (hdist : ∀ n, dist (X n) (Y n) ≤ ε n) :
    ComputationallyIndistinguishable (fun n => (X n).map List.ofFn)
      (fun n => (Y n).map List.ofFn) := by
  have hstat : StatisticallyIndistinguishable (fun n => (X n).map List.ofFn)
      (fun n => (Y n).map List.ofFn) := by
    refine ⟨ε, hε, fun n => ?_⟩
    exact (closeTo_of_dist_le (hdist n)).map List.ofFn
  exact hstat.computationallyIndistinguishable

/-- Ensembles that eventually coincide are computationally indistinguishable. -/
theorem computationallyIndistinguishable_of_eventually_eq {X Y : ℕ → PMF (List Bool)}
    (heq : ∀ᶠ n in atTop, X n = Y n) : ComputationallyIndistinguishable X Y := by
  intro adversary _
  refine negligible_of_eventually_le negligible_zero ?_
  filter_upwards [heq] with n hn
  simp [hn]

end ConcreteIndistinguishability

/-! ### : Yao's uniform strict-PPT equivalence between pseudorandomness and
next-bit unpredictability
-/

section YaoNextBit

/-- Helper for subtracting `1 / 2` from a uniform average over `Fin m`. -/
private theorem sum_div_sub_half {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) :
    (∑ i : Fin m, f i) / (m : ℝ) - 1 / 2 = (∑ i : Fin m, (f i - 1 / 2)) / (m : ℝ) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hm']

/-- Reading bit `i` via `drop` and `headD` agrees with `List.getD`. -/
private theorem drop_headD_eq_getD (word : List Bool) (i : ℕ) :
    (word.drop i).headD false = word.getD i false := by
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

/-- Evaluating `List.getD` inside bounds recovers `List.getElem`. -/
private theorem list_getD_eq_getElem {l : List Bool} {i : ℕ} (h : i < l.length) :
    l.getD i false = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- A uniform next-bit predictor receives the unary security parameter `n`, the unary bit
position `i`, and the prefix of the first `i` bits, and outputs a randomized guess for bit `i`. -/
abbrev NextBitPredictor := ℕ → ℕ → List Bool → ProbComp Bool

/-- Uniform strict-PPT admissibility for a next-bit predictor: one uniform strict-PPT machine
reads `((1ⁿ, 1ⁱ), prefix)` and outputs a bit. -/
def IsPPTNextBitPredictor (P : NextBitPredictor) : Prop :=
  IsPPTOn (encPair (encPair encUnary encUnary) encBits) encBool (fun p => P p.1.1 p.1.2 p.2)

/-- Fixed-position next-bit prediction game for a word distribution `dist` at position `i`:
draw a sample `word ← dist`, feed its first `i` bits to `predictor`, and output `true` when the
guess matches bit `i`. -/
noncomputable def nextBitGameAt (dist : PMF (List Bool)) (i : ℕ)
    (predictor : List Bool → ProbComp Bool) : Game := do
  let word ← dist
  let guess ← ProbComp.eval (predictor (word.take i))
  return guess == word.getD i false

/-- Uniform random-position next-bit prediction game for an ensemble `X` of length-`length n`
words: draw a uniformly random position `i : Fin (length n)` and play `nextBitGameAt` at `i`
(returning a fair coin when `length n = 0`). -/
noncomputable def uniformNextBitGame (X : ℕ → PMF (List Bool)) (length : ℕ → ℕ)
    (P : NextBitPredictor) (n : ℕ) : Game :=
  if h : 0 < length n then
    letI : Nonempty (Fin (length n)) := ⟨⟨0, h⟩⟩
    (PMF.uniformOfFintype (Fin (length n))).bind fun i =>
      nextBitGameAt (X n) i.val (P n i.val)
  else
    PMF.uniformOfFintype Bool

/-- Uniform next-bit unpredictability: every uniform strict-PPT next-bit predictor has negligible
guessing advantage at a uniformly random bit position. -/
def UniformNextBitUnpredictable (X : ℕ → PMF (List Bool)) (length : ℕ → ℕ) : Prop :=
  ∀ P : NextBitPredictor, IsPPTNextBitPredictor P →
    Negligible (fun n => Game.guessingAdvantage (uniformNextBitGame X length P n))

/-- The `k`-th word hybrid: take the first `k` bits of a sample from `dist` and pad the
remaining `len - k` positions with independent uniform bits. -/
noncomputable def wordHybrid (dist : PMF (List Bool)) (len k : ℕ) : PMF (List Bool) := do
  let word ← dist
  let suffix ← BitString.uniformList (len - k)
  return word.take k ++ suffix

/-- Hybrid `0` is the uniform distribution on `len`-bit words. -/
@[simp] theorem wordHybrid_zero (dist : PMF (List Bool)) (len : ℕ) :
    wordHybrid dist len 0 = BitString.uniformList len := by
  simp only [wordHybrid, Nat.sub_zero, List.take_zero, List.nil_append, PMF.monad_bind_eq_bind,
    PMF.bind_const, PMF.monad_pure_eq_pure, PMF.bind_pure]

/-- Hybrid `len` equals `dist` whenever every word in the support of `dist` has length `len`. -/
theorem wordHybrid_self {dist : PMF (List Bool)} {len : ℕ}
    (hsupp : ∀ w ∈ dist.support, w.length = len) :
    wordHybrid dist len len = dist := by
  simp only [wordHybrid, Nat.sub_self, uniformList_zero, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.pure_bind, List.append_nil]
  trans dist.bind PMF.pure
  · refine PMF.bind_congr_on_support dist _ _ fun w hw => ?_
    rw [List.take_of_length_le (hsupp w hw).le]
  · exact PMF.bind_pure dist

/-- Uniform strict-PPT distinguisher built from a next-bit predictor `P`: sample a dyadic index
`i` covering `[0, length n)`, run `P n i` on the prefix `word.take i` when `i < length n` and
check equality with bit `i`, and output a fair coin on out-of-range padding indices. -/
noncomputable def nextBitDistinguisher (length : ℕ → ℕ) (P : NextBitPredictor) :
    Distinguisher := fun n word => do
  let i ← ProbComp.sampleDyadicIndex (length n)
  if i < length n then
    let guess ← P n i (word.take i)
    return guess == (word.drop i).headD false
  else
    ProbComp.uniform Bool

/-- The distinguisher built from a uniform strict-PPT next-bit predictor is uniform strict PPT. -/
@[program_certificate]
theorem isPPT_nextBitDistinguisher {length : ℕ → ℕ} {P : NextBitPredictor}
    (hlength : ComputableInPolyTime length encUnary encUnary)
    (hP : IsPPTNextBitPredictor P) :
    IsPPT encBool (nextBitDistinguisher length P) := by
  apply IsPPTOn.isPPT
  let eIn := encPair encUnary encBits
  let ePair := encPair eIn encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.1) ePair encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst eIn encUnary)
  have hw : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.2) ePair encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst eIn encUnary)
  have hi : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.2) ePair encUnary :=
    ComputableInPolyTime.snd eIn encUnary
  have htake : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.2.take p.2) ePair encBits :=
    ComputableInPolyTime.bitsTakeWithInput hw hi
  have hdrop : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.2.drop p.2) ePair encBits :=
    ComputableInPolyTime.bitsDropWithInput hw hi
  have hbit : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => (p.1.2.drop p.2).headD false)
      ePair encBool :=
    (ComputableInPolyTime.headD false).comp hdrop
  have hpred : IsPPTOn ePair encBool (fun p => P p.1.1 p.2 (p.1.2.take p.2)) :=
    hP.preprocess ((hn.prod hi).prod htake)
  have hcheck : IsPPTOn ePair encBool
      (fun p => do
        let guess ← P p.1.1 p.2 (p.1.2.take p.2)
        return guess == (p.1.2.drop p.2).headD false) := by
    have hmap : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × ℕ) × Bool => q.2 == (q.1.1.2.drop q.1.2).headD false)
        (encPair ePair encBool) encBool :=
      (ComputableInPolyTime.snd ePair encBool).beq
        (hbit.comp (ComputableInPolyTime.fst ePair encBool))
    simpa only [bind_pure_comp, Function.comp_def] using hpred.map_with hmap
  have hcond : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => decide (p.2 < length p.1.1))
      ePair encBool :=
    ComputableInPolyTime.unary_lt' hi (hlength.comp hn)
  have hbranch : IsPPTOn ePair encBool
      (fun p => if p.2 < length p.1.1 then do
          let guess ← P p.1.1 p.2 (p.1.2.take p.2)
          return guess == (p.1.2.drop p.2).headD false
        else ProbComp.uniform Bool) :=
    IsPPTOn.ite hcond hcheck (isPPTOn_uniform_bool ePair)
  have hidx : IsPPTOn eIn encUnary (fun p => ProbComp.sampleDyadicIndex (length p.1)) :=
    isPPTOn_sampleDyadicIndex (hlength.comp (ComputableInPolyTime.fst encUnary encBits))
  simpa only [nextBitDistinguisher, Function.comp_def] using hidx.bind_with hbranch

/-- Yao's uniform strict-PPT next-bit predictor built from a distinguisher `D`:
given `(n, i, pref)`, sample a fresh trial bit `r` and `length n - (i + 1)` uniform suffix bits,
run `D n` on `pref ++ r :: suf`, and output `r` on acceptance or `!r` on rejection. -/
noncomputable def yaoPredictor (length : ℕ → ℕ) (D : Distinguisher) : NextBitPredictor :=
  fun n i pref =>
    bitPredictor fun r => do
      let suf ← BitString.sampleList (length n - (i + 1))
      D n (pref ++ r :: suf)

/-- Yao's next-bit predictor built from a uniform strict-PPT distinguisher is uniform strict
PPT. -/
theorem isPPTNextBitPredictor_yaoPredictor {length : ℕ → ℕ} {D : Distinguisher}
    (hlength : ComputableInPolyTime length encUnary encUnary)
    (hD : IsPPT encBool D) :
    IsPPTNextBitPredictor (yaoPredictor length D) := by
  unfold IsPPTNextBitPredictor yaoPredictor
  let eIn := encPair (encPair encUnary encUnary) encBits
  let eTrial := encPair eIn encBool
  let eSuf := encPair eTrial encBits
  have hn : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × Bool => q.1.1.1)
      eTrial encUnary :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)).comp
      (ComputableInPolyTime.fst eIn encBool)
  have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × Bool => q.1.1.2)
      eTrial encUnary :=
    ((ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)).comp
      (ComputableInPolyTime.fst eIn encBool)
  have hpref : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × Bool => q.1.2)
      eTrial encBits :=
    (ComputableInPolyTime.snd (encPair encUnary encUnary) encBits).comp
      (ComputableInPolyTime.fst eIn encBool)
  have hr : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × Bool => q.2)
      eTrial encBool :=
    ComputableInPolyTime.snd eIn encBool
  have hsufLen : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × Bool => length q.1.1.1 - (q.1.1.2 + 1))
      eTrial encUnary :=
    ComputableInPolyTime.unary_sub.comp
      ((hlength.comp hn).prod (ComputableInPolyTime.unary_succ.comp hi))
  have hsample : IsPPTOn eTrial encBits
      (fun q => BitString.sampleList (length q.1.1.1 - (q.1.1.2 + 1))) :=
    isPPTOn_sampleList.preprocess hsufLen
  have hword : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × Bool) × List Bool =>
        p.1.1.2 ++ p.1.2 :: p.2) eSuf encBits :=
    ComputableInPolyTime.bitsAppend (hpref.comp (ComputableInPolyTime.fst eTrial encBits))
      (ComputableInPolyTime.bitsCons (hr.comp (ComputableInPolyTime.fst eTrial encBits))
        (ComputableInPolyTime.snd eTrial encBits))
  have hcall : IsPPTOn eSuf encBool
      (fun p => D p.1.1.1.1 (p.1.1.2 ++ p.1.2 :: p.2)) :=
    hD.on.preprocess ((hn.comp (ComputableInPolyTime.fst eTrial encBits)).prod hword)
  have htest : IsPPTOn eTrial encBool
      (fun q => do
        let suf ← BitString.sampleList (length q.1.1.1 - (q.1.1.2 + 1))
        D q.1.1.1 (q.1.2 ++ q.2 :: suf)) :=
    hsample.bind_with hcall
  exact isPPTOn_bitPredictor htest

/-- On a uniform word of length `len`, bit `i < len` is an independent fair coin given the
prefix of length `i`, so every predictor succeeds with probability `1 / 2`. -/
theorem nextBitGameAt_uniformList {len i : ℕ} (hi : i < len)
    (predictor : List Bool → ProbComp Bool) :
    nextBitGameAt (BitString.uniformList len) i predictor = PMF.uniformOfFintype Bool := by
  have hlen : len = i + (len - (i + 1) + 1) := by omega
  rw [hlen, nextBitGameAt, BitString.uniformList_add, BitString.uniformList_succ]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  trans (BitString.uniformList i).bind fun _ => PMF.uniformOfFintype Bool
  · refine PMF.bind_congr_on_support _ _ _ fun pref hpref => ?_
    have hplen : pref.length = i := BitString.length_of_mem_support_uniformList hpref
    have htake (b : Bool) (suf : List Bool) : (pref ++ b :: suf).take i = pref := by
      rw [← hplen, List.take_left]
    have hget (b : Bool) (suf : List Bool) : (pref ++ b :: suf).getD i false = b := by
      rw [← drop_headD_eq_getD, ← hplen, List.drop_left]
      rfl
    simp only [htake, hget, PMF.bind_const]
    rw [PMF.bind_comm]
    trans (ProbComp.eval (predictor pref)).bind fun _ => PMF.uniformOfFintype Bool
    · refine PMF.bind_congr_on_support _ _ _ fun g _ => ?_
      ext c
      simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_bool,
        Fintype.card_bool, Nat.cast_ofNat]
      cases g <;> cases c <;> simp
    · exact PMF.bind_const _ _
  · exact PMF.bind_const _ _

/-- On a uniform word of length `length n`, `nextBitDistinguisher` accepts with probability
`1 / 2`. -/
theorem distinguishingGame_uniformList_nextBitDistinguisher (length : ℕ → ℕ)
    (P : NextBitPredictor) (n : ℕ) :
    distinguishingGame (BitString.uniformList (length n)) (nextBitDistinguisher length P n) =
      PMF.uniformOfFintype Bool := by
  rw [distinguishingGame_eq_bind]
  simp only [nextBitDistinguisher, ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex,
    PMF.monad_bind_eq_bind]
  rw [PMF.bind_comm, PMF.bind_map]
  trans (PMF.uniformOfFintype (Fin (Probability.dyadicSize (length n)))).bind
      fun _ => PMF.uniformOfFintype Bool
  · refine PMF.bind_congr_on_support _ _ _ fun i _ => ?_
    simp only [Function.comp_apply]
    split_ifs with hi
    · simpa only [nextBitGameAt, drop_headD_eq_getD, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] using
        nextBitGameAt_uniformList hi (P n i.val)
    · simp [ProbComp.eval_uniform, PMF.bind_const]
  · exact PMF.bind_const _ _

/-- Relating the distinguishing advantage of `nextBitDistinguisher` on `X` against uniform to the
guessing advantage of `P` in `uniformNextBitGame`. -/
theorem advantage_nextBitDistinguisher_eq (X : ℕ → PMF (List Bool)) (length : ℕ → ℕ)
    (P : NextBitPredictor) {n : ℕ} (hlen : 0 < length n) :
    (Game.advantage (distinguishingGame (X n) (nextBitDistinguisher length P n))
      (distinguishingGame (BitString.uniformList (length n))
        (nextBitDistinguisher length P n)) : ℝ) =
      ((length n : ℝ) / (Probability.dyadicSize (length n) : ℝ)) *
        (Game.guessingAdvantage (uniformNextBitGame X length P n) : ℝ) := by
  rw [distinguishingGame_uniformList_nextBitDistinguisher, ← Game.guessingAdvantage,
    Game.coe_guessingAdvantage, Game.coe_guessingAdvantage]
  have hreal : distinguishingGame (X n) (nextBitDistinguisher length P n) =
      (PMF.uniformOfFintype (Fin (Probability.dyadicSize (length n)))).bind fun i =>
        if i.val < length n then nextBitGameAt (X n) i.val (P n i.val)
        else PMF.uniformOfFintype Bool := by
    rw [distinguishingGame_eq_bind]
    simp only [nextBitDistinguisher, ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex,
      PMF.monad_bind_eq_bind]
    rw [PMF.bind_comm, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun i _ => ?_
    simp only [Function.comp_apply]
    split_ifs with hi
    · simp only [nextBitGameAt, drop_headD_eq_getD, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    · simp [ProbComp.eval_uniform, PMF.bind_const]
  have hlt : length n ≤ Probability.dyadicSize (length n) := (Probability.lt_dyadicSize _).le
  have hDpos : (0 : ℝ) < Probability.dyadicSize (length n) := by
    exact_mod_cast Probability.dyadicSize_pos (length n)
  have hLpos : (0 : ℝ) < length n := by exact_mod_cast hlen
  let _ : Nonempty (Fin (length n)) := ⟨⟨0, hlen⟩⟩
  have hdyadic :
      (Game.succProbability (distinguishingGame (X n) (nextBitDistinguisher length P n)) : ℝ) -
          1 / 2 =
        (∑ i : Fin (length n),
          ((Game.succProbability (nextBitGameAt (X n) i.val (P n i.val)) : ℝ) - 1 / 2)) /
          (Probability.dyadicSize (length n) : ℝ) := by
    rw [hreal, Game.succProbability_uniform]
    simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin]
    rw [sum_div_sub_half (Probability.dyadicSize_pos (length n))]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      (Game.succProbability (if k < length n then nextBitGameAt (X n) k (P n k)
        else PMF.uniformOfFintype Bool) : ℝ) - 1 / 2),
      ← Finset.sum_range_add_sum_Ico _ hlt]
    have htail : ∑ k ∈ Finset.Ico (length n) (Probability.dyadicSize (length n)),
        ((Game.succProbability (if k < length n then nextBitGameAt (X n) k (P n k)
          else PMF.uniformOfFintype Bool) : ℝ) - 1 / 2) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hge : ¬ k < length n := Nat.not_lt.mpr (Finset.mem_Ico.mp hk).1
      simp [hge, Game.succProbability, ENNReal.toNNReal_ofNat]
    rw [htail, add_zero, Fin.sum_univ_eq_sum_range (fun k =>
      (Game.succProbability (nextBitGameAt (X n) k (P n k)) : ℝ) - 1 / 2)]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [Finset.mem_range.mp hk]
  have hunif :
      (Game.succProbability (uniformNextBitGame X length P n) : ℝ) - 1 / 2 =
        (∑ i : Fin (length n),
          ((Game.succProbability (nextBitGameAt (X n) i.val (P n i.val)) : ℝ) - 1 / 2)) /
          (length n : ℝ) := by
    simp only [uniformNextBitGame, dite_eq_left hlen]
    rw [Game.succProbability_uniform]
    simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin]
    exact sum_div_sub_half hlen _
  rw [hdyadic, hunif, abs_div, abs_div, abs_of_pos hDpos, abs_of_pos hLpos, div_mul_div_comm,
    mul_comm (length n : ℝ), mul_div_mul_right _ _ hLpos.ne']

/-- The next-bit bias of `yaoPredictor` at position `i < length n` equals the `i`-th hybrid gap
between `wordHybrid (X n) (length n) (i + 1)` and `wordHybrid (X n) (length n) i`. -/
theorem succProbability_nextBitGameAt_yaoPredictor {X : ℕ → PMF (List Bool)} {length : ℕ → ℕ}
    (hsupp : ∀ n w, w ∈ (X n).support → w.length = length n) (D : Distinguisher)
    {n i : ℕ} (hi : i < length n) :
    (Game.succProbability (nextBitGameAt (X n) i (yaoPredictor length D n i)) : ℝ) - 1 / 2 =
      (Game.succProbability
          (distinguishingGame (wordHybrid (X n) (length n) (i + 1)) (D n)) : ℝ) -
        (Game.succProbability
          (distinguishingGame (wordHybrid (X n) (length n) i) (D n)) : ℝ) := by
  let Xf : PMF (BitString (length n)) := ofLengthSupport (X n) (length n)
  have hXf : Xf.map List.ofFn = X n := map_ofFn_ofLengthSupport (hsupp n)
  have hbind_sum (g : List Bool → Game) :
      (Game.succProbability ((X n).bind g) : ℝ) =
        ∑ w : BitString (length n),
          (Xf w).toReal * (Game.succProbability (g (List.ofFn w)) : ℝ) := by
    rw [← hXf, PMF.bind_map, Game.coe_succProbability, PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [Game.coe_succProbability]
  have hleft :
      (Game.succProbability (nextBitGameAt (X n) i (yaoPredictor length D n i)) : ℝ) - 1 / 2 =
        ∑ w : BitString (length n), (Xf w).toReal *
          ((Game.succProbability
              ((ProbComp.eval (yaoPredictor length D n i ((List.ofFn w).take i))).map
                fun g => g == (List.ofFn w).getD i false) : ℝ) - 1 / 2) := by
    have hgame : nextBitGameAt (X n) i (yaoPredictor length D n i) =
        (X n).bind fun word => (ProbComp.eval (yaoPredictor length D n i (word.take i))).map
          fun g => g == word.getD i false := by
      simp [nextBitGameAt, PMF.map, Function.comp_def]
    rw [hgame, hbind_sum]
    calc
      (∑ w : BitString (length n), (Xf w).toReal *
          (Game.succProbability
            ((ProbComp.eval (yaoPredictor length D n i ((List.ofFn w).take i))).map
              fun g => g == (List.ofFn w).getD i false) : ℝ)) - 1 / 2
          = (∑ w : BitString (length n), (Xf w).toReal *
              (Game.succProbability
                ((ProbComp.eval (yaoPredictor length D n i ((List.ofFn w).take i))).map
                  fun g => g == (List.ofFn w).getD i false) : ℝ)) -
            (∑ w : BitString (length n), (Xf w).toReal) * (1 / 2) := by
            rw [PMF.sum_toReal, one_mul]
      _ = ∑ w : BitString (length n), (Xf w).toReal *
            ((Game.succProbability
              ((ProbComp.eval (yaoPredictor length D n i ((List.ofFn w).take i))).map
                fun g => g == (List.ofFn w).getD i false) : ℝ) - 1 / 2) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun w _ => by ring
  have hhyb (k : ℕ) :
      (Game.succProbability (distinguishingGame (wordHybrid (X n) (length n) k) (D n)) : ℝ) =
        ∑ w : BitString (length n), (Xf w).toReal *
          (Game.succProbability ((BitString.uniformList (length n - k)).bind fun suf =>
            ProbComp.eval (D n ((List.ofFn w).take k ++ suf))) : ℝ) := by
    have hlaw : distinguishingGame (wordHybrid (X n) (length n) k) (D n) =
        (X n).bind fun word => (BitString.uniformList (length n - k)).bind fun suf =>
          ProbComp.eval (D n (word.take k ++ suf)) := by
      simp [distinguishingGame_eq_bind, wordHybrid, PMF.bind_bind]
    rw [hlaw, hbind_sum]
  rw [hleft, hhyb (i + 1), hhyb i, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_sub]
  congr 1
  let test : Bool → ProbComp Bool := fun r => do
    let suf ← BitString.sampleList (length n - (i + 1))
    D n ((List.ofFn w).take i ++ r :: suf)
  have hbias := bitPredictor_bias test ((List.ofFn w).getD i false)
  have h1 :
      (Game.succProbability
          ((ProbComp.eval (yaoPredictor length D n i ((List.ofFn w).take i))).map
            fun g => g == (List.ofFn w).getD i false) : ℝ) - 1 / 2 =
        Pr[(fun g => g == (List.ofFn w).getD i false) <$> bitPredictor test] - 1 / 2 := by
    simp only [yaoPredictor, test, Game.coe_succProbability, ProbComp.eval_map]
  rw [h1, hbias]
  have htake_succ : (List.ofFn w).take i ++ [(List.ofFn w).getD i false] =
      (List.ofFn w).take (i + 1) := by
    have hlt : i < (List.ofFn w).length := by simp [hi]
    rw [List.take_succ_eq_append_getElem hlt, list_getD_eq_getElem hlt]
  have hterm1 : Pr[test ((List.ofFn w).getD i false)] =
      (Game.succProbability ((BitString.uniformList (length n - (i + 1))).bind fun suf =>
        ProbComp.eval (D n ((List.ofFn w).take (i + 1) ++ suf))) : ℝ) := by
    simp only [test, Game.coe_succProbability, ProbComp.eval_bind, BitString.eval_sampleList]
    have heq (suf : List Bool) :
        (List.ofFn w).take i ++ (List.ofFn w).getD i false :: suf =
          (List.ofFn w).take (i + 1) ++ suf := by
      rw [← htake_succ, List.append_assoc, List.singleton_append]
    simp only [heq]
  have hterm2 : (Pr[test false] + Pr[test true]) / 2 =
      (Game.succProbability ((BitString.uniformList (length n - i)).bind fun suf =>
        ProbComp.eval (D n ((List.ofFn w).take i ++ suf))) : ℝ) := by
    have hsub : length n - i = (length n - (i + 1)) + 1 := by omega
    rw [hsub, BitString.uniformList_succ, PMF.bind_bind]
    simp only [Game.coe_succProbability, PMF.bind_apply_toReal, Fintype.sum_bool,
      PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, PMF.bind_map, Function.comp_def, test, ProbComp.eval_bind,
      BitString.eval_sampleList]
    change ((((BitString.uniformList (length n - (i + 1))).bind fun suf =>
        ProbComp.eval (D n ((List.ofFn w).take i ++ false :: suf))) true).toReal +
      (((BitString.uniformList (length n - (i + 1))).bind fun suf =>
        ProbComp.eval (D n ((List.ofFn w).take i ++ true :: suf))) true).toReal) / 2 = _
    ring
  rw [hterm1, hterm2]

/-- Exact hybrid telescoping identity for Yao's uniform next-bit reduction: the distinguishing
advantage of `D` between `X n` and `uniformList (length n)` equals `length n` times the guessing
advantage of `yaoPredictor length D` in `uniformNextBitGame`. -/
theorem advantage_eq_length_mul_guessingAdvantage_yaoPredictor
    {X : ℕ → PMF (List Bool)} {length : ℕ → ℕ}
    (hsupp : ∀ n w, w ∈ (X n).support → w.length = length n)
    (D : Distinguisher) (n : ℕ) :
    (Game.advantage (distinguishingGame (X n) (D n))
      (distinguishingGame (BitString.uniformList (length n)) (D n)) : ℝ) =
      (length n : ℝ) *
        (Game.guessingAdvantage (uniformNextBitGame X length (yaoPredictor length D) n) : ℝ) := by
  by_cases hlen : 0 < length n
  · let _ : Nonempty (Fin (length n)) := ⟨⟨0, hlen⟩⟩
    have hLpos : (0 : ℝ) < length n := by exact_mod_cast hlen
    rw [Game.coe_advantage, Game.coe_guessingAdvantage]
    have htele :
        (Game.succProbability (distinguishingGame (X n) (D n)) : ℝ) -
            (Game.succProbability
              (distinguishingGame (BitString.uniformList (length n)) (D n)) : ℝ) =
          ∑ i : Fin (length n),
            ((Game.succProbability
                (nextBitGameAt (X n) i.val (yaoPredictor length D n i.val)) : ℝ) - 1 / 2) := by
      have hsum :
          ∑ i : Fin (length n),
              ((Game.succProbability
                  (distinguishingGame (wordHybrid (X n) (length n) (i.val + 1)) (D n)) : ℝ) -
                (Game.succProbability
                  (distinguishingGame (wordHybrid (X n) (length n) i.val) (D n)) : ℝ)) =
            (Game.succProbability
                (distinguishingGame (wordHybrid (X n) (length n) (length n)) (D n)) : ℝ) -
              (Game.succProbability
                (distinguishingGame (wordHybrid (X n) (length n) 0) (D n)) : ℝ) := by
        rw [Fin.sum_univ_eq_sum_range (fun k =>
          (Game.succProbability
              (distinguishingGame (wordHybrid (X n) (length n) (k + 1)) (D n)) : ℝ) -
            (Game.succProbability
              (distinguishingGame (wordHybrid (X n) (length n) k) (D n)) : ℝ))]
        exact Finset.sum_range_sub (fun k =>
          (Game.succProbability (distinguishingGame (wordHybrid (X n) (length n) k) (D n)) : ℝ))
          (length n)
      conv_lhs => rw [← wordHybrid_self (hsupp n), ← wordHybrid_zero (X n) (length n)]
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (succProbability_nextBitGameAt_yaoPredictor hsupp D i.isLt).symm
    have havg :
        (Game.succProbability (uniformNextBitGame X length (yaoPredictor length D) n) : ℝ) -
            1 / 2 =
          (∑ i : Fin (length n),
            ((Game.succProbability
                (nextBitGameAt (X n) i.val (yaoPredictor length D n i.val)) : ℝ) - 1 / 2)) /
            (length n : ℝ) := by
      simp only [uniformNextBitGame, dite_eq_left hlen]
      rw [Game.succProbability_uniform]
      simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin]
      exact sum_div_sub_half hlen _
    rw [htele, havg, abs_div, abs_of_pos hLpos, mul_div_cancel₀ _ hLpos.ne']
  · have hzero : length n = 0 := Nat.eq_zero_of_not_pos hlen
    have hX : X n = BitString.uniformList (length n) := by
      rw [hzero, uniformList_zero]
      ext w
      by_cases hw : w = []
      · subst hw
        have hsup : ∀ u ∈ (X n).support, u = [] := fun u hu =>
          List.eq_nil_of_length_eq_zero ((hsupp n u hu).trans hzero)
        have hsum := (X n).tsum_coe
        rw [tsum_eq_single ([] : List Bool)] at hsum
        · simp [hsum]
        · intro u hu
          by_contra hne
          exact hu (hsup u hne)
      · have hnot : w ∉ (X n).support := fun hm =>
          hw (List.eq_nil_of_length_eq_zero ((hsupp n w hm).trans hzero))
        simp [(PMF.apply_eq_zero_iff (X n) w).mpr hnot, hw]
    simp [hX, hzero]

/-- **Yao's uniform strict-PPT equivalence between pseudorandomness and next-bit
unpredictability.** An ensemble `X` supported on length-`length n` bit strings (for a
polynomial-time length schedule) is computationally indistinguishable from uniform if and only
if it is uniformly next-bit unpredictable. -/
theorem computationallyIndistinguishable_uniformList_iff_nextBitUnpredictable
    {X : ℕ → PMF (List Bool)} {length : ℕ → ℕ}
    (hlength : ComputableInPolyTime length encUnary encUnary)
    (hsupp : ∀ n w, w ∈ (X n).support → w.length = length n) :
    ComputationallyIndistinguishable X (fun n => BitString.uniformList (length n)) ↔
      UniformNextBitUnpredictable X length := by
  constructor
  · intro hind P hP
    have hdist := hind (nextBitDistinguisher length P) (isPPT_nextBitDistinguisher hlength hP)
    refine negligible_of_le (hdist.polynomiallyBounded_mul (PolynomiallyBounded.const 4)) fun n =>
      ?_
    rw [← NNReal.coe_le_coe]
    by_cases hlen : 0 < length n
    · have hrel := advantage_nextBitDistinguisher_eq X length P hlen
      have hDle : Probability.dyadicSize (length n) ≤ 4 * length n := by
        have h1 := Probability.dyadicSize_le (length n)
        omega
      have hDpos : (0 : ℝ) < Probability.dyadicSize (length n) := by
        exact_mod_cast Probability.dyadicSize_pos (length n)
      have hratio : (1 / 4 : ℝ) ≤ (length n : ℝ) / (Probability.dyadicSize (length n) : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hDpos]
        have : (Probability.dyadicSize (length n) : ℝ) ≤ 4 * (length n : ℝ) := by
          exact_mod_cast hDle
        linarith
      have hg_nonneg : (0 : ℝ) ≤ (Game.guessingAdvantage (uniformNextBitGame X length P n) : ℝ) :=
        NNReal.coe_nonneg _
      have h1 : (1 / 4 : ℝ) * (Game.guessingAdvantage (uniformNextBitGame X length P n) : ℝ) ≤
          (Game.advantage (distinguishingGame (X n) (nextBitDistinguisher length P n))
            (distinguishingGame (BitString.uniformList (length n))
              (nextBitDistinguisher length P n)) : ℝ) := by
        rw [hrel]
        exact mul_le_mul_of_nonneg_right hratio hg_nonneg
      push_cast at h1 ⊢
      linarith
    · simp [uniformNextBitGame, dite_eq_right hlen, Game.guessingAdvantage]
  · intro hunpred D hD
    have hP := hunpred (yaoPredictor length D) (isPPTNextBitPredictor_yaoPredictor hlength hD)
    refine negligible_of_le (hP.polynomiallyBounded_mul hlength.polynomiallyBounded) fun n => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]
    exact le_of_eq (advantage_eq_length_mul_guessingAdvantage_yaoPredictor hsupp D n)

/-- **Yao's theorem for uniform strict-PPT pseudorandom generators**: an efficient length-expanding
function is a `PseudorandomGenerator` if and only if its output ensemble is uniformly next-bit
unpredictable. -/
theorem pseudorandomGenerator_iff_nextBitUnpredictable {G : List Bool → List Bool}
    {length : ℕ → ℕ} (hpoly : ComputableInPolyTime G encBits encBits)
    (hlen : ∀ seed, (G seed).length = length seed.length)
    (hstretch : ∀ n, n < length n) :
    PseudorandomGenerator G length ↔ UniformNextBitUnpredictable (generatorEnsemble G) length := by
  have hlenPoly : ComputableInPolyTime length encUnary encUnary :=
    PRG.polyTime_length hpoly hlen
  have hsupp : ∀ n w, w ∈ (generatorEnsemble G n).support → w.length = length n := by
    intro n w hw
    obtain ⟨seed, hseed, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    rw [hlen, BitString.length_of_mem_support_uniformList hseed]
  rw [← computationallyIndistinguishable_uniformList_iff_nextBitUnpredictable hlenPoly hsupp]
  exact ⟨PseudorandomGenerator.indistinguishable,
    PseudorandomGenerator.of_indistinguishable hpoly hlen hstretch⟩

/-- Fixed-schedule unpredictability corollary: for a pseudorandom ensemble `X` and any
polynomial-time position schedule `pos n < length n`, every uniform strict-PPT predictor has
negligible guessing advantage at position `pos n`. -/
theorem negligible_nextBitGameAt_of_indistinguishable {X : ℕ → PMF (List Bool)}
    {length pos : ℕ → ℕ}
    (hpos : ComputableInPolyTime pos encUnary encUnary)
    (hlt : ∀ n, pos n < length n)
    (hind : ComputationallyIndistinguishable X (fun n => BitString.uniformList (length n)))
    (P : NextBitPredictor) (hP : IsPPTNextBitPredictor P) :
    Negligible (fun n => Game.guessingAdvantage (nextBitGameAt (X n) (pos n) (P n (pos n)))) := by
  let D : Distinguisher := fun n word => do
    let g ← P n (pos n) (word.take (pos n))
    return g == (word.drop (pos n)).headD false
  have hD : IsPPT encBool D := by
    apply IsPPTOn.isPPT
    let eIn := encPair encUnary encBits
    have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) eIn encUnary :=
      ComputableInPolyTime.fst encUnary encBits
    have hw : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) eIn encBits :=
      ComputableInPolyTime.snd encUnary encBits
    have hpn : ComputableInPolyTime (fun p : ℕ × List Bool => pos p.1) eIn encUnary :=
      hpos.comp hn
    have htake : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take (pos p.1)) eIn encBits :=
      ComputableInPolyTime.bitsTakeWithInput hw hpn
    have hbit : ComputableInPolyTime
        (fun p : ℕ × List Bool => (p.2.drop (pos p.1)).headD false) eIn encBool :=
      (ComputableInPolyTime.headD false).comp (ComputableInPolyTime.bitsDropWithInput hw hpn)
    have hpred : IsPPTOn eIn encBool (fun p => P p.1 (pos p.1) (p.2.take (pos p.1))) :=
      hP.preprocess ((hn.prod hpn).prod htake)
    have hmap : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × Bool => q.2 == (q.1.2.drop (pos q.1.1)).headD false)
        (encPair eIn encBool) encBool :=
      (ComputableInPolyTime.snd eIn encBool).beq (hbit.comp (ComputableInPolyTime.fst eIn encBool))
    simpa only [D, bind_pure_comp, Function.comp_def] using hpred.map_with hmap
  refine (hind D hD).congr fun n => ?_
  have hreal : distinguishingGame (X n) (D n) = nextBitGameAt (X n) (pos n) (P n (pos n)) := by
    simp only [D, distinguishingGame_eq_bind, nextBitGameAt, drop_headD_eq_getD, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  have hideal : distinguishingGame (BitString.uniformList (length n)) (D n) =
      PMF.uniformOfFintype Bool := by
    have h := nextBitGameAt_uniformList (hlt n) (P n (pos n))
    simpa only [D, distinguishingGame_eq_bind, nextBitGameAt, drop_headD_eq_getD,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure] using h
  dsimp only
  rw [hreal, hideal, Game.guessingAdvantage]

/-- Bridge between the finite-type next-bit prediction experiment of `PRG.NextBit` and
`nextBitGameAt` on word ensembles. -/
theorem nextBitGameAt_generatorEnsemble_eq_finite {G : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ seed, (G seed).length = length seed.length) (n : ℕ) (i : Fin (length n))
    (predictor : List Bool → ProbComp Bool) :
    nextBitGameAt (generatorEnsemble G n) i.val predictor =
      (PRG.wordFamily G length n).predictionExperiment i
        (fun pref => ProbComp.eval (predictor (List.ofFn pref))) := by
  rw [nextBitGameAt, PRG.Generator.predictionExperiment_eq_bind,
    generatorEnsemble_eq_outputDist hlen n]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
  have htake : (List.ofFn y).take i.val = List.ofFn (Fin.take i.val i.isLt.le y) := by
    apply List.ext_getElem
    · simp [i.isLt.le]
    · intro k hk₁ hk₂
      simp [Fin.take]
  have hget : (List.ofFn y).getD i.val false = y i := by
    rw [list_getD_eq_getElem (by simp [i.isLt] : i.val < (List.ofFn y).length)]
    simp
  rw [htake, hget]
  simp only [PMF.map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun g _ => ?_
  cases g <;> cases y i <;> rfl

end YaoNextBit

/-! ### : Goldreich–Levin inner-product extraction -/

section GoldreichLevinExtraction

/-- Complementing a deterministic parity predictor flips its agreement to `1 - agreement`. -/
theorem agreement_not {n : ℕ} (predictor : BitString n → Bool) (x : BitString n) :
    GoldreichLevin.agreement (fun r => !predictor r) x =
      1 - GoldreichLevin.agreement predictor x := by
  rw [GoldreichLevin.agreement_eq_probability, GoldreichLevin.agreement_eq_probability]
  have hnot :
      (PMF.uniformOfFintype (BitString n)).map (fun r => (!predictor r) == x ⬝ᵥ r) =
        ((PMF.uniformOfFintype (BitString n)).map (fun r => predictor r == x ⬝ᵥ r)).map
          Bool.not := by
    rw [PMF.map_comp]
    congr 1 with r : 1
    simp only [Function.comp_apply]
    cases predictor r <;> cases x ⬝ᵥ r <;> rfl
  rw [hnot]
  have hmap : (((PMF.uniformOfFintype (BitString n)).map
      (fun r => predictor r == x ⬝ᵥ r)).map Bool.not true).toReal =
      (((PMF.uniformOfFintype (BitString n)).map
      (fun r => predictor r == x ⬝ᵥ r)) false).toReal := by
    simp [PMF.map_apply]
  rw [hmap, PMF.toReal_false_eq_one_sub]

/-- Two-sided Goldreich–Levin candidate list: combine the candidate lists for `predictor` and
its bitwise negation `fun r => !predictor r`, capturing both positive and negative parity bias. -/
def twoSidedCandidates {n k : ℕ} (predictor : BitString n → Bool)
    (masks : Fin k → BitString n) : Finset (BitString n) :=
  GoldreichLevin.candidates predictor masks ∪
    GoldreichLevin.candidates (fun r => !predictor r) masks

/-- The two-sided candidate list contains at most `2 ^ (k + 1)` strings. -/
theorem card_twoSidedCandidates_le {n k : ℕ} (predictor : BitString n → Bool)
    (masks : Fin k → BitString n) :
    (twoSidedCandidates predictor masks).card ≤ 2 ^ (k + 1) := by
  calc
    (twoSidedCandidates predictor masks).card
        ≤ (GoldreichLevin.candidates predictor masks).card +
            (GoldreichLevin.candidates (fun r => !predictor r) masks).card :=
          Finset.card_union_le _ _
    _ ≤ 2 ^ k + 2 ^ k := add_le_add (GoldreichLevin.card_candidates_le _ _)
          (GoldreichLevin.card_candidates_le _ _)
    _ = 2 ^ (k + 1) := by rw [pow_succ, mul_two]

/-- Distributional two-sided Goldreich–Levin list decoder. -/
noncomputable def twoSidedDecode {n : ℕ} (predictor : BitString n → Bool) (k : ℕ) :
    PMF (Finset (BitString n)) :=
  (PMF.uniformOfFintype (Fin k → BitString n)).map (twoSidedCandidates predictor)

/-- **Two-sided Goldreich–Levin list decoding bound.** If a deterministic predictor has absolute
parity bias at least `ε > 0` for `x`, then `twoSidedDecode predictor k` misses `x` with
probability at most `n / (4 * ε ^ 2 * (2 ^ k - 1))`. -/
theorem twoSidedDecode_failure_le {n k : ℕ} (predictor : BitString n → Bool)
    (x : BitString n) {ε : ℝ} (hε : 0 < ε) (hk : 0 < k)
    (hbias : ε ≤ |GoldreichLevin.agreement predictor x - 1 / 2|) :
    (twoSidedDecode predictor k).toOuterMeasure {list | x ∉ list} ≤
      ENNReal.ofReal ((n : ℝ) / (4 * ε ^ 2 * (2 ^ k - 1 : ℕ))) := by
  rw [twoSidedDecode, PMF.toOuterMeasure_map_apply]
  rcases le_abs.mp hbias with hpos | hneg
  · have hsub : {masks : Fin k → BitString n | x ∉ twoSidedCandidates predictor masks} ⊆
        {masks | x ∉ GoldreichLevin.candidates predictor masks} := by
      intro masks hmiss hmem
      exact hmiss (Finset.mem_union_left _ hmem)
    have hgl := GoldreichLevin.decode_failure_le predictor x ε hε hk (by linarith)
    rw [GoldreichLevin.decode, PMF.toOuterMeasure_map_apply] at hgl
    exact ((PMF.uniformOfFintype (Fin k → BitString n)).toOuterMeasure.mono hsub).trans hgl
  · have hsub : {masks : Fin k → BitString n | x ∉ twoSidedCandidates predictor masks} ⊆
        {masks | x ∉ GoldreichLevin.candidates (fun r => !predictor r) masks} := by
      intro masks hmiss hmem
      exact hmiss (Finset.mem_union_right _ hmem)
    have hnot : 1 / 2 + ε ≤ GoldreichLevin.agreement (fun r => !predictor r) x := by
      rw [agreement_not]
      linarith
    have hgl := GoldreichLevin.decode_failure_le (fun r => !predictor r) x ε hε hk hnot
    rw [GoldreichLevin.decode, PMF.toOuterMeasure_map_apply] at hgl
    exact ((PMF.uniformOfFintype (Fin k → BitString n)).toOuterMeasure.mono hsub).trans hgl

end GoldreichLevinExtraction

/-! ### : HILL computational pseudoentropy and min-entropy calculus -/

section MinEntropyCalculus

/-- Mapping a distribution by a function injective on its support preserves min-entropy. -/
theorem minEntropy_map_of_injOn {α β : Type*} (p : PMF α) {f : α → β}
    (hinj : Set.InjOn f p.support) :
    PMF.minEntropy (p.map f) = PMF.minEntropy p := by
  have happly (a : α) (ha : a ∈ p.support) : (p.map f) (f a) = p a := by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro b hba
      by_cases hb : b ∈ p.support
      · have hne : f a ≠ f b := fun h => hba (hinj hb ha h.symm)
        simp [hne]
      · simp [(PMF.apply_eq_zero_iff p b).mpr hb]
  apply le_antisymm
  · rw [PMF.le_minEntropy_iff]
    intro a
    by_cases ha : a ∈ p.support
    · rw [← happly a ha]
      exact PMF.toReal_apply_le_rpow_neg_minEntropy (p.map f) (f a)
    · rw [(PMF.apply_eq_zero_iff p a).mpr ha, ENNReal.toReal_zero]
      positivity
  · rw [PMF.le_minEntropy_iff]
    intro b
    by_cases hb : b ∈ (p.map f).support
    · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff f p b).mp hb
      rw [happly a ha]
      exact PMF.toReal_apply_le_rpow_neg_minEntropy p a
    · rw [(PMF.apply_eq_zero_iff (p.map f) b).mpr hb, ENNReal.toReal_zero]
      positivity

/-- An injective deterministic transformation preserves min-entropy. -/
theorem minEntropy_map_of_injective {α β : Type*} (p : PMF α) {f : α → β}
    (hinj : Function.Injective f) :
    PMF.minEntropy (p.map f) = PMF.minEntropy p :=
  minEntropy_map_of_injOn p hinj.injOn

/-- `ofLengthSupport` preserves min-entropy when every supported word has length `len`. -/
theorem minEntropy_ofLengthSupport {dist : PMF (List Bool)} {len : ℕ}
    (hsupp : ∀ w ∈ dist.support, w.length = len) :
    PMF.minEntropy (ofLengthSupport dist len) = PMF.minEntropy dist := by
  rw [ofLengthSupport]
  refine minEntropy_map_of_injOn dist fun u hu v hv huv => ?_
  have := congrArg List.ofFn huv
  simpa [BitString.ofFn_ofList (hsupp u hu), BitString.ofFn_ofList (hsupp v hv)] using this

/-- The uniform distribution on `n`-bit words has min-entropy exactly `n`. -/
@[simp] theorem minEntropy_uniformList (n : ℕ) :
    PMF.minEntropy (BitString.uniformList n) = n := by
  rw [BitString.uniformList, minEntropy_map_of_injective _ List.ofFn_injective,
    PMF.minEntropy_uniformOfFintype]
  simp [Real.logb_pow, Real.logb_self_eq_one]

/-- No deterministic function of an `n`-bit uniform seed can have min-entropy exceeding `n`. -/
theorem minEntropy_generatorEnsemble_le (G : List Bool → List Bool) (n : ℕ) :
    PMF.minEntropy (generatorEnsemble G n) ≤ n := by
  let s₀ : List Bool := List.replicate n false
  have hmass_seed : ((BitString.uniformList n) s₀).toReal = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [BitString.uniformList, PMF.map_apply]
    have hvec : ∃ v : BitString n, List.ofFn v = s₀ :=
      ⟨fun _ => false, by simp [s₀]⟩
    obtain ⟨v, hv⟩ := hvec
    rw [tsum_eq_single v]
    · simp [hv, PMF.uniformOfFintype_apply, Real.rpow_neg zero_le_two]
    · intro u huv
      have hne : s₀ ≠ List.ofFn u := fun h => huv (List.ofFn_injective (hv.trans h).symm)
      simp [hne]
  have hle_out : (BitString.uniformList n) s₀ ≤ generatorEnsemble G n (G s₀) := by
    rw [generatorEnsemble, PMF.map_apply]
    refine le_trans ?_ (le_tsum _ s₀)
    simp
  have hreal_le : (2 : ℝ) ^ (-(n : ℝ)) ≤ (generatorEnsemble G n (G s₀)).toReal := by
    rw [← hmass_seed]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_out
  have hbound :=
    hreal_le.trans (PMF.toReal_apply_le_rpow_neg_minEntropy (generatorEnsemble G n) (G s₀))
  have hneg : -(n : ℝ) ≤ -PMF.minEntropy (generatorEnsemble G n) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hbound
  linarith

/-- Min-entropy is strictly additive on independent product distributions. -/
theorem minEntropy_prod {α β : Type*} (p : PMF α) (q : PMF β) :
    PMF.minEntropy (p.bind fun a => q.map (a, ·)) = PMF.minEntropy p + PMF.minEntropy q := by
  have happly (a : α) (b : β) :
      ((p.bind fun x => q.map (x, ·)) (a, b)).toReal = (p a).toReal * (q b).toReal := by
    rw [PMF.bind_apply, tsum_eq_single a]
    · rw [PMF.map_apply, tsum_eq_single b]
      · simp [ENNReal.toReal_mul]
      · intro y hy
        simp [hy.symm]
    · intro x hx
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
      · simp
      · intro y
        simp [hx.symm]
  apply le_antisymm
  · have hmul : ∀ a b, (p a).toReal * (q b).toReal ≤
        (2 : ℝ) ^ (-PMF.minEntropy (p.bind fun x => q.map (x, ·))) := fun a b => by
      rw [← happly]
      exact PMF.toReal_apply_le_rpow_neg_minEntropy _ (a, b)
    have hpair (a : α) (ha : a ∈ p.support) (b : β) (hb : b ∈ q.support) :
        PMF.minEntropy (p.bind fun x => q.map (x, ·)) ≤ surprisal p a + surprisal q b := by
      have hp : 0 < (p a).toReal := ENNReal.toReal_pos ha (PMF.apply_ne_top _ _)
      have hq : 0 < (q b).toReal := ENNReal.toReal_pos hb (PMF.apply_ne_top _ _)
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos hp hq) (hmul a b)
      rw [Real.logb_mul hp.ne' hq.ne', Real.logb_rpow (by norm_num) (by norm_num)] at hlog
      simp only [surprisal]
      linarith
    have h1 : ∀ a : p.support, PMF.minEntropy (p.bind fun x => q.map (x, ·)) - surprisal p a ≤
        PMF.minEntropy q := by
      intro ⟨a, ha⟩
      have : Nonempty q.support := q.support_nonempty.to_subtype
      have hbdd : BddBelow (Set.range fun b : q.support => surprisal q b) :=
        ⟨0, by rintro _ ⟨b, rfl⟩; exact surprisal_nonneg q b⟩
      conv_rhs => rw [PMF.minEntropy]
      rw [le_ciInf_iff hbdd]
      rintro ⟨b, hb⟩
      linarith [hpair a ha b hb]
    have h2 : PMF.minEntropy (p.bind fun x => q.map (x, ·)) - PMF.minEntropy q ≤
        PMF.minEntropy p := by
      have : Nonempty p.support := p.support_nonempty.to_subtype
      have hbdd : BddBelow (Set.range fun a : p.support => surprisal p a) :=
        ⟨0, by rintro _ ⟨a, rfl⟩; exact surprisal_nonneg p a⟩
      conv_rhs => rw [PMF.minEntropy]
      rw [le_ciInf_iff hbdd]
      rintro ⟨a, ha⟩
      linarith [h1 ⟨a, ha⟩]
    linarith
  · rw [PMF.le_minEntropy_iff]
    rintro ⟨a, b⟩
    rw [happly, neg_add, Real.rpow_add two_pos]
    exact mul_le_mul (PMF.toReal_apply_le_rpow_neg_minEntropy p a)
      (PMF.toReal_apply_le_rpow_neg_minEntropy q b) ENNReal.toReal_nonneg (by positivity)

/-- Appending an independent uniform bit increases the min-entropy of any word distribution
by exactly `1` bit. -/
theorem minEntropy_snocUniform (p : PMF (List Bool)) :
    PMF.minEntropy (p.bind fun w => (PMF.uniformOfFintype Bool).map fun b => w ++ [b]) =
      PMF.minEntropy p + 1 := by
  have heq :
      (p.bind fun w => (PMF.uniformOfFintype Bool).map fun b => w ++ [b]) =
        (p.bind fun w => (PMF.uniformOfFintype Bool).map (w, ·)).map
          (fun wb => wb.1 ++ [wb.2]) := by
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hinj : Function.Injective (fun wb : List Bool × Bool => wb.1 ++ [wb.2]) := by
    rintro ⟨w₁, b₁⟩ ⟨w₂, b₂⟩ h
    have hw : w₁ = w₂ := List.append_inj_left' h rfl
    have hb : [b₁] = [b₂] := List.append_inj_right' h rfl
    exact Prod.ext hw (by simpa using hb)
  rw [heq, minEntropy_map_of_injective _ hinj, minEntropy_prod, PMF.minEntropy_uniformOfFintype]
  simp [Real.logb_self_eq_one]

/-- Exact min-entropy of `hardCoreIdeal f n`: it exceeds the min-entropy of `f(U_n)` by
exactly `1` bit. -/
theorem minEntropy_hardCoreIdeal (f : List Bool → List Bool) (n : ℕ) :
    PMF.minEntropy (hardCoreIdeal f n) = PMF.minEntropy (generatorEnsemble f n) + 1 := by
  have hlaw : hardCoreIdeal f n =
      (generatorEnsemble f n).bind fun w => (PMF.uniformOfFintype Bool).map fun b => w ++ [b] := by
    simp [hardCoreIdeal, generatorEnsemble, PMF.bind_map, Function.comp_def]
  rw [hlaw, minEntropy_snocUniform]

/-- Concatenating two independent word distributions, where the first has fixed length, adds
their min-entropies. -/
theorem minEntropy_append_fixedLen {p q : PMF (List Bool)} {len : ℕ}
    (hp : ∀ w ∈ p.support, w.length = len) :
    PMF.minEntropy (p.bind fun u => q.map (u ++ ·)) = PMF.minEntropy p + PMF.minEntropy q := by
  have heq :
      (p.bind fun u => q.map (u ++ ·)) =
        (p.bind fun u => q.map (u, ·)).map (fun uv => uv.1 ++ uv.2) := by
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hinj : Set.InjOn (fun uv : List Bool × List Bool => uv.1 ++ uv.2)
      (p.bind fun u => q.map (u, ·)).support := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hcat
    rw [PMF.mem_support_bind_iff] at h₁ h₂
    obtain ⟨x₁, hx₁, hy₁⟩ := h₁
    obtain ⟨x₂, hx₂, hy₂⟩ := h₂
    obtain ⟨y₁, _, hxy₁⟩ := (PMF.mem_support_map_iff _ _ _).mp hy₁
    obtain ⟨y₂, _, hxy₂⟩ := (PMF.mem_support_map_iff _ _ _).mp hy₂
    have hu₁ : x₁ = u₁ := congrArg Prod.fst hxy₁
    have hu₂ : x₂ = u₂ := congrArg Prod.fst hxy₂
    rw [hu₁] at hx₁
    rw [hu₂] at hx₂
    have hlen : u₁.length = u₂.length := (hp u₁ hx₁).trans (hp u₂ hx₂).symm
    obtain ⟨hu, hv⟩ := List.append_inj hcat hlen
    exact Prod.ext hu hv
  rw [heq, minEntropy_map_of_injOn _ hinj, minEntropy_prod]

/-- Concatenating `t` independent draws of a word distribution `p`. -/
noncomputable def replicateConcat (t : ℕ) (p : PMF (List Bool)) : PMF (List Bool) :=
  match t with
  | 0 => PMF.pure []
  | k + 1 => p.bind fun u => (replicateConcat k p).map (u ++ ·)

/-- Every word in the support of `replicateConcat t p` has length `t * len` when every word in
`p.support` has length `len`. -/
theorem length_mem_support_replicateConcat {t len : ℕ} {p : PMF (List Bool)}
    (hp : ∀ w ∈ p.support, w.length = len) :
    ∀ w ∈ (replicateConcat t p).support, w.length = t * len := by
  induction t with
  | zero =>
    intro w hw
    simp [replicateConcat] at hw
    simp [hw]
  | succ k ih =>
    intro w hw
    rw [replicateConcat, PMF.mem_support_bind_iff] at hw
    obtain ⟨u, hu, hw'⟩ := hw
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw'
    simp [hp u hu, ih v hv, Nat.succ_mul, Nat.add_comm]

/-- Concatenating `t` independent draws of a fixed-length distribution multiplies its min-entropy
by `t`. -/
theorem minEntropy_replicateConcat {t len : ℕ} {p : PMF (List Bool)}
    (hp : ∀ w ∈ p.support, w.length = len) :
    PMF.minEntropy (replicateConcat t p) = (t : ℝ) * PMF.minEntropy p := by
  induction t with
  | zero =>
    simp [replicateConcat]
  | succ k ih =>
    rw [replicateConcat, minEntropy_append_fixedLen hp, ih]
    push_cast
    ring

/-- Conditioning a discrete distribution on an event `E` is statistically within `p(Eᶜ)` of `p`,
on arbitrary (not necessarily finite) types. -/
theorem closeTo_filter {α : Type*} (p : PMF α) (E : Set α) (hE : ∃ a ∈ E, a ∈ p.support) :
    CloseTo p (p.filter E hE) (p.toOuterMeasure Eᶜ) := by
  classical
  rw [closeTo_iff_tsum_tsub_le, PMF.toOuterMeasure_apply]
  refine le_of_eq (tsum_congr fun a => ?_)
  by_cases ha : a ∈ E
  · have hle : p a ≤ (p.filter E hE) a := by
      rw [PMF.filter_apply, Set.indicator_of_mem ha, ← PMF.toOuterMeasure_apply]
      have hle1 : p.toOuterMeasure E ≤ 1 := PMF.toOuterMeasure_le_one p E
      calc
        p a = p a * 1 := (mul_one _).symm
        _ ≤ p a * (p.toOuterMeasure E)⁻¹ := by
          gcongr
          exact ENNReal.one_le_inv.mpr hle1
    rw [tsub_eq_zero_of_le hle, Set.indicator_of_notMem (by simp [ha])]
  · simp [PMF.filter_apply, ha]

end MinEntropyCalculus

section HILLPseudoentropy

/-- Concrete HILL computational pseudoentropy: a distribution `p : PMF α` has `(D, k, ε)`-HILL
pseudoentropy if there exists a distribution `q : PMF α` with min-entropy at least `k` that is
`ε`-indistinguishable from `p` against every test in `D`. -/
def HasConcreteHILLPseudoentropy {α : Type*} (p : PMF α) (D : (α → PMF Bool) → Prop)
    (k ε : ℝ) : Prop :=
  ∃ q : PMF α, k ≤ PMF.minEntropy q ∧ IndistinguishableOn p q D ε

/-- Asymptotic uniform strict-PPT HILL computational pseudoentropy: an ensemble `X` has HILL
pseudoentropy at least `k` when it is computationally indistinguishable from some ensemble `Y`
whose min-entropy is eventually at least `k n`. -/
def HasHILLPseudoentropy (X : ℕ → PMF (List Bool)) (k : ℕ → ℝ) : Prop :=
  ∃ Y : ℕ → PMF (List Bool),
    (∀ᶠ n in atTop, k n ≤ PMF.minEntropy (Y n)) ∧
    ComputationallyIndistinguishable X Y

/-- Fixed-length HILL computational pseudoentropy: the witness ensemble `Y n` is supported on
words of length `len n`. -/
def HasFixedLengthHILLPseudoentropy (X : ℕ → PMF (List Bool)) (len : ℕ → ℕ)
    (k : ℕ → ℝ) : Prop :=
  ∃ Y : ℕ → PMF (List Bool),
    (∀ n w, w ∈ (Y n).support → w.length = len n) ∧
    (∀ᶠ n in atTop, k n ≤ PMF.minEntropy (Y n)) ∧
    ComputationallyIndistinguishable X Y

/-- Concrete HILL pseudoentropy is monotone in decreasing entropy, shrinking tests, and larger
error bounds. -/
theorem HasConcreteHILLPseudoentropy.mono {α : Type*} {p : PMF α}
    {D D' : (α → PMF Bool) → Prop} {k k' ε ε' : ℝ}
    (h : HasConcreteHILLPseudoentropy p D k ε) (hk : k' ≤ k)
    (hD : ∀ d, D' d → D d) (hε : ε ≤ ε') :
    HasConcreteHILLPseudoentropy p D' k' ε' :=
  let ⟨q, hq, hind⟩ := h
  ⟨q, hk.trans hq, hind.mono hD hε⟩

/-- True min-entropy implies concrete HILL pseudoentropy with zero distinguishing error. -/
theorem HasConcreteHILLPseudoentropy.of_le_minEntropy {α : Type*} {p : PMF α} {k : ℝ}
    (h : k ≤ PMF.minEntropy p) (D : (α → PMF Bool) → Prop) :
    HasConcreteHILLPseudoentropy p D k 0 :=
  ⟨p, h, IndistinguishableOn.refl p D⟩

/-- Every `(k, δ)`-source has `(D, k, δ)`-HILL pseudoentropy against every test class `D`. -/
theorem HasConcreteHILLPseudoentropy.of_isSource {α : Type*} [Fintype α] {p : PMF α}
    {k : ℝ} {δ : ℝ≥0} (h : PMF.IsSource p k δ) (D : (α → PMF Bool) → Prop) :
    HasConcreteHILLPseudoentropy p D k δ :=
  let ⟨q, hq, hclose⟩ := h
  ⟨q, hq, IndistinguishableOn.of_dist_le hclose D⟩

/-- Concrete HILL pseudoentropy transfers across concrete indistinguishability with additive
error. -/
theorem HasConcreteHILLPseudoentropy.of_indistinguishableOn {α : Type*} {p p' : PMF α}
    {D : (α → PMF Bool) → Prop} {k ε₁ ε₂ : ℝ}
    (h : HasConcreteHILLPseudoentropy p' D k ε₂) (hpp' : IndistinguishableOn p p' D ε₁) :
    HasConcreteHILLPseudoentropy p D k (ε₁ + ε₂) :=
  let ⟨q, hq, hind⟩ := h
  ⟨q, hq, hpp'.trans hind⟩

/-- Fixed-length HILL pseudoentropy implies plain HILL pseudoentropy. -/
theorem HasFixedLengthHILLPseudoentropy.toHILL {X : ℕ → PMF (List Bool)} {len : ℕ → ℕ}
    {k : ℕ → ℝ} (h : HasFixedLengthHILLPseudoentropy X len k) :
    HasHILLPseudoentropy X k :=
  let ⟨Y, _, hk, hind⟩ := h
  ⟨Y, hk, hind⟩

/-- Lowering the requested entropy preserves HILL pseudoentropy. -/
theorem HasHILLPseudoentropy.mono {X : ℕ → PMF (List Bool)} {k k' : ℕ → ℝ}
    (h : HasHILLPseudoentropy X k) (hle : ∀ᶠ n in atTop, k' n ≤ k n) :
    HasHILLPseudoentropy X k' := by
  obtain ⟨Y, hk, hind⟩ := h
  refine ⟨Y, ?_, hind⟩
  filter_upwards [hle, hk] with n hn₁ hn₂
  exact hn₁.trans hn₂

/-- True min-entropy implies asymptotic HILL pseudoentropy. -/
theorem HasHILLPseudoentropy.of_le_minEntropy {X : ℕ → PMF (List Bool)} {k : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, k n ≤ PMF.minEntropy (X n)) :
    HasHILLPseudoentropy X k :=
  ⟨X, h, ComputationallyIndistinguishable.refl X⟩

/-- HILL pseudoentropy is invariant under computational indistinguishability. -/
theorem HasHILLPseudoentropy.of_computationallyIndistinguishable {X X' : ℕ → PMF (List Bool)}
    {k : ℕ → ℝ} (h : HasHILLPseudoentropy X' k) (hXX' : ComputationallyIndistinguishable X X') :
    HasHILLPseudoentropy X k :=
  let ⟨Y, hk, hind⟩ := h
  ⟨Y, hk, hXX'.trans hind⟩

/-- HILL pseudoentropy is invariant under statistical indistinguishability. -/
theorem HasHILLPseudoentropy.of_statisticallyIndistinguishable {X X' : ℕ → PMF (List Bool)}
    {k : ℕ → ℝ} (h : HasHILLPseudoentropy X' k) (hXX' : StatisticallyIndistinguishable X X') :
    HasHILLPseudoentropy X k :=
  h.of_computationallyIndistinguishable hXX'.computationallyIndistinguishable

/-- **Restricting a HILL witness to the declared word length loses at most one bit of
min-entropy.** If `X` is supported on words of polynomial-time computable length `len n`, then
any HILL witness `Y` places negligible mass outside `{w | w.length = len n}`; conditioning `Y`
on length-`len n` words produces a fixed-length HILL witness with min-entropy at least `k n - 1`. -/
theorem HasHILLPseudoentropy.toFixedLength {X : ℕ → PMF (List Bool)} {len : ℕ → ℕ} {k : ℕ → ℝ}
    (hlen : ComputableInPolyTime len encUnary encUnary)
    (hsupp : ∀ n w, w ∈ (X n).support → w.length = len n)
    (hhill : HasHILLPseudoentropy X k) :
    HasFixedLengthHILLPseudoentropy X len (fun n => k n - 1) := by
  classical
  obtain ⟨Y, hk, hind⟩ := hhill
  let lenTest : Distinguisher := fun n w => pure (decide (w.length = len n))
  have hlenTest : IsPPT encBool lenTest := by
    apply IsPPTOn.isPPT
    have hcomp : ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.2.length = len p.1))
        (encPair encUnary encBits) encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encUnary encBits))
        (hlen.comp (ComputableInPolyTime.fst encUnary encBits))
    exact hcomp.isPPTOn
  have hneg := hind lenTest hlenTest
  let good : ℕ → Set (List Bool) := fun n => {w | w.length = len n}
  have hXtrue (n : ℕ) : distinguishingGame (X n) (lenTest n) = PMF.pure true := by
    rw [distinguishingGame_eq_bind]
    trans (X n).bind fun _ => PMF.pure true
    · refine PMF.bind_congr_on_support _ _ _ fun w hw => ?_
      simp [lenTest, hsupp n w hw]
    · exact PMF.bind_const _ _
  have hYbad (n : ℕ) :
      ((Y n).toOuterMeasure (good n)ᶜ).toNNReal =
        Game.advantage (distinguishingGame (X n) (lenTest n))
          (distinguishingGame (Y n) (lenTest n)) := by
    rw [hXtrue n, Game.advantage_pure_true_left]
    have hfail : Game.failProbability (distinguishingGame (Y n) (lenTest n)) =
        ((Y n).toOuterMeasure (good n)ᶜ).toNNReal := by
      rw [Game.failProbability]
      congr 1
      rw [distinguishingGame_eq_bind, PMF.toOuterMeasure_apply]
      simp only [PMF.monad_bind_eq_bind, PMF.bind_apply]
      refine tsum_congr fun w => ?_
      by_cases hw : w.length = len n
      · simp [lenTest, good, hw]
      · simp [lenTest, good, hw]
    exact hfail.symm
  have hbad_small : ∀ᶠ n in atTop, ((Y n).toOuterMeasure (good n)ᶜ).toReal ≤ 1 / 2 := by
    have hlim := (negligible_iff_coe.mp hneg) 0
    simp only [pow_zero, one_mul] at hlim
    filter_upwards [hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    rw [← hYbad n] at hn
    simpa [ENNReal.coe_toNNReal_eq_toReal] using hn
  let Y' : ℕ → PMF (List Bool) := fun n =>
    if h : ∃ w ∈ good n, w ∈ (Y n).support then (Y n).filter (good n) h
    else BitString.uniformList (len n)
  have hY'_supp : ∀ n w, w ∈ (Y' n).support → w.length = len n := by
    intro n w hw
    dsimp only [Y'] at hw
    split_ifs at hw with h
    · exact ((PMF.mem_support_filter_iff h).mp hw).1
    · exact BitString.length_of_mem_support_uniformList hw
  have hY'_ent : ∀ᶠ n in atTop, k n - 1 ≤ PMF.minEntropy (Y' n) := by
    filter_upwards [hk, hbad_small] with n hkn hbad
    have hgood_ge : (1 / 2 : ℝ) ≤ ((Y n).toOuterMeasure (good n)).toReal := by
      have hadd := PMF.toOuterMeasure_toReal_add_compl (Y n) (good n)
      linarith
    have hgood_pos : 0 < ((Y n).toOuterMeasure (good n)).toReal := by linarith
    have hex : ∃ w ∈ good n, w ∈ (Y n).support :=
      (PMF.toOuterMeasure_toReal_pos_iff (Y n) (good n)).mp hgood_pos
    rw [PMF.le_minEntropy_iff]
    intro w
    simp only [Y', dite_eq_left hex, PMF.filter_apply_toReal]
    split_ifs with hw
    · have hmass : ((Y n) w).toReal ≤ (2 : ℝ) ^ (-k n) :=
        (PMF.le_minEntropy_iff (Y n)).mp hkn w
      have hpow : (2 : ℝ) ^ (-(k n - 1)) = 2 * (2 : ℝ) ^ (-k n) := by
        rw [show -(k n - 1) = 1 + (-k n) by ring, Real.rpow_add two_pos, Real.rpow_one]
      have hpos_pow : (0 : ℝ) ≤ (2 : ℝ) ^ (-k n) := by positivity
      rw [hpow]
      exact (div_le_iff₀ hgood_pos).mpr (by nlinarith)
    · positivity
  have hY'_close : StatisticallyIndistinguishable Y Y' := by
    let ε : ℕ → ℝ≥0 := fun n =>
      Game.advantage (distinguishingGame (X n) (lenTest n))
        (distinguishingGame (Y n) (lenTest n))
    have hclose_ev : ∀ᶠ n in atTop, CloseTo (Y n) (Y' n) (ε n) := by
      filter_upwards [hbad_small] with n hbad
      have hgood_ge : (1 / 2 : ℝ) ≤ ((Y n).toOuterMeasure (good n)).toReal := by
        have hadd := PMF.toOuterMeasure_toReal_add_compl (Y n) (good n)
        linarith
      have hex : ∃ w ∈ good n, w ∈ (Y n).support :=
        (PMF.toOuterMeasure_toReal_pos_iff (Y n) (good n)).mp (by linarith)
      simp only [Y', dite_eq_left hex]
      have hεeq : (ε n : ℝ≥0∞) = (Y n).toOuterMeasure (good n)ᶜ := by
        dsimp only [ε]
        rw [← hYbad n, ENNReal.coe_toNNReal (PMF.toOuterMeasure_ne_top _ _)]
      rw [hεeq]
      exact closeTo_filter (Y n) (good n) hex
    obtain ⟨N, hN⟩ := eventually_atTop.mp hclose_ev
    refine ⟨fun n => if n < N then 1 else ε n, ?_, fun n => ?_⟩
    · refine negligible_of_eventually_le hneg ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [Nat.not_lt.mpr hn, ε]
    · dsimp only
      split_ifs with hlt
      · intro E
        exact (PMF.toOuterMeasure_le_one _ _).trans (by simp)
      · exact hN n (Nat.le_of_not_lt hlt)
  exact ⟨Y', hY'_supp, hY'_ent, hind.trans hY'_close.computationallyIndistinguishable⟩

/-- Every hard-core predicate yields a HILL pseudoentropy gain of one full bit over the
min-entropy of `f(U_n)`. -/
theorem HardCore.hasHILLPseudoentropy {f : List Bool → List Bool} {b : List Bool → Bool}
    (hb : HardCore f b) :
    HasHILLPseudoentropy (generatorEnsemble (fun s => f s ++ [b s]))
      (fun n => PMF.minEntropy (generatorEnsemble f n) + 1) :=
  ⟨hardCoreIdeal f, Eventually.of_forall fun n => le_of_eq (minEntropy_hardCoreIdeal f n).symm,
    hb.indistinguishable⟩

/-- **Goldreich–Levin one-bit HILL pseudoentropy gain**: for any length-preserving one-way
function `f`, the Goldreich–Levin extended generator `s ↦ paddedFunction f s ++ [paddedPredicate s]`
has fixed-length HILL pseudoentropy exceeding the min-entropy of `paddedFunction f` by a full
bit. -/
theorem goldreichLevin_hasFixedLengthHILLPseudoentropy {f : List Bool → List Bool}
    (hf : OneWay f) (hlen : ∀ w, (f w).length = w.length) :
    HasFixedLengthHILLPseudoentropy (generatorEnsemble (GoldreichLevin.generator f))
      (fun n => n + 1)
      (fun n => PMF.minEntropy (generatorEnsemble (GoldreichLevin.paddedFunction f) n) + 1) := by
  refine ⟨hardCoreIdeal (GoldreichLevin.paddedFunction f), ?_,
    Eventually.of_forall fun n => le_of_eq (minEntropy_hardCoreIdeal _ n).symm,
    (GoldreichLevin.padded_hardCore hf).indistinguishable⟩
  intro n w hw
  simp only [hardCoreIdeal, PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hw
  obtain ⟨seed, hseed, hw'⟩ := hw
  obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw'
  simp [GoldreichLevin.paddedFunction_length hlen,
    BitString.length_of_mem_support_uniformList hseed]

/-- For a one-way permutation, the Goldreich–Levin generator has real min-entropy `n` but
fixed-length HILL computational pseudoentropy `n + 1`. -/
theorem goldreichLevin_owp_pseudoentropy_separation {f : List Bool → List Bool}
    (hf : OneWayPermutation f) :
    (∀ n, PMF.minEntropy (generatorEnsemble (GoldreichLevin.generator f) n) ≤ n) ∧
    HasFixedLengthHILLPseudoentropy (generatorEnsemble (GoldreichLevin.generator f))
      (fun n => n + 1) (fun n => (n : ℝ) + 1) := by
  refine ⟨minEntropy_generatorEnsemble_le _, ?_⟩
  have h := goldreichLevin_hasFixedLengthHILLPseudoentropy hf.oneWay hf.length_eq
  have hent (n : ℕ) :
      PMF.minEntropy (generatorEnsemble (GoldreichLevin.paddedFunction f) n) = n := by
    rw [generatorEnsemble, GoldreichLevin.paddedFunction_uniform hf.uniformList_map n,
      minEntropy_uniformList]
  simpa only [hent] using h

/-- Every pseudorandom generator exhibits a strict separation between real min-entropy (at most
the seed length `n`) and fixed-length HILL computational pseudoentropy (the output length
`length n > n`). -/
theorem PseudorandomGenerator.hasFixedLengthHILLPseudoentropy {G : List Bool → List Bool}
    {length : ℕ → ℕ} (hG : PseudorandomGenerator G length) :
    HasFixedLengthHILLPseudoentropy (generatorEnsemble G) length (fun n => (length n : ℝ)) :=
  ⟨fun n => BitString.uniformList (length n),
    fun _ _ hw => BitString.length_of_mem_support_uniformList hw,
    Eventually.of_forall fun n => le_of_eq (minEntropy_uniformList (length n)).symm,
    hG.indistinguishable⟩

/-- **Repetition amplification of HILL pseudoentropy for samplable witnesses.** Repeating
`count n` independent copies of a fixed-length PPT sampler `sampX` that is computationally
indistinguishable from a fixed-length PPT witness `sampY` with min-entropy at least `k n` yields
concatenated words of length `count n * width n` with fixed-length HILL pseudoentropy at least
`count n * k n`. -/
theorem replicateConcat_hasFixedLengthHILLPseudoentropy
    {sampX sampY : ℕ → ProbComp (List Bool)} {width count : ℕ → ℕ} {k : ℕ → ℝ}
    (hsampX : IsPPTOn encUnary encBits sampX)
    (hsampY : IsPPTOn encUnary encBits sampY)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hsuppY : ∀ n w, w ∈ (ProbComp.eval (sampY n)).support → w.length = width n)
    (hk : ∀ᶠ n in atTop, k n ≤ PMF.minEntropy (ProbComp.eval (sampY n)))
    (hind : ComputationallyIndistinguishable
      (fun n => ProbComp.eval (sampX n)) (fun n => ProbComp.eval (sampY n))) :
    HasFixedLengthHILLPseudoentropy
      (fun n => replicateConcat (count n) (ProbComp.eval (sampX n)))
      (fun n => count n * width n)
      (fun n => (count n : ℝ) * k n) := by
  have heval_rep (s : ProbComp (List Bool)) (t : ℕ) :
      ProbComp.eval (OracleComp.replicate t s >>= fun xs => pure xs.flatten) =
        replicateConcat t (ProbComp.eval s) := by
    induction t with
    | zero =>
      simp [replicateConcat]
    | succ m ih =>
      simp only [OracleComp.replicate_succ, bind_assoc, ProbComp.eval_bind,
        ProbComp.eval_pure] at ih ⊢
      rw [replicateConcat]
      refine PMF.bind_congr_on_support _ _ _ fun u _ => ?_
      rw [← ih, PMF.map_bind]
      simp [PMF.map, Function.comp_def]
  let flatProc : ℕ → List (List Bool) → ProbComp (List Bool) := fun _ xs => pure xs.flatten
  have hflat : IsPPTOn (encPair encUnary (encList encBits)) encBits
      (fun p => flatProc p.1 p.2) := by
    have hf : ComputableInPolyTime (fun p : ℕ × List (List Bool) => p.2.flatten)
        (encPair encUnary (encList encBits)) encBits :=
      ComputableInPolyTime.bitsFlatten (ComputableInPolyTime.snd encUnary (encList encBits))
    exact hf.isPPTOn
  have hrep := ComputationallyIndistinguishable.replicate_bind hsampX hsampY hind hcount hflat
  refine ⟨fun n => replicateConcat (count n) (ProbComp.eval (sampY n)),
    fun n w hw => length_mem_support_replicateConcat (hsuppY n) w hw, ?_, ?_⟩
  · filter_upwards [hk] with n hkn
    rw [minEntropy_replicateConcat (hsuppY n)]
    exact mul_le_mul_of_nonneg_left hkn (Nat.cast_nonneg _)
  · simpa only [flatProc, heval_rep] using hrep

/-- **Non-vacuity / impossibility witness for HILL pseudoentropy**: a polynomial-time computable
deterministic sequence of words cannot have positive constant HILL pseudoentropy. -/
theorem not_hasHILLPseudoentropy_pure_of_polyTime {target : ℕ → List Bool}
    (htarget : ComputableInPolyTime target encUnary encBits) {c : ℝ} (hc : 0 < c) :
    ¬ HasHILLPseudoentropy (fun n => PMF.pure (target n)) (fun _ => c) := by
  rintro ⟨Y, hk, hind⟩
  let D : Distinguisher := fun n w => pure (decide (w = target n))
  have hD : IsPPT encBool D := by
    apply IsPPTOn.isPPT
    have hcmp : ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.2 = target p.1))
        (encPair encUnary encBits) encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.snd encUnary encBits)
        (htarget.comp (ComputableInPolyTime.fst encUnary encBits))
    simpa [D] using hcmp.isPPTOn
  have hneg := hind D hD
  have hgap_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-c) := by
    have hlt : (2 : ℝ) ^ (-c) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
    rw [Real.rpow_zero] at hlt
    linarith
  let δ : ℝ≥0 := Real.toNNReal (1 - (2 : ℝ) ^ (-c))
  have hδne : δ ≠ 0 := by
    intro hzero
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hzero
    rw [Real.coe_toNNReal _ hgap_pos.le, NNReal.coe_zero] at this
    linarith
  refine not_negligible_const hδne (negligible_of_eventually_le hneg ?_)
  filter_upwards [hk] with n hkn
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hgap_pos.le, Game.coe_advantage]
  have hreal : distinguishingGame (PMF.pure (target n)) (D n) = PMF.pure true := by
    simp [D, distinguishingGame_eq_bind]
  have hideal : (Game.succProbability (distinguishingGame (Y n) (D n)) : ℝ) =
      ((Y n) (target n)).toReal := by
    rw [Game.coe_succProbability, distinguishingGame_eq_bind]
    simp only [PMF.monad_bind_eq_bind, PMF.bind_apply]
    rw [tsum_eq_single (target n)]
    · simp [D]
    · intro w hw
      simp [D, hw]
  have hmass : ((Y n) (target n)).toReal ≤ (2 : ℝ) ^ (-c) :=
    (PMF.le_minEntropy_iff (Y n)).mp hkn (target n)
  rw [hreal, hideal]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one]
  have hnonneg : 0 ≤ 1 - ((Y n) (target n)).toReal := by
    have := PMF.toReal_apply_le_one (Y n) (target n)
    linarith
  rw [abs_of_nonneg hnonneg]
  linarith

end HILLPseudoentropy

/-! ### : Pairwise-independent / leftover-hash extraction stretching HILL pseudoentropy
into a length-expanding PRG
-/

section PairwiseIndependentExtraction

/-- Every pairwise-independent hash family is two-universal under the uniform seed distribution. -/
theorem isTwoUniversal_of_isPairwiseIndependentHash {ι X Y : Type*}
    [Fintype ι] [Nonempty ι] [Fintype Y] [DecidableEq Y] {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) :
    IsTwoUniversal (PMF.uniformOfFintype ι) h := by
  classical
  refine isTwoUniversal_iff_sum_ite_le.mpr fun x₁ x₂ hne => ?_
  have hY : Nonempty Y := ⟨h (Classical.arbitrary ι) x₁⟩
  have hpart : ({i : ι | h i x₁ = h i x₂} : Finset ι) =
      Finset.univ.biUnion (fun y : Y => {i : ι | h i x₁ = y ∧ h i x₂ = y}) := by
    ext i
    simp [eq_comm]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Y) : Set Y)
      (fun y : Y => ({i : ι | h i x₁ = y ∧ h i x₂ = y} : Finset ι)) := by
    intro y₁ _ y₂ _ hne'
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter] at hi₁ hi₂
    exact hne' (hi₁.2.1.symm.trans hi₂.2.1)
  have hdens : Finset.dens ({i : ι | h i x₁ = h i x₂} : Finset ι) =
      (Fintype.card Y : ℚ≥0)⁻¹ := by
    rw [Finset.dens_eq_card_div_card, hpart, Finset.card_biUnion hdisj, Nat.cast_sum,
      Finset.sum_div]
    have hterm (y : Y) :
        ((({i : ι | h i x₁ = y ∧ h i x₂ = y} : Finset ι).card : ℚ≥0) / Fintype.card ι) =
          ((Fintype.card Y : ℚ≥0) ^ 2)⁻¹ := by
      rw [← Finset.dens_eq_card_div_card]
      exact hh.dens_filter_apply_eq_and_apply_eq hne y y
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card Y : ℚ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  have hsum : (∑ s : ι, if h s x₁ = h s x₂ then (PMF.uniformOfFintype ι s).toReal else 0) =
      (Finset.dens ({i : ι | h i x₁ = h i x₂} : Finset ι) : ℝ) := by
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
      Finset.sum_ite, Finset.sum_const_zero, add_zero]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  refine le_of_eq ?_
  convert hsum.trans (by rw [hdens, NNRat.cast_inv, NNRat.cast_natCast])

/-- **Leftover hash lemma for pairwise-independent hash families**: every pairwise-independent
hash family extracts almost uniform bits from any source with small collision probability, even
when the hash seed is revealed. -/
theorem leftover_hash_of_isPairwiseIndependentHash {ι X Y : Type*}
    [Fintype ι] [Nonempty ι] [Finite X] [Fintype Y] [Nonempty Y] [DecidableEq Y] {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) (source : PMF X) :
    dist (seededHash (PMF.uniformOfFintype ι) source h)
        ((PMF.uniformOfFintype ι).bind fun s => (PMF.uniformOfFintype Y).map (s, ·)) ≤
      Real.sqrt (Fintype.card Y * collisionProbability source) / 2 :=
  (isTwoUniversal_of_isPairwiseIndependentHash hh).leftover_hash source

/-- Every pairwise-independent hash family is a strong `(k, √(|Y| · 2⁻ᵏ) / 2)`-extractor. -/
theorem isStrongExtractor_of_isPairwiseIndependentHash {ι X Y : Type*}
    [Fintype ι] [Nonempty ι] [Finite X] [Fintype Y] [Nonempty Y] [DecidableEq Y] {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) (k : ℝ) :
    IsStrongExtractor (fun x s => h s x) k (Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-k)) / 2) :=
  (isTwoUniversal_of_isPairwiseIndependentHash hh).isStrongExtractor k

/-- **Concrete leftover-hash extraction from concrete HILL pseudoentropy**: if `source` has
`(D_hash, k, ε)`-HILL pseudoentropy and `hash` is two-universal, then `(s, hash s source)` is
`(ε + √(|Output| · 2⁻ᵏ) / 2)`-indistinguishable from `(s, U_Output)` against `D`. -/
theorem HasConcreteHILLPseudoentropy.leftover_hash_extract {Seed Input Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Finite Input] [Fintype Output] [Nonempty Output]
    {source : PMF Input} {hash : Seed → Input → Output}
    {D : (Seed × Output → PMF Bool) → Prop} {D_hash : (Input → PMF Bool) → Prop}
    {k ε : ℝ}
    (hhash : IsTwoUniversal (PMF.uniformOfFintype Seed) hash)
    (hhill : HasConcreteHILLPseudoentropy source D_hash k ε)
    (hclosed : ∀ d, D d →
      D_hash (fun x => (PMF.uniformOfFintype Seed).bind fun s => d (s, hash s x))) :
    IndistinguishableOn
      (seededHash (PMF.uniformOfFintype Seed) source hash)
      (PMF.uniformOfFintype (Seed × Output)) D
      (ε + Real.sqrt (Fintype.card Output * (2 : ℝ) ^ (-k)) / 2) := by
  let _ := Fintype.ofFinite Input
  obtain ⟨witness, hmin, hind⟩ := hhill
  have h1 : IndistinguishableOn
      (seededHash (PMF.uniformOfFintype Seed) source hash)
      (seededHash (PMF.uniformOfFintype Seed) witness hash) D ε := by
    rw [seededHash_eq_bind, seededHash_eq_bind]
    refine hind.postprocess (fun x => (PMF.uniformOfFintype Seed).map fun s => (s, hash s x)) ?_
    intro d hd
    have heq : (fun x => ((PMF.uniformOfFintype Seed).map fun s => (s, hash s x)).bind d) =
        (fun x => (PMF.uniformOfFintype Seed).bind fun s => d (s, hash s x)) := by
      funext x
      simp [PMF.bind_map, Function.comp_def]
    rw [heq]
    exact hclosed d hd
  have h2 : IndistinguishableOn
      (seededHash (PMF.uniformOfFintype Seed) witness hash)
      (PMF.uniformOfFintype (Seed × Output)) D
      (Real.sqrt (Fintype.card Output * (2 : ℝ) ^ (-k)) / 2) := by
    refine IndistinguishableOn.of_dist_le ?_ D
    rw [← PMF.uniformOfFintype_prod]
    exact hhash.leftover_hash_of_mass_le witness ((PMF.le_minEntropy_iff witness).mp hmin)
  exact h1.trans h2

/-- Concrete finite PRG stretching a generator with concrete HILL pseudoentropy via a
pairwise-independent hash family. -/
def concreteExtractGenerator {SeedIn SeedHash Input Output : Type*}
    (G : PRG.Generator SeedIn Input) (hash : SeedHash → Input → Output) :
    PRG.Generator (SeedIn × SeedHash) (SeedHash × Output) :=
  ⟨fun p => (p.2, hash p.2 (G p.1))⟩

/-- The concrete extracted generator is strictly expanding whenever `|SeedIn| < |Output|`. -/
theorem concreteExtractGenerator_isExpanding {SeedIn SeedHash Input Output : Type*}
    [Fintype SeedIn] [Fintype SeedHash] [Nonempty SeedHash] [Fintype Output]
    (G : PRG.Generator SeedIn Input) (hash : SeedHash → Input → Output)
    (hlt : Fintype.card SeedIn < Fintype.card Output) :
    (concreteExtractGenerator G hash).IsExpanding := by
  rw [PRG.Generator.IsExpanding, Fintype.card_prod, Fintype.card_prod,
    mul_comm (Fintype.card SeedHash)]
  exact Nat.mul_lt_mul_of_pos_right hlt Fintype.card_pos

/-- Concrete security bound for `concreteExtractGenerator` with a pairwise-independent hash
family. -/
theorem concreteExtractGenerator_secure {SeedIn SeedHash Input Output : Type*}
    [Fintype SeedIn] [Nonempty SeedIn] [Fintype SeedHash] [Nonempty SeedHash]
    [Finite Input] [Fintype Output] [Nonempty Output] [DecidableEq Output]
    (G : PRG.Generator SeedIn Input) {hash : SeedHash → Input → Output}
    {D : PRG.Adversary (SeedHash × Output) → Prop} {D_hash : (Input → PMF Bool) → Prop}
    {k : ℝ} {ε : ℝ≥0}
    (hh : IsPairwiseIndependentHash hash)
    (hhill : HasConcreteHILLPseudoentropy G.outputDist D_hash k ε)
    (hclosed : ∀ d, D d →
      D_hash (fun x => (PMF.uniformOfFintype SeedHash).bind fun s => d (s, hash s x))) :
    (concreteExtractGenerator G hash).Secure D
      (ε + Real.toNNReal (Real.sqrt (Fintype.card Output * (2 : ℝ) ^ (-k)) / 2)) := by
  rw [← indistinguishableOn_uniform_iff_prgSecure]
  have hlaw : (concreteExtractGenerator G hash).outputDist =
      seededHash (PMF.uniformOfFintype SeedHash) G.outputDist hash := by
    rw [PRG.Generator.outputDist, PRG.Generator.outputDist, seededHash_eq_bind,
      ← PMF.uniformOfFintype_prod]
    simp [concreteExtractGenerator, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
  rw [hlaw, NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
  exact hhill.leftover_hash_extract (isTwoUniversal_of_isPairwiseIndependentHash hh) hclosed

end PairwiseIndependentExtraction

section UniformPRGFromHILL

/-- **Explicit leftover-hash extracted generator family.** Given a base generator `G` mapping
`srcLen n`-bit seeds to `inLen n`-bit strings, split an input seed of length
`srcLen n + outLen n * inLen n` into a source seed `x` and a flat Boolean hash matrix `A`, and
output `A ++ wordHash (outLen n) A (G x)`. When `srcLen n < outLen n`, this strictly expands
seed length `srcLen n + outLen n * inLen n` to `outLen n * inLen n + outLen n`. -/
def hillExtractFamily (G : List Bool → List Bool) (srcLen inLen outLen : ℕ → ℕ)
    (n : ℕ) (seed : List Bool) : List Bool :=
  let srcSeed := seed.take (srcLen n)
  let hashSeed := (seed.drop (srcLen n)).take (outLen n * inLen n)
  hashSeed ++ BitString.LinearHash.wordHash (outLen n) hashSeed (G srcSeed)

/-- Exact output length of `hillExtractFamily` on valid-length seeds. -/
theorem length_hillExtractFamily (G : List Bool → List Bool) (srcLen inLen outLen : ℕ → ℕ)
    (n : ℕ) {seed : List Bool} (hseed : seed.length = srcLen n + outLen n * inLen n) :
    (hillExtractFamily G srcLen inLen outLen n seed).length =
      outLen n * inLen n + outLen n := by
  simp only [hillExtractFamily, List.length_append, BitString.LinearHash.length_wordHash,
    List.length_take, List.length_drop, hseed, Nat.add_sub_cancel_left, min_self]

/-- Evaluating `hillExtractFamily` is uniformly polynomial-time whenever its components are. -/
@[program_certificate]
theorem isPolyTime_hillExtractFamily {G : List Bool → List Bool} {srcLen inLen outLen : ℕ → ℕ}
    (hG : ComputableInPolyTime G encBits encBits)
    (hsrc : ComputableInPolyTime srcLen encUnary encUnary)
    (hin : ComputableInPolyTime inLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => hillExtractFamily G srcLen inLen outLen p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let eIn := encPair encUnary encBits
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) eIn encUnary :=
    ComputableInPolyTime.fst encUnary encBits
  have hw : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) eIn encBits :=
    ComputableInPolyTime.snd encUnary encBits
  have hsrcSeed : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take (srcLen p.1))
      eIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput hw (hsrc.comp hn)
  have hmatLen : ComputableInPolyTime (fun p : ℕ × List Bool => outLen p.1 * inLen p.1)
      eIn encUnary :=
    ComputableInPolyTime.unary_mul.comp ((hout.comp hn).prod (hin.comp hn))
  have hhashSeed : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.2.drop (srcLen p.1)).take (outLen p.1 * inLen p.1))
      eIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hw (hsrc.comp hn)) hmatLen
  have hhashOut : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        BitString.LinearHash.wordHash (outLen p.1)
          ((p.2.drop (srcLen p.1)).take (outLen p.1 * inLen p.1)) (G (p.2.take (srcLen p.1))))
      eIn encBits :=
    BitString.LinearHash.computableInPolyTime_wordHash (hout.comp hn) hhashSeed (hG.comp hsrcSeed)
  exact ComputableInPolyTime.bitsAppend hhashSeed hhashOut

/-- The output distribution of `hillExtractFamily` on a uniform seed agrees with running
`LinearHash.extract (outLen n)` on the output of `G`. -/
theorem hillExtractFamily_distribution {G : List Bool → List Bool} {srcLen inLen outLen : ℕ → ℕ}
    (hlen : ∀ n seed, seed.length = srcLen n → (G seed).length = inLen n) (n : ℕ) :
    (BitString.uniformList (srcLen n + outLen n * inLen n)).map
        (hillExtractFamily G srcLen inLen outLen n) =
      ((BitString.uniformList (srcLen n)).map G).bind
        fun w => ProbComp.eval (BitString.LinearHash.extract (outLen n) w) := by
  rw [BitString.uniformList_add, PMF.map_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  have hxlen : x.length = srcLen n := BitString.length_of_mem_support_uniformList hx
  have hGlen : (G x).length = inLen n := hlen n x hxlen
  simp only [Function.comp_def, BitString.LinearHash.extract, bind_pure_comp, ProbComp.eval_map,
    BitString.eval_sampleList, hGlen, PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun A hA => ?_
  have hAlen : A.length = outLen n * inLen n := BitString.length_of_mem_support_uniformList hA
  simp [hillExtractFamily, ← hxlen, ← hAlen]

/-- **Computational leftover-hash lemma for fixed-length HILL pseudoentropy.** Applying
`BitString.LinearHash.extract (outLen n)` to any fixed-length ensemble with HILL pseudoentropy
at least `k n` produces words computationally indistinguishable from uniform of length
`outLen n * inLen n + outLen n`, provided the leftover-hash error
`√(2^(outLen n) · 2^(-k n)) / 2` is negligible. -/
theorem linearHash_extract_indistinguishable_of_fixedLengthHILL
    {X : ℕ → PMF (List Bool)} {inLen outLen : ℕ → ℕ} {k : ℕ → ℝ}
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hhill : HasFixedLengthHILLPseudoentropy X inLen k)
    (herr : Negligible fun n =>
      Real.toNNReal (Real.sqrt ((2 : ℝ) ^ outLen n * (2 : ℝ) ^ (-k n)) / 2)) :
    ComputationallyIndistinguishable
      (fun n => (X n).bind fun w => ProbComp.eval (BitString.LinearHash.extract (outLen n) w))
      (fun n => BitString.uniformList (outLen n * inLen n + outLen n)) := by
  obtain ⟨Y, hYsupp, hYk, hXY⟩ := hhill
  have hextractPPT : IsPPT encBits (fun n w => BitString.LinearHash.extract (outLen n) w) := by
    apply IsPPTOn.isPPT
    exact BitString.LinearHash.isPPTOn_extract
      (hout.comp (ComputableInPolyTime.fst encUnary encBits))
      (ComputableInPolyTime.snd encUnary encBits)
  have hstep1 : ComputationallyIndistinguishable
      (fun n => (X n).bind fun w => ProbComp.eval (BitString.LinearHash.extract (outLen n) w))
      (fun n => (Y n).bind fun w => ProbComp.eval (BitString.LinearHash.extract (outLen n) w)) :=
    hXY.bind hextractPPT
  have hstep2 : ComputationallyIndistinguishable
      (fun n => (Y n).bind fun w => ProbComp.eval (BitString.LinearHash.extract (outLen n) w))
      (fun n => BitString.uniformList (outLen n * inLen n + outLen n)) := by
    intro adversary _
    refine negligible_of_eventually_le herr ?_
    filter_upwards [hYk] with n hkn
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    let Yf : PMF (BitString (inLen n)) := ofLengthSupport (Y n) (inLen n)
    have hYf : Yf.map List.ofFn = Y n := map_ofFn_ofLengthSupport (hYsupp n)
    have hminYf : k n ≤ PMF.minEntropy Yf := by
      rwa [minEntropy_ofLengthSupport (hYsupp n)]
    have hcoll : collisionProbability Yf ≤ (2 : ℝ) ^ (-k n) :=
      (PMF.collisionProbability_le_rpow_neg_minEntropy Yf).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hminYf))
    have hlhl := BitString.LinearHash.extract_dist_bind_le (m := outLen n) Yf
      (fun w => ProbComp.eval (adversary n w))
    rw [hYf] at hlhl
    have hdist_adv :
        (Game.advantage
            (distinguishingGame
              ((Y n).bind fun w => ProbComp.eval (BitString.LinearHash.extract (outLen n) w))
              (adversary n))
            (distinguishingGame
              (BitString.uniformList (outLen n * inLen n + outLen n))
              (adversary n)) : ℝ) ≤
          dist
            (((Y n).bind fun w => ProbComp.eval (BitString.LinearHash.extract (outLen n) w)).bind
              fun w => ProbComp.eval (adversary n w))
            ((BitString.uniformList (outLen n * inLen n + outLen n)).bind
              fun w => ProbComp.eval (adversary n w)) := by
      simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind] using
        coe_advantage_le_dist
          (((Y n).bind fun w => ProbComp.eval (BitString.LinearHash.extract (outLen n) w)).bind
            fun w => ProbComp.eval (adversary n w))
          ((BitString.uniformList (outLen n * inLen n + outLen n)).bind
            fun w => ProbComp.eval (adversary n w))
    refine hdist_adv.trans (hlhl.trans ?_)
    gcongr
  exact hstep1.trans hstep2

/-- **Leftover-hash extraction stretches a HILL pseudoentropy generator into an expanding
pseudorandom family.** -/
theorem hillExtractFamily_indistinguishable {G : List Bool → List Bool}
    {srcLen inLen outLen : ℕ → ℕ} {k : ℕ → ℝ}
    (hlen : ∀ n seed, seed.length = srcLen n → (G seed).length = inLen n)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hhill : HasFixedLengthHILLPseudoentropy
      (fun n => (BitString.uniformList (srcLen n)).map G) inLen k)
    (herr : Negligible fun n =>
      Real.toNNReal (Real.sqrt ((2 : ℝ) ^ outLen n * (2 : ℝ) ^ (-k n)) / 2)) :
    ComputationallyIndistinguishable
      (fun n => (BitString.uniformList (srcLen n + outLen n * inLen n)).map
        (hillExtractFamily G srcLen inLen outLen n))
      (fun n => BitString.uniformList (outLen n * inLen n + outLen n)) := by
  have heq : (fun n => (BitString.uniformList (srcLen n + outLen n * inLen n)).map
        (hillExtractFamily G srcLen inLen outLen n)) =
      (fun n => ((BitString.uniformList (srcLen n)).map G).bind
        fun w => ProbComp.eval (BitString.LinearHash.extract (outLen n) w)) :=
    funext (hillExtractFamily_distribution hlen)
  rw [heq]
  exact linearHash_extract_indistinguishable_of_fixedLengthHILL hout hhill herr

/-- A linear extraction slack `outLen n + 2 * n ≤ k n` makes the leftover-hash error
negligible. -/
theorem negligible_leftoverHash_error_of_linear_slack {outLen : ℕ → ℕ} {k : ℕ → ℝ}
    (hslack : ∀ᶠ n in atTop, (outLen n : ℝ) + 2 * (n : ℝ) ≤ k n) :
    Negligible fun n =>
      Real.toNNReal (Real.sqrt ((2 : ℝ) ^ outLen n * (2 : ℝ) ^ (-k n)) / 2) := by
  have hgeo : Negligible fun n => ((1 / 2 : ℝ≥0) ^ n) :=
    negligible_geometric (by norm_num)
  refine negligible_of_eventually_le hgeo ?_
  filter_upwards [hslack] with n hn
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
  have hexp : (2 : ℝ) ^ outLen n * (2 : ℝ) ^ (-k n) ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
    rw [← Real.rpow_natCast (2 : ℝ) (outLen n), ← Real.rpow_add two_pos]
    have hpow : ((1 / 2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
      rw [one_div, ← pow_mul, inv_pow, mul_comm n 2, Real.rpow_neg zero_le_two,
        ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    rw [hpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsqrt : Real.sqrt ((2 : ℝ) ^ outLen n * (2 : ℝ) ^ (-k n)) ≤ (1 / 2 : ℝ) ^ n := by
    calc
      Real.sqrt ((2 : ℝ) ^ outLen n * (2 : ℝ) ^ (-k n))
          ≤ Real.sqrt (((1 / 2 : ℝ) ^ n) ^ 2) := Real.sqrt_le_sqrt hexp
      _ = (1 / 2 : ℝ) ^ n := Real.sqrt_sq (by positivity)
  have hnn : (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) = (1 / 2 : ℝ) ^ n := by
    push_cast
    rfl
  rw [hnn]
  linarith [Real.sqrt_nonneg ((2 : ℝ) ^ outLen n * (2 : ℝ) ^ (-k n))]

/-- **From HILL computational pseudoentropy to a full length-expanding uniform strict-PPT PRG.**
If a polynomial-time fixed-length generator `G` mapping `n`-bit seeds to `inLen n`-bit outputs
has HILL pseudoentropy `k n` exceeding `outLen n + 1` with negligible leftover-hash error
(where `n < outLen n` and `0 < inLen n`), then leftover-hash extraction followed by seed-length
reindexing produces a uniform strict-PPT `PseudorandomGenerator` expanding every seed length by
one bit. -/
theorem exists_pseudorandomGenerator_of_hillPseudoentropy {G : List Bool → List Bool}
    {inLen outLen : ℕ → ℕ} {k : ℕ → ℝ}
    (hG : ComputableInPolyTime G encBits encBits)
    (hlen : ∀ seed, (G seed).length = inLen seed.length)
    (hinPos : ∀ n, 0 < inLen n)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hstretch : ∀ n, n < outLen n)
    (hhill : HasHILLPseudoentropy (generatorEnsemble G) k)
    (herr : Negligible fun n =>
      Real.toNNReal (Real.sqrt ((2 : ℝ) ^ outLen n * (2 : ℝ) ^ (-(k n - 1))) / 2)) :
    ∃ prg : List Bool → List Bool, PseudorandomGenerator prg (fun n => n + 1) := by
  have hin : ComputableInPolyTime inLen encUnary encUnary := PRG.polyTime_length hG hlen
  have hsupp : ∀ n w, w ∈ (generatorEnsemble G n).support → w.length = inLen n := by
    intro n w hw
    obtain ⟨seed, hseed, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    rw [hlen, BitString.length_of_mem_support_uniformList hseed]
  have hfixed := hhill.toFixedLength hin hsupp
  let totalSeed : ℕ → ℕ := fun n => n + outLen n * inLen n
  have htotalSeed : ComputableInPolyTime totalSeed encUnary encUnary := by
    dsimp only [totalSeed]
    fun_prop
  have hge : ∀ n, n + 1 ≤ totalSeed n := fun n => by
    have h1 : 1 ≤ outLen n * inLen n :=
      Nat.mul_pos (Nat.pos_of_ne_zero (by have := hstretch n; omega)) (hinPos n)
    dsimp only [totalSeed]
    omega
  let rawGen : ℕ → List Bool → List Bool := hillExtractFamily G id inLen outLen
  let oneBitGen : ℕ → List Bool → List Bool := fun n seed => (rawGen n seed).take (totalSeed n + 1)
  have hrawPoly : ComputableInPolyTime (fun p : ℕ × List Bool => rawGen p.1 p.2)
      (encPair encUnary encBits) encBits :=
    isPolyTime_hillExtractFamily hG (ComputableInPolyTime.of_eq fun _ => rfl) hin hout
  have honeBitPoly : ComputableInPolyTime (fun p : ℕ × List Bool => oneBitGen p.1 p.2)
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput hrawPoly
      (ComputableInPolyTime.unary_succ.comp
        (htotalSeed.comp (ComputableInPolyTime.fst encUnary encBits)))
  have hrawInd := hillExtractFamily_indistinguishable (srcLen := id)
    (fun n seed hseed => by simpa [hseed] using hlen seed) hout hfixed herr
  have honeBitInd : ComputationallyIndistinguishable
      (fun n => (BitString.uniformList (totalSeed n)).map (oneBitGen n))
      (fun n => BitString.uniformList (totalSeed n + 1)) := by
    have hmap := hrawInd.map (f := fun n word => word.take (totalSeed n + 1))
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.snd encUnary encBits)
        (ComputableInPolyTime.unary_succ.comp
          (htotalSeed.comp (ComputableInPolyTime.fst encUnary encBits))))
    have hle (n : ℕ) : totalSeed n + 1 ≤ outLen n * inLen n + outLen n := by
      have := hstretch n
      dsimp only [totalSeed]
      omega
    simpa only [oneBitGen, rawGen, totalSeed, id, PMF.map_comp, Function.comp_def,
      BitString.uniformList_take (hle _)] using hmap
  have houtput (n : ℕ) (seed : List Bool) (hseed : seed.length = totalSeed n) :
      (oneBitGen n seed).length = totalSeed n + 1 := by
    have hle : totalSeed n + 1 ≤ outLen n * inLen n + outLen n := by
      have := hstretch n
      dsimp only [totalSeed]
      omega
    dsimp only [oneBitGen, rawGen]
    rw [List.length_take, length_hillExtractFamily G id inLen outLen n hseed, Nat.min_eq_left hle]
  exact ⟨_, GeneratorReindex.pseudorandomGenerator htotalSeed hge honeBitPoly houtput honeBitInd⟩

/-- **Four-way cryptographic equivalence**: in the uniform strict-PPT model, the existence of
(1) a one-way function, (2) a pseudorandom generator, (3) a polynomial-time strictly expanding
uniformly next-bit unpredictable generator, and (4) a polynomial-time fixed-length generator
whose output has HILL computational pseudoentropy at least `3 * n + 2` (with positive output
length) are all mutually equivalent. -/
theorem oneWay_prg_nextBit_hill_equivalences :
    ((∃ f : List Bool → List Bool, OneWay f) ↔
      ∃ (G : List Bool → List Bool) (ℓ : ℕ → ℕ), PseudorandomGenerator G ℓ) ∧
    ((∃ (G : List Bool → List Bool) (ℓ : ℕ → ℕ), PseudorandomGenerator G ℓ) ↔
      ∃ (G : List Bool → List Bool) (ℓ : ℕ → ℕ),
        ComputableInPolyTime G encBits encBits ∧
        (∀ seed, (G seed).length = ℓ seed.length) ∧
        (∀ n, n < ℓ n) ∧
        UniformNextBitUnpredictable (generatorEnsemble G) ℓ) ∧
    ((∃ (G : List Bool → List Bool) (ℓ : ℕ → ℕ), PseudorandomGenerator G ℓ) ↔
      ∃ (G : List Bool → List Bool) (inLen : ℕ → ℕ),
        ComputableInPolyTime G encBits encBits ∧
        (∀ seed, (G seed).length = inLen seed.length) ∧
        (∀ n, 0 < inLen n) ∧
        HasHILLPseudoentropy (generatorEnsemble G) (fun n => (3 * n + 2 : ℝ))) := by
  refine ⟨exists_oneWay_iff_exists_pseudorandomGenerator, ?_, ?_⟩
  · constructor
    · rintro ⟨G, ℓ, hG⟩
      exact ⟨G, ℓ, hG.polyTime, hG.length_eq, hG.stretch,
        (pseudorandomGenerator_iff_nextBitUnpredictable hG.polyTime hG.length_eq hG.stretch).mp hG⟩
    · rintro ⟨G, ℓ, hpoly, hlen, hstretch, hunpred⟩
      exact ⟨G, ℓ,
        (pseudorandomGenerator_iff_nextBitUnpredictable hpoly hlen hstretch).mpr hunpred⟩
  · constructor
    · rintro ⟨G, ℓ, hG⟩
      have h1 := hG.truncate (fun n => n + 1) (by polytime) hG.stretch fun n => Nat.lt_succ_self n
      have hamp := h1.amplify (fun n => 3 * n + 2) (by polytime) fun n => by omega
      refine ⟨_, fun n => 3 * n + 2, hamp.polyTime, hamp.length_eq,
        fun n => by dsimp only; omega, ?_⟩
      have hhill := (PseudorandomGenerator.hasFixedLengthHILLPseudoentropy hamp).toHILL
      exact hhill.mono (Eventually.of_forall fun n => by push_cast; linarith)
    · rintro ⟨G, inLen, hpoly, hlen, hinPos, hhill⟩
      have herr : Negligible fun n =>
          Real.toNNReal
            (Real.sqrt ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (-((3 * n + 2 : ℝ) - 1))) / 2) :=
        negligible_leftoverHash_error_of_linear_slack (outLen := fun n => n + 1)
          (k := fun n => (3 * n + 2 : ℝ) - 1)
          (Eventually.of_forall fun n => by push_cast; linarith)
      obtain ⟨prg, hprg⟩ := exists_pseudorandomGenerator_of_hillPseudoentropy hpoly hlen hinPos
        (outLen := fun n => n + 1) (by polytime) (fun n => Nat.lt_succ_self n) hhill herr
      exact ⟨prg, fun n => n + 1, hprg⟩

end UniformPRGFromHILL

/-! ### : Concrete non-vacuity and separation witnesses -/

section ConcreteWitnesses

/-- The uniform word ensemble is trivially uniformly next-bit unpredictable. -/
theorem uniformNextBitUnpredictable_uniformList (length : ℕ → ℕ) :
    UniformNextBitUnpredictable (fun n => BitString.uniformList (length n)) length := by
  intro P _
  refine negligible_of_le negligible_zero fun n => le_of_eq ?_
  have hgame : uniformNextBitGame (fun m => BitString.uniformList (length m)) length P n =
      PMF.uniformOfFintype Bool := by
    unfold uniformNextBitGame
    split_ifs with hlen
    · let _ : Nonempty (Fin (length n)) := ⟨⟨0, hlen⟩⟩
      trans (PMF.uniformOfFintype (Fin (length n))).bind fun _ => PMF.uniformOfFintype Bool
      · refine PMF.bind_congr_on_support _ _ _ fun i _ => nextBitGameAt_uniformList i.isLt _
      · exact PMF.bind_const _ _
    · rfl
  simp [hgame, Game.guessingAdvantage]

/-- The uniform word ensemble has fixed-length HILL pseudoentropy equal to its bit length. -/
theorem hasFixedLengthHILLPseudoentropy_uniformList (length : ℕ → ℕ) :
    HasFixedLengthHILLPseudoentropy (fun n => BitString.uniformList (length n)) length
      (fun n => (length n : ℝ)) :=
  ⟨fun n => BitString.uniformList (length n),
    fun _ _ hw => BitString.length_of_mem_support_uniformList hw,
    Eventually.of_forall fun n => le_of_eq (minEntropy_uniformList (length n)).symm,
    ComputationallyIndistinguishable.refl _⟩

/-- The constant all-zero ensemble fails `HasHILLPseudoentropy` for every positive entropy
threshold `c > 0`, confirming non-vacuity of `HasHILLPseudoentropy`. -/
theorem not_hasHILLPseudoentropy_replicate_false {c : ℝ} (hc : 0 < c) :
    ¬ HasHILLPseudoentropy (fun n => PMF.pure (List.replicate n false)) (fun _ => c) := by
  have hpoly : ComputableInPolyTime (fun n => List.replicate n false) encUnary encBits := by
    polytime
  exact not_hasHILLPseudoentropy_pure_of_polyTime hpoly hc

/-- The trivial zero-appending expanding map `s ↦ s ++ [false]` is NOT uniformly next-bit
unpredictable, confirming non-vacuity of `UniformNextBitUnpredictable` and Yao's equivalence. -/
theorem not_uniformNextBitUnpredictable_append_false :
    ¬ UniformNextBitUnpredictable
      (generatorEnsemble fun seed => seed ++ [false]) (fun n => n + 1) := by
  intro hunpred
  let P : NextBitPredictor := fun n i _ =>
    if i = n then pure false else ProbComp.uniform Bool
  have hP : IsPPTNextBitPredictor P := by
    unfold IsPPTNextBitPredictor P
    let eIn := encPair (encPair encUnary encUnary) encBits
    have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1) eIn encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp
        (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)
    have hi : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2) eIn encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp
        (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)
    exact IsPPTOn.ite (ComputableInPolyTime.decide_eq' hi hn)
      (ComputableInPolyTime.const false).isPPTOn (isPPTOn_uniform_bool eIn)
  have hneg := hunpred P hP
  have hsucc (n : ℕ) :
      (Game.guessingAdvantage
        (uniformNextBitGame (generatorEnsemble fun seed => seed ++ [false]) (fun m => m + 1) P n) :
        ℝ) = 1 / (2 * (n + 1 : ℝ)) := by
    rw [Game.coe_guessingAdvantage]
    have hpos : 0 < n + 1 := Nat.succ_pos n
    simp only [uniformNextBitGame, dite_eq_left hpos]
    rw [Game.succProbability_uniform]
    simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin]
    have hterm (i : Fin (n + 1)) :
        (Game.succProbability
          (nextBitGameAt (generatorEnsemble (fun seed => seed ++ [false]) n) i.val (P n i.val)) :
          ℝ) = if i.val = n then 1 else 1 / 2 := by
      split_ifs with heq
      · have htrue :
            nextBitGameAt (generatorEnsemble (fun seed => seed ++ [false]) n) i.val (P n i.val) =
              PMF.pure true := by
          simp only [nextBitGameAt, P, ite_eq_left heq, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure, PMF.pure_bind]
          trans (generatorEnsemble (fun seed => seed ++ [false]) n).bind fun _ => PMF.pure true
          · refine PMF.bind_congr_on_support _ _ _ fun w hw => ?_
            obtain ⟨seed, hseed, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
            have hslen : seed.length = n := BitString.length_of_mem_support_uniformList hseed
            rw [heq, ← drop_headD_eq_getD, ← hslen, List.drop_left]
            rfl
          · exact PMF.bind_const _ _
        simp [htrue, Game.succProbability]
      · have hfair :
            nextBitGameAt (generatorEnsemble (fun seed => seed ++ [false]) n) i.val (P n i.val) =
              PMF.uniformOfFintype Bool := by
          simp only [nextBitGameAt, P, ite_eq_right heq, ProbComp.eval_uniform,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
          trans (generatorEnsemble (fun seed => seed ++ [false]) n).bind
              fun _ => PMF.uniformOfFintype Bool
          · refine PMF.bind_congr_on_support _ _ _ fun w _ => ?_
            ext c
            simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_bool,
              Fintype.card_bool, Nat.cast_ofNat]
            cases w.getD i.val false <;> cases c <;> simp
          · exact PMF.bind_const _ _
        simp [hfair, Game.succProbability, ENNReal.toNNReal_ofNat]
    simp only [hterm]
    have hsum :
        (∑ i : Fin (n + 1), (if i.val = n then (1 : ℝ) else 1 / 2)) =
          ((n + 1 : ℝ) + 1) / 2 := by
      have hsplit : ∀ i : Fin (n + 1),
          (if i.val = n then (1 : ℝ) else 1 / 2) = 1 / 2 + if i.val = n then 1 / 2 else 0 := by
        intro i
        split_ifs <;> ring
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hsingle : (∑ i : Fin (n + 1), if i.val = n then (1 / 2 : ℝ) else 0) = 1 / 2 := by
        rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
        · simp
        · intro j _ hj
          have hne : j.val ≠ n := fun h => hj (Fin.ext h)
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsingle]
      push_cast
      ring
    rw [hsum]
    push_cast
    have hdiff : (((n : ℝ) + 1 + 1) / 2) / ((n : ℝ) + 1) - 1 / 2 = 1 / (2 * ((n : ℝ) + 1)) := by
      field_simp
      ring
    rw [hdiff, abs_of_pos (by positivity)]
  have hlim := (negligible_iff_coe.mp hneg) 1
  simp only [pow_one] at hlim
  have hev : ∀ᶠ (n : ℕ) in atTop, (1 / 4 : ℝ) ≤ (n : ℝ) *
      (Game.guessingAdvantage
        (uniformNextBitGame (generatorEnsemble fun seed => seed ++ [false]) (fun m => m + 1) P n) :
        ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hsucc n]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have hle : (1 / 4 : ℝ) ≤ 0 :=
    ge_of_tendsto hlim hev
  linarith

end ConcreteWitnesses

end Cslib.Crypto.PRG.HILL
