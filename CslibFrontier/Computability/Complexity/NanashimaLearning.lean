module

public import CslibFrontier.Computability.Complexity.DistributionalLearning
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Complexity.OneWayDiagonalization

/-!
# Infinitely-often one-way functions from distribution-specific heuristic learning hardness

This module proves, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), that for any polynomial-time evaluable concept class `(s, eval)` and any
polynomial-time samplable (`PSamp`) example ensemble `ρ`, if `(s, eval)` is not efficiently
distribution-specific heurPAC-learnable over `ρ`, then there exists an infinitely-often one-way
function (`CslibFrontier.Computability.Complexity.InfinitelyOftenOneWay`).

Specializing to the canonical straight-line NAND circuit evaluator `evalNandCircuit` gives the
`P/poly` specialization.

## Proof overview

1. **Countable enumeration and diagonalization of PPT inverters:** Every finite-state
   `MultiTapePTM` is transported to a `Fin m` state space, yielding a countable enumeration of all
   uniform strict-PPT inverters up to distributional equality. Combining finite prefixes via
   verifiable inversion shows that if no single PPT inverter succeeds on a scheduled function `f`
   with probability `≥ 1 - 1 / q(sched k)` for all sufficiently large `k`, then `f` is an
   infinitely-often `(1 / q)`-weak one-way function on an infinite set `S`.
2. **Infinitely-often Yao amplification:** Output-length normalization (`OneWayNormalization`),
   pointwise planted-slot Yao amplification (`OneWayAmplification.parallelCore`), and schedule
   reindexing (`OneWayReindex.reindex`) upgrade any infinitely-often weak one-way function to an
   infinitely-often strong one-way function (`InfinitelyOftenOneWay`).
3. **Sample-generation inversion and Occam's razor:** Assuming no infinitely-often one-way function
   exists, the sample-generation map `(r, coins₁, ..., coins_m) ↦ (k, [(xᵢ, eval n r xᵢ)])` admits
   a single PPT inverter succeeding on all `k ≥ K₀` (patched for `k < K₀` by finite enumeration
   over `{0, 1}^{s(n)}`). Taking `m = ε⁻¹ (s(n) + δ⁻¹ + η⁻¹ + 4)` examples, a union bound over
   `2^{s(n)}` candidate representations and Markov's inequality produce an efficient
   distribution-specific heurPAC learner for `(s, eval)` over `ρ`.

## Main results

* `CslibFrontier.Computability.Complexity.ioOWF_of_not_heurPACOn`: general theorem for any
  polynomial-time evaluable
  concept class `(s, eval)` and `PSamp` ensemble `ρ`.
* `CslibFrontier.Computability.Complexity.nanashima_ioOWF_of_not_heurPAC_PPoly`: specialization to
  `evalNandCircuit`
  (straight-line NAND circuit specialization).
* `CslibFrontier.Computability.Complexity.isHeurPACLearnableOn_const_false`: base-case witness that
  a constant
  concept class is efficiently heurPAC-learnable on every ensemble.
* `CslibFrontier.Computability.Complexity.not_infinitelyOftenOneWay_const_nil`: sharpness witness
  that a constant
  function is not infinitely-often one-way.

-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib Cslib.BitString Cslib.Complexity Cslib.Crypto Cslib.Probability Filter
  Turing Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Base-case and sharpness witnesses -/

/-- Base-case witness under standard Lean axioms: the constant-`false` evaluation rule is
efficiently distribution-specific heurPAC-learnable over every ensemble `ρ`. -/
theorem isHeurPACLearnableOn_const_false (s : ℕ → ℕ) (ρ : Ensemble) :
    IsHeurPACLearnableOn s (fun _ _ _ => false) ρ := by
  let L : SampleLearner :=
    { sampleSize := fun _ => 0
      learn := fun _ => pure []
      evalH := fun _ => false }
  have hLeff : L.IsEfficient :=
    { sampleSize_poly := ComputableInPolyTime.const 0
      learn_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
      evalH_poly := ComputableInPolyTime.const false }
  refine ⟨L, hLeff, fun n epsInv deltaInv etaInv he hd heta => ?_⟩
  have hlearn : ∀ r : List Bool,
      L.LearnsConceptOn n (fun _ => false) (ρ.dist n) (1 / (epsInv : ℝ)) (1 / (deltaInv : ℝ))
        (n, epsInv, deltaInv, etaInv) := fun _ => by
    have hrun : L.runDist (fun _ => false) (ρ.dist n) (n, epsInv, deltaInv, etaInv) =
        PMF.pure [] := by
      rw [SampleLearner.runDist_eq]
      simp [L]
    have herr : sampleError L.evalH n [] (fun _ => false) (ρ.dist n) = 0 :=
      sampleError_eq_zero_of_eq (fun _ => rfl) (ρ.dist n)
    have hmem : ([] : List Bool) ∈
        {h | sampleError L.evalH n h (fun _ => false) (ρ.dist n) ≤ 1 / (epsInv : ℝ)} := by
      simp only [Set.mem_ofPred_eq, herr]
      positivity
    rw [SampleLearner.learnsConceptOn_iff, hrun, PMF.toOuterMeasure_pure_apply]
    simp only [hmem, ↓reduceIte, ENNReal.toReal_one]
    have : (0 : ℝ) ≤ 1 / (deltaInv : ℝ) := by positivity
    linarith
  have hsupp : (BitString.uniformList (s n)).support ⊆
      {r : List Bool | r.length = s n ∧
        L.LearnsConceptOn n (fun _ => false) (ρ.dist n) (1 / (epsInv : ℝ))
          (1 / (deltaInv : ℝ)) (n, epsInv, deltaInv, etaInv)} := fun r hr =>
    ⟨supportedOnLength_uniformList (s n) r hr, hlearn r⟩
  rw [toOuterMeasure_eq_one_of_support_subset _ hsupp, ENNReal.toReal_one]
  have : (0 : ℝ) ≤ 1 / (etaInv : ℝ) := by positivity
  linarith

/-- Sharpness witness under standard Lean axioms: the constant empty-word function is not
infinitely-often one-way. -/
theorem not_infinitelyOftenOneWay_const_nil :
    ¬InfinitelyOftenOneWay (fun _ : List Bool => ([] : List Bool)) := by
  intro h
  obtain ⟨S, hSinf, hsec⟩ := h.infSecure
  let inv : Inverter := fun _ _ => pure []
  have hinv : IsPPT encBits inv :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  obtain ⟨N, hN⟩ := hsec inv hinv 1
  obtain ⟨n, hnS, hnN⟩ := hSinf.exists_gt (max N 1)
  have hsucc : Game.succProbability
      (ProbComp.eval (inversionGame (fun _ => ([] : List Bool)) inv n)) = 1 := by
    simp [inversionGame, inversionExperiment, inv, Game.succProbability]
  have hle := hN n hnS (le_trans (le_max_left N 1) hnN.le)
  rw [hsucc, pow_one] at hle
  have hgt : (1 : ℝ≥0) < (n + 1 : ℝ≥0) := by
    have : 1 < n + 1 := by omega
    exact_mod_cast this
  exact not_lt_of_ge hle (inv_lt_one_of_one_lt₀ hgt)

/-! ### Part 3: Parameter pairing, sample generator, and Occam's razor -/

private def packParams (p : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  Nat.pair (Nat.pair p.1 p.2.1) (Nat.pair p.2.2.1 p.2.2.2)

private def unpackParams (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let ab := Nat.unpair k
  let p1 := Nat.unpair ab.1
  let p2 := Nat.unpair ab.2
  (p1.1, p1.2, p2.1, p2.2)

private theorem unpackParams_packParams (p : ℕ × ℕ × ℕ × ℕ) :
    unpackParams (packParams p) = p := by
  rcases p with ⟨n, e, d, η⟩
  simp [packParams, unpackParams, Nat.unpair_pair]

private theorem packParams_bounds (p : ℕ × ℕ × ℕ × ℕ) :
    p.1 ≤ packParams p ∧ p.2.1 ≤ packParams p ∧ p.2.2.1 ≤ packParams p ∧
      p.2.2.2 ≤ packParams p := by
  have h1 : p.1 ≤ Nat.pair p.1 p.2.1 := by
    have := Nat.unpair_left_le (Nat.pair p.1 p.2.1); rwa [Nat.unpair_pair] at this
  have h2 : p.2.1 ≤ Nat.pair p.1 p.2.1 := by
    have := Nat.unpair_right_le (Nat.pair p.1 p.2.1); rwa [Nat.unpair_pair] at this
  have h3 : p.2.2.1 ≤ Nat.pair p.2.2.1 p.2.2.2 := by
    have := Nat.unpair_left_le (Nat.pair p.2.2.1 p.2.2.2); rwa [Nat.unpair_pair] at this
  have h4 : p.2.2.2 ≤ Nat.pair p.2.2.1 p.2.2.2 := by
    have := Nat.unpair_right_le (Nat.pair p.2.2.1 p.2.2.2); rwa [Nat.unpair_pair] at this
  have hL : Nat.pair p.1 p.2.1 ≤ packParams p := by
    have := Nat.unpair_left_le (packParams p); rwa [packParams, Nat.unpair_pair] at this
  have hR : Nat.pair p.2.2.1 p.2.2.2 ≤ packParams p := by
    have := Nat.unpair_right_le (packParams p); rwa [packParams, Nat.unpair_pair] at this
  exact ⟨h1.trans hL, h2.trans hL, h3.trans hR, h4.trans hR⟩

private theorem computable_packParams :
    ComputableInPolyTime packParams encLearnParams encUnary := by
  unfold packParams
  rw [encLearnParams_eq]
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.1)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encUnary := by fun_prop
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encUnary := by fun_prop
  have h3 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encUnary := by fun_prop
  have h4 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encUnary := by fun_prop
  exact ComputableInPolyTime.unary_pair.comp
    ((ComputableInPolyTime.unary_pair.comp (h1.prod h2)).prod
      (ComputableInPolyTime.unary_pair.comp (h3.prod h4)))

private theorem computable_natSqrt :
    ComputableInPolyTime Nat.sqrt encUnary encUnary := by
  have heq : Nat.sqrt = fun k => Nat.findGreatest (fun r => r * r ≤ k) k := by
    funext k
    refine le_antisymm ?_ ?_
    · exact Nat.le_findGreatest (Nat.sqrt_le_self k) (Nat.sqrt_le k)
    · exact Nat.le_sqrt.mpr
        (Nat.findGreatest_spec (P := fun r => r * r ≤ k) (Nat.zero_le k) (by simp))
  rw [heq]
  have hpred : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 * p.2 ≤ p.1))
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.snd encUnary encUnary)
        (ComputableInPolyTime.snd encUnary encUnary))
      (ComputableInPolyTime.fst encUnary encUnary)
  exact ComputableInPolyTime.findGreatest ComputableInPolyTime.id' hpred

private theorem computable_unpair :
    ComputableInPolyTime Nat.unpair encUnary (encPair encUnary encUnary) := by
  have hrem : ComputableInPolyTime (fun k : ℕ => k - Nat.sqrt k * Nat.sqrt k)
      encUnary encUnary :=
    ComputableInPolyTime.unary_sub' .id'
      (ComputableInPolyTime.unary_mul' computable_natSqrt computable_natSqrt)
  have hlt : ComputableInPolyTime (fun k : ℕ => decide (k - Nat.sqrt k * Nat.sqrt k < Nat.sqrt k))
      encUnary encBool :=
    ComputableInPolyTime.unary_lt' hrem computable_natSqrt
  have h1 : ComputableInPolyTime
      (fun k : ℕ => if k - Nat.sqrt k * Nat.sqrt k < Nat.sqrt k
        then k - Nat.sqrt k * Nat.sqrt k else Nat.sqrt k) encUnary encUnary :=
    ComputableInPolyTime.ite_decide hlt hrem computable_natSqrt
  have h2 : ComputableInPolyTime
      (fun k : ℕ => if k - Nat.sqrt k * Nat.sqrt k < Nat.sqrt k
        then Nat.sqrt k else k - Nat.sqrt k * Nat.sqrt k - Nat.sqrt k) encUnary encUnary :=
    ComputableInPolyTime.ite_decide hlt computable_natSqrt
      (ComputableInPolyTime.unary_sub' hrem computable_natSqrt)
  have hprod := h1.prod h2
  convert hprod using 1
  funext k
  unfold Nat.unpair
  dsimp only
  split_ifs <;> rfl

private theorem computable_unpackParams :
    ComputableInPolyTime unpackParams encUnary encLearnParams := by
  unfold unpackParams
  rw [encLearnParams_eq]
  have hp1 :=
    computable_unpair.comp ((ComputableInPolyTime.fst encUnary encUnary).comp computable_unpair)
  have hp2 :=
    computable_unpair.comp ((ComputableInPolyTime.snd encUnary encUnary).comp computable_unpair)
  exact ((ComputableInPolyTime.fst encUnary encUnary).comp hp1).prod
    (((ComputableInPolyTime.snd encUnary encUnary).comp hp1).prod
      (((ComputableInPolyTime.fst encUnary encUnary).comp hp2).prod
        ((ComputableInPolyTime.snd encUnary encUnary).comp hp2)))

private theorem uniformList_map_listRows_eq_drawLabeledSample
    (f : List Bool → Bool) (evalSamp : List Bool → List Bool) (rLen m : ℕ) :
    (BitString.uniformList (m * rLen)).map (fun pool =>
      (BitString.listRows m rLen pool).map fun c => (evalSamp c, f (evalSamp c))) =
      drawLabeledSample f ((BitString.uniformList rLen).map evalSamp) m := by
  induction m with
  | zero =>
    simp [drawLabeledSample_zero, BitString.listRows]
  | succ m ih =>
    have hmul : (m + 1) * rLen = rLen + m * rLen := by ring
    rw [hmul, drawLabeledSample_succ, PMF.bind_map]
    have hlhs : (BitString.uniformList (rLen + m * rLen)).map
        (fun pool => (BitString.listRows (m + 1) rLen pool).map fun c =>
          (evalSamp c, f (evalSamp c))) =
      (BitString.uniformList (rLen + m * rLen)).bind (fun pool =>
        PMF.pure ((BitString.listRows (m + 1) rLen (pool.take rLen ++ pool.drop rLen)).map
          fun c => (evalSamp c, f (evalSamp c)))) := by
      simp only [PMF.map, Function.comp_def, List.take_append_drop]
    rw [hlhs, BitString.uniformList_bind_split rLen (m * rLen)
      (next := fun head tail => PMF.pure ((BitString.listRows (m + 1) rLen (head ++ tail)).map
        fun c => (evalSamp c, f (evalSamp c))))]
    refine PMF.bind_congr_on_support _ _ _ fun head hhead => ?_
    have hlen : head.length = rLen := BitString.length_of_mem_support_uniformList hhead
    simp only [BitString.listRows_succ_append m rLen hlen, List.map_cons]
    rw [← ih]
    simp only [Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind]

private theorem occam_single_bad_prob (f g : List Bool → Bool) (ρ : PMF (List Bool)) (m : ℕ) :
    ((drawLabeledSample f ρ m).toOuterMeasure {S | ∀ p ∈ S, g p.1 = p.2}).toReal =
      (1 - (ρ.toOuterMeasure {x | g x ≠ f x}).toReal) ^ m := by
  classical
  have h1 : (ρ.toOuterMeasure {x | g x = f x}).toReal =
      1 - (ρ.toOuterMeasure {x | g x ≠ f x}).toReal := by
    have hcomp := Probability.PMF.toOuterMeasure_toReal_add_compl ρ {x | g x ≠ f x}
    have hset : ({x | g x ≠ f x} : Set (List Bool))ᶜ = {x | g x = f x} := by ext x; simp
    rw [hset] at hcomp
    linarith
  rw [← h1]
  induction m with
  | zero =>
    simp [drawLabeledSample_zero]
  | succ m ih =>
    rw [drawLabeledSample_succ, PMF.toOuterMeasure_bind_apply]
    have hterm (x : List Bool) :
        ρ x * ((drawLabeledSample f ρ m).map fun rest => (x, f x) :: rest).toOuterMeasure
            {S | ∀ p ∈ S, g p.1 = p.2} =
          (Set.indicator {y | g y = f y} ρ x) *
            (drawLabeledSample f ρ m).toOuterMeasure {S | ∀ p ∈ S, g p.1 = p.2} := by
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hx : g x = f x
      · have hpre : (fun rest => (x, f x) :: rest) ⁻¹' {S | ∀ p ∈ S, g p.1 = p.2} =
            {S | ∀ p ∈ S, g p.1 = p.2} := by
          ext S
          constructor
          · intro h p hp
            exact h p (List.mem_cons_of_mem _ hp)
          · intro h p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hx
            · exact h p hp'
        rw [hpre, Set.indicator_of_mem hx]
      · have hpre : (fun rest => (x, f x) :: rest) ⁻¹' {S | ∀ p ∈ S, g p.1 = p.2} = ∅ := by
          ext S
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          exact hx (h (x, f x) List.mem_cons_self)
        rw [hpre, Set.indicator_of_notMem hx]
        simp
    simp_rw [hterm, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply]
    rw [ENNReal.toReal_mul, ih, pow_succ']

private theorem occam_union_bound (n sLen m : ℕ) (eval : ℕ → List Bool → List Bool → Bool)
    (f : List Bool → Bool) (ρ : PMF (List Bool)) {ε : ℝ} (hε1 : ε ≤ 1) :
    ((drawLabeledSample f ρ m).toOuterMeasure
      {S | ∃ r' ∈ BitString.enumList sLen, (∀ p ∈ S, eval n r' p.1 = p.2) ∧
        ε < sampleError (fun q => eval q.1 q.2.1 q.2.2) n r' f ρ}).toReal ≤
      (2 : ℝ) ^ sLen * (1 - ε) ^ m := by
  classical
  let badSet : Finset (List Bool) :=
    (BitString.enumList sLen).toFinset.filter fun r' =>
      ε < sampleError (fun q => eval q.1 q.2.1 q.2.2) n r' f ρ
  have hsub :
      {S : List (List Bool × Bool) |
        ∃ r' ∈ BitString.enumList sLen, (∀ p ∈ S, eval n r' p.1 = p.2) ∧
          ε < sampleError (fun q => eval q.1 q.2.1 q.2.2) n r' f ρ} ⊆
      ⋃ r' ∈ (badSet : Set (List Bool)), {S | ∀ p ∈ S, eval n r' p.1 = p.2} := by
    intro S hS
    rcases hS with ⟨r', hr', hcons, herr⟩
    have hbad : r' ∈ badSet := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr', herr⟩
    exact Set.mem_biUnion hbad hcons
  have hle1 := MeasureTheory.measure_mono (μ := (drawLabeledSample f ρ m).toOuterMeasure) hsub
  have hle2 :=
    MeasureTheory.measure_biUnion_finset_le (μ := (drawLabeledSample f ρ m).toOuterMeasure)
    badSet (fun r' => {S | ∀ p ∈ S, eval n r' p.1 = p.2})
  have hfin : ∀ r' ∈ badSet,
      (drawLabeledSample f ρ m).toOuterMeasure {S | ∀ p ∈ S, eval n r' p.1 = p.2} ≠ ⊤ :=
    fun _ _ => Probability.PMF.toOuterMeasure_ne_top _ _
  have htr : ((drawLabeledSample f ρ m).toOuterMeasure
      {S | ∃ r' ∈ BitString.enumList sLen, (∀ p ∈ S, eval n r' p.1 = p.2) ∧
        ε < sampleError (fun q => eval q.1 q.2.1 q.2.2) n r' f ρ}).toReal ≤
      ∑ r' ∈ badSet,
        ((drawLabeledSample f ρ m).toOuterMeasure {S | ∀ p ∈ S, eval n r' p.1 = p.2}).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) (hle1.trans hle2)
    rwa [ENNReal.toReal_sum hfin] at h
  have hterm_le : ∀ r' ∈ badSet,
      ((drawLabeledSample f ρ m).toOuterMeasure {S | ∀ p ∈ S, eval n r' p.1 = p.2}).toReal ≤
        (1 - ε) ^ m := by
    intro r' hr'
    rw [occam_single_bad_prob]
    have herr : ε < (ρ.toOuterMeasure {x | eval n r' x ≠ f x}).toReal := by
      simpa [badSet, sampleError_eq] using (Finset.mem_filter.mp hr').2
    have hnn : 0 ≤ 1 - (ρ.toOuterMeasure {x | eval n r' x ≠ f x}).toReal := by
      have hle : (ρ.toOuterMeasure {x | eval n r' x ≠ f x}).toReal ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top
          (Probability.PMF.toOuterMeasure_le_one ρ {x | eval n r' x ≠ f x})
        simpa using this
      linarith
    exact pow_le_pow_left₀ hnn (by linarith) m
  have hsum_le :
      ∑ r' ∈ badSet,
        ((drawLabeledSample f ρ m).toOuterMeasure {S | ∀ p ∈ S, eval n r' p.1 = p.2}).toReal ≤
      (badSet.card : ℝ) * (1 - ε) ^ m := by
    calc ∑ r' ∈ badSet,
          ((drawLabeledSample f ρ m).toOuterMeasure {S | ∀ p ∈ S, eval n r' p.1 = p.2}).toReal
        ≤ ∑ _r' ∈ badSet, (1 - ε) ^ m := Finset.sum_le_sum hterm_le
      _ = (badSet.card : ℝ) * (1 - ε) ^ m := by simp
  have hcard : badSet.card ≤ 2 ^ sLen := by
    calc badSet.card ≤ (BitString.enumList sLen).toFinset.card := Finset.card_filter_le _ _
      _ ≤ (BitString.enumList sLen).length := List.toFinset_card_le _
      _ = 2 ^ sLen := BitString.length_enumList sLen
  exact htr.trans (hsum_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
    (pow_nonneg (by linarith) m)))

private theorem occam_numeric_bound (sLen epsInv deltaInv etaInv : ℕ)
    (he : 1 ≤ epsInv) (hd : 1 ≤ deltaInv) (heta : 1 ≤ etaInv) :
    (2 : ℝ) ^ sLen * (1 - 1 / (epsInv : ℝ)) ^ (epsInv * (sLen + deltaInv + etaInv + 4)) ≤
      1 / (4 * (deltaInv : ℝ) * (etaInv : ℝ)) := by
  have heR : (0 : ℝ) < epsInv := by exact_mod_cast (by omega : 0 < epsInv)
  have hdR : (0 : ℝ) < deltaInv := by exact_mod_cast (by omega : 0 < deltaInv)
  have hetaR : (0 : ℝ) < etaInv := by exact_mod_cast (by omega : 0 < etaInv)
  have h1m_nn : 0 ≤ 1 - 1 / (epsInv : ℝ) := by
    have : (1 : ℝ) / (epsInv : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast he) heR.le
    linarith
  have hexp1 : 1 - 1 / (epsInv : ℝ) ≤ Real.exp (-(1 / (epsInv : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (epsInv : ℝ)))
    linarith
  have hpow1 : (1 - 1 / (epsInv : ℝ)) ^ (epsInv * (sLen + deltaInv + etaInv + 4)) ≤
      Real.exp (-((sLen + deltaInv + etaInv + 4 : ℕ) : ℝ)) := by
    calc (1 - 1 / (epsInv : ℝ)) ^ (epsInv * (sLen + deltaInv + etaInv + 4))
        ≤ (Real.exp (-(1 / (epsInv : ℝ)))) ^ (epsInv * (sLen + deltaInv + etaInv + 4)) :=
          pow_le_pow_left₀ h1m_nn hexp1 _
      _ = Real.exp (((epsInv * (sLen + deltaInv + etaInv + 4) : ℕ) : ℝ) *
            (-(1 / (epsInv : ℝ)))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((sLen + deltaInv + etaInv + 4 : ℕ) : ℝ)) := by
          congr 1; push_cast; field_simp
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hexp_le_two : ∀ t : ℕ, Real.exp (-(t : ℝ)) ≤ ((2 : ℝ) ^ t)⁻¹ := by
    intro t
    rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity),
      show Real.exp (t : ℝ) = Real.exp 1 ^ t by rw [← Real.exp_nat_mul, mul_one]]
    exact pow_le_pow_left₀ (by norm_num) h2_le_e t
  have hpow2 := hpow1.trans (hexp_le_two (sLen + deltaInv + etaInv + 4))
  have hcomb : (2 : ℝ) ^ sLen * ((2 : ℝ) ^ (sLen + deltaInv + etaInv + 4))⁻¹ =
      1 / ((2 : ℝ) ^ (deltaInv + etaInv + 4)) := by
    have hsplit : (2 : ℝ) ^ (sLen + deltaInv + etaInv + 4) =
        (2 : ℝ) ^ sLen * (2 : ℝ) ^ (deltaInv + etaInv + 4) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, one_div]
    field_simp
  have hnat_bound : 4 * deltaInv * etaInv ≤ 2 ^ (deltaInv + etaInv + 4) := by
    have h1 : deltaInv < 2 ^ deltaInv := Nat.lt_two_pow_self
    have h2 : etaInv < 2 ^ etaInv := Nat.lt_two_pow_self
    calc 4 * deltaInv * etaInv ≤ 4 * (2 ^ deltaInv) * (2 ^ etaInv) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1.le) h2.le
      _ = 2 ^ (deltaInv + etaInv + 2) := by
          rw [show deltaInv + etaInv + 2 = 2 + (deltaInv + etaInv) by omega, pow_add, pow_add]
          ring
      _ ≤ 2 ^ (deltaInv + etaInv + 4) := Nat.pow_le_pow_right (by decide) (by omega)
  calc (2 : ℝ) ^ sLen * (1 - 1 / (epsInv : ℝ)) ^ (epsInv * (sLen + deltaInv + etaInv + 4))
      ≤ (2 : ℝ) ^ sLen * ((2 : ℝ) ^ (sLen + deltaInv + etaInv + 4))⁻¹ :=
        mul_le_mul_of_nonneg_left hpow2 (by positivity)
    _ = 1 / ((2 : ℝ) ^ (deltaInv + etaInv + 4)) := hcomb
    _ ≤ 1 / (4 * (deltaInv : ℝ) * (etaInv : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnat_bound)

/-! ### Part 4: Main unconditional theorems (straight-line NAND circuit specialization) -/

private def nanSampleCount (s : ℕ → ℕ) (p : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  p.2.1 * (s p.1 + p.2.2.1 + p.2.2.2 + 4)

private theorem computable_nanSampleCount {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime (nanSampleCount s) encLearnParams encUnary := by
  unfold nanSampleCount
  rw [encLearnParams_eq]
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.1)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encUnary := by fun_prop
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encUnary := by fun_prop
  have h3 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encUnary := by fun_prop
  have h4 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encUnary := by fun_prop
  exact ComputableInPolyTime.unary_mul' h2
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (hs.comp h1) h3) h4)
      (.const 4))

private def nanFindK (sched : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.findGreatest (fun j => sched j = N) N

private def nanSampleFromCoins (s rLen : ℕ → ℕ)
    (evalSamp : ℕ → List Bool → List Bool)
    (eval : ℕ → List Bool → List Bool → Bool)
    (k : ℕ) (w : List Bool) : List (List Bool × Bool) :=
  let p := unpackParams k
  let r := w.take (s p.1)
  let pool := w.drop (s p.1)
  (BitString.listRows (nanSampleCount s p) (rLen p.1) pool).map fun c =>
    let x := evalSamp p.1 c
    (x, eval p.1 r x)

private def nanFSample (s rLen sched : ℕ → ℕ)
    (evalSamp : ℕ → List Bool → List Bool)
    (eval : ℕ → List Bool → List Bool → Bool) (w : List Bool) : List Bool :=
  let k := nanFindK sched w.length
  if sched k = w.length then
    encPair encUnary encLabeledSample (k, nanSampleFromCoins s rLen evalSamp eval k w)
  else []

private theorem computable_nanFSample {s rLen sched : ℕ → ℕ}
    {evalSamp : ℕ → List Bool → List Bool}
    {eval : ℕ → List Bool → List Bool → Bool}
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hrLen : ComputableInPolyTime rLen encUnary encUnary)
    (hsched : ComputableInPolyTime sched encUnary encUnary)
    (hevalSamp : ComputableInPolyTime (fun p : ℕ × List Bool => evalSamp p.1 p.2)
      (encPair encUnary encBits) encBits)
    (heval : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => eval p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool) :
    ComputableInPolyTime (nanFSample s rLen sched evalSamp eval) encBits encBits := by
  have hsc := computable_nanSampleCount hs
  have hlen : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hpred : ComputableInPolyTime (fun q : List Bool × ℕ => decide (sched q.2 = q.1.length))
      (encPair encBits encUnary) encBool :=
    ComputableInPolyTime.unary_beq
      (hsched.comp (ComputableInPolyTime.snd encBits encUnary))
      (hlen.comp (ComputableInPolyTime.fst encBits encUnary))
  have hfk : ComputableInPolyTime (fun w : List Bool => nanFindK sched w.length) encBits encUnary :=
    ComputableInPolyTime.findGreatest hlen hpred
  have hcond : ComputableInPolyTime
      (fun w : List Bool => decide (sched (nanFindK sched w.length) = w.length))
      encBits encBool :=
    ComputableInPolyTime.unary_beq (hsched.comp hfk) hlen
  have hp : ComputableInPolyTime (fun w : List Bool => unpackParams (nanFindK sched w.length))
      encBits encLearnParams := computable_unpackParams.comp hfk
  have hn_w : ComputableInPolyTime (fun w : List Bool => (unpackParams (nanFindK sched w.length)).1)
      encBits encUnary := (ComputableInPolyTime.fst encUnary _).comp hp
  have hs_w : ComputableInPolyTime
      (fun w : List Bool => s (unpackParams (nanFindK sched w.length)).1) encBits encUnary :=
    hs.comp hn_w
  have hm_w : ComputableInPolyTime
      (fun w : List Bool => nanSampleCount s (unpackParams (nanFindK sched w.length)))
      encBits encUnary := hsc.comp hp
  have hr_w : ComputableInPolyTime
      (fun w : List Bool => rLen (unpackParams (nanFindK sched w.length)).1) encBits encUnary :=
    hrLen.comp hn_w
  have hrows : ComputableInPolyTime
      (fun w : List Bool =>
        BitString.listRows (nanSampleCount s (unpackParams (nanFindK sched w.length)))
          (rLen (unpackParams (nanFindK sched w.length)).1)
          (w.drop (s (unpackParams (nanFindK sched w.length)).1)))
      encBits (encList encBits) :=
    ComputableInPolyTime.bitsRowsWithInput hm_w hr_w
      (ComputableInPolyTime.bitsDropWithInput .id' hs_w)
  let stepFn : List Bool → List Bool → List Bool × Bool := fun w c =>
    let n := (unpackParams (nanFindK sched w.length)).1
    let r := w.take (s n)
    let x := evalSamp n c
    (x, eval n r x)
  have hstep_map : ComputableInPolyTime (fun q : List Bool × List Bool => stepFn q.1 q.2)
      (encPair encBits encBits) (encPair encBits encBool) := by
    dsimp only [stepFn]
    have hq1 := ComputableInPolyTime.fst encBits encBits
    have hq2 := ComputableInPolyTime.snd encBits encBits
    have hnq := hn_w.comp hq1
    have hrq := ComputableInPolyTime.bitsTakeWithInput hq1 (hs_w.comp hq1)
    have hxq := hevalSamp.comp (hnq.prod hq2)
    have hyq := heval.comp (hnq.prod (hrq.prod hxq))
    exact hxq.prod hyq
  have hsamp_w : ComputableInPolyTime
      (fun w : List Bool => nanSampleFromCoins s rLen evalSamp eval (nanFindK sched w.length) w)
      encBits encLabeledSample := by
    have h := ComputableInPolyTime.mapWithInput (encA := encBits)
      (encB := encPair encBits encBool) (f := stepFn) hrows hstep_map
    exact h
  have hbranch1 : ComputableInPolyTime
      (fun w : List Bool => encPair encUnary encLabeledSample
        (nanFindK sched w.length,
          nanSampleFromCoins s rLen evalSamp eval (nanFindK sched w.length) w))
      encBits encBits :=
    (hfk.prod hsamp_w).encoding_comp
  exact ComputableInPolyTime.ite_decide hcond hbranch1
    (ComputableInPolyTime.const (encOut := encBits) [])

private def nanFindConsistent (s : ℕ → ℕ) (eval : ℕ → List Bool → List Bool → Bool)
    (n : ℕ) (S : List (List Bool × Bool)) : List Bool :=
  ((BitString.enumList (s n)).find? fun r' =>
    S.all fun q => eval n r' q.1 == q.2).getD []

private noncomputable def nanLearner (s sched : ℕ → ℕ)
    (eval : ℕ → List Bool → List Bool → Bool) (Inv : Inverter) (K₀ : ℕ) : SampleLearner where
  sampleSize := nanSampleCount s
  learn := fun q =>
    let k := packParams q.1
    if k < K₀ then pure (nanFindConsistent s eval q.1.1 q.2)
    else (fun w' => w'.take (s q.1.1)) <$>
      Inv (sched k) (encPair encUnary encLabeledSample (k, q.2))
  evalH := fun q => eval q.1 q.2.1 q.2.2

private theorem isEfficient_nanLearner {s sched : ℕ → ℕ}
    {eval : ℕ → List Bool → List Bool → Bool} {Inv : Inverter} {K₀ : ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hsched : ComputableInPolyTime sched encUnary encUnary)
    (heval : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => eval p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool)
    (hInv : IsPPT encBits Inv) :
    (nanLearner s sched eval Inv K₀).IsEfficient := by
  refine ⟨computable_nanSampleCount hs, ?_, heval⟩
  let EIn := encPair encLearnParams encLabeledSample
  have hp_in : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool) => q.1)
      EIn encLearnParams := ComputableInPolyTime.fst encLearnParams encLabeledSample
  have hS_in : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool) => q.2)
      EIn encLabeledSample := ComputableInPolyTime.snd encLearnParams encLabeledSample
  have hk_in : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool) => packParams q.1) EIn encUnary :=
    computable_packParams.comp hp_in
  have hn_in : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool) => q.1.1)
      EIn encUnary := (ComputableInPolyTime.fst encUnary _).comp hp_in
  have hcond : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool) => decide (packParams q.1 < K₀))
      EIn encBool :=
    ComputableInPolyTime.unary_lt' hk_in (.const K₀)
  let M₀ : ℕ := ((List.range K₀).map s).foldr max 0
  have hs_le_M0 : ∀ n < K₀, s n ≤ M₀ := by
    intro n hn
    have hmem : s n ∈ (List.range K₀).map s := List.mem_map_of_mem (List.mem_range.mpr hn)
    have hfold : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
      intro l x hx
      induction l with
      | nil => simp at hx
      | cons a t ih =>
        rcases List.mem_cons.mp hx with rfl | ht
        · exact le_max_left _ _
        · exact (ih ht).trans (le_max_right _ _)
    exact hfold _ _ hmem
  have henum_poly : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool) =>
        BitString.enumList (if packParams q.1 < K₀ then s q.1.1 else 0))
      EIn (encList encBits) := by
    have hcnt : ComputableInPolyTime
        (fun q : (ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool) =>
          if packParams q.1 < K₀ then s q.1.1 else 0) EIn encUnary :=
      ComputableInPolyTime.ite_decide hcond (hs.comp hn_in) (.const 0)
    refine ComputableInPolyTime.bitsEnumList_of_polyBounded hcnt
      (PolyBounded.of_forall_le (2 ^ M₀) 0 fun q => ?_)
    simp only [pow_zero, mul_one]
    split_ifs with hlt
    · exact Nat.pow_le_pow_right (by decide)
        (hs_le_M0 q.1.1 (lt_of_le_of_lt (packParams_bounds q.1).1 hlt))
    · exact Nat.one_le_two_pow
  have htest : ComputableInPolyTime
      (fun qr : ((ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool)) × List Bool =>
        qr.1.2.all fun xy => eval qr.1.1.1 qr.2 xy.1 == xy.2)
      (encPair EIn encBits) encBool := by
    let E3 := encPair EIn encBits
    have hS3 : ComputableInPolyTime
        (fun qr : ((ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool)) × List Bool => qr.1.2)
        E3 (encList (encPair encBits encBool)) :=
      hS_in.comp (ComputableInPolyTime.fst EIn encBits)
    have hchk : ComputableInPolyTime
        (fun z : (((ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool)) × List Bool) × (List Bool × Bool) =>
          eval z.1.1.1.1 z.1.2 z.2.1 == z.2.2)
        (encPair E3 (encPair encBits encBool)) encBool := by
      let E4 := encPair E3 (encPair encBits encBool)
      have hnz : ComputableInPolyTime (fun z : _ × (List Bool × Bool) => z.1.1.1.1) E4 encUnary :=
        hn_in.comp ((ComputableInPolyTime.fst EIn encBits).comp
          (ComputableInPolyTime.fst E3 (encPair encBits encBool)))
      have hrz : ComputableInPolyTime (fun z : _ × (List Bool × Bool) => z.1.2) E4 encBits :=
        (ComputableInPolyTime.snd EIn encBits).comp
          (ComputableInPolyTime.fst E3 (encPair encBits encBool))
      have hxz : ComputableInPolyTime (fun z : _ × (List Bool × Bool) => z.2.1) E4 encBits :=
        (ComputableInPolyTime.fst encBits encBool).comp
          (ComputableInPolyTime.snd E3 (encPair encBits encBool))
      have hyz : ComputableInPolyTime (fun z : _ × (List Bool × Bool) => z.2.2) E4 encBool :=
        (ComputableInPolyTime.snd encBits encBool).comp
          (ComputableInPolyTime.snd E3 (encPair encBits encBool))
      have hev := heval.comp (hnz.prod (hrz.prod hxz))
      fun_prop
    exact ComputableInPolyTime.allWithInput hS3 hchk
  have hfin_comp : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool) =>
        ((BitString.enumList (if packParams q.1 < K₀ then s q.1.1 else 0)).find? fun r' =>
          q.2.all fun xy => eval q.1.1 r' xy.1 == xy.2).getD [])
      EIn encBits :=
    (ComputableInPolyTime.findWithInput henum_poly htest).optionGetDWithInput
      (ComputableInPolyTime.const (encOut := encBits) [])
  have hbr1 : IsPPTOn EIn encBits
      (fun q : (ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool) =>
        pure (((BitString.enumList (if packParams q.1 < K₀ then s q.1.1 else 0)).find? fun r' =>
          q.2.all fun xy => eval q.1.1 r' xy.1 == xy.2).getD [])) :=
    hfin_comp.isPPTOn
  have hbr2 : IsPPTOn EIn encBits
      (fun q : (ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool) =>
        (fun w' => w'.take (s q.1.1)) <$>
          Inv (sched (packParams q.1))
            (encPair encUnary encLabeledSample (packParams q.1, q.2))) := by
    have hprep : ComputableInPolyTime
        (fun q : (ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool) =>
          (sched (packParams q.1), encPair encUnary encLabeledSample (packParams q.1, q.2)))
        EIn (encPair encUnary encBits) :=
      (hsched.comp hk_in).prod ((hk_in.prod hS_in).encoding_comp)
    have hinv_call := hInv.on.preprocess hprep
    have htake : ComputableInPolyTime
        (fun z : ((ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool)) × List Bool => z.2.take (s z.1.1.1))
        (encPair EIn encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd EIn encBits)
        ((hs.comp hn_in).comp (ComputableInPolyTime.fst EIn encBits))
    exact IsPPTOn.map_with hinv_call htake
  refine (IsPPTOn.ite hcond hbr1 hbr2).congr fun q => ?_
  dsimp only [nanLearner, nanFindConsistent]
  split_ifs <;> simp

/-- **General distribution-specific heurPAC-hardness to infinitely-often OWF theorem (proved
unconditionally under standard Lean axioms)**: for any polynomial-time evaluable concept class
`(s, eval)` and any `PSamp` example ensemble `ρ`, if `(s, eval)` is not efficiently
distribution-specific heurPAC-learnable over `ρ`, then an infinitely-often one-way function
exists. -/
theorem ioOWF_of_not_heurPACOn
    (s : ℕ → ℕ) (hs : ComputableInPolyTime s encUnary encUnary)
    (eval : ℕ → List Bool → List Bool → Bool)
    (heval : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => eval p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool)
    (ρ : Ensemble) (hρ : ρ.PSamp)
    (hnot : ¬IsHeurPACLearnableOn s eval ρ) :
    ∃ f : List Bool → List Bool, InfinitelyOftenOneWay f := by
  classical
  by_contra hnoOWF
  -- Extract a deterministic polynomial-time seeded sampler for `ρ`.
  obtain ⟨samp, hsamp_ppt, hsamp_eq⟩ := hρ
  obtain ⟨cρ, dρ, evalSamp, hevalSamp, hsamp_law⟩ := hsamp_ppt.exists_seeded_evaluator
  let rLen : ℕ → ℕ := fun n => cρ * (n + 1) ^ dρ
  have hrLen_law (n : ℕ) : ρ.dist n = (BitString.uniformList (rLen n)).map (evalSamp n) := by
    rw [← hsamp_eq n, hsamp_law n]
    simp [rLen, encUnary_apply]
  have hrLen_poly : ComputableInPolyTime rLen encUnary encUnary := by dsimp [rLen]; fun_prop
  -- Sample count `m(n, e, d, η) = e * (s n + d + η + 4)`.
  let sampleCount := nanSampleCount s
  have hsc_poly : ComputableInPolyTime sampleCount encLearnParams encUnary :=
    computable_nanSampleCount hs
  -- Build strictly monotone polynomial input-length schedule `sched k ≥ s n + m * rLen n`.
  let needLen : ℕ → ℕ := fun k =>
    let p := unpackParams k
    s p.1 + sampleCount p * rLen p.1
  have hneed_poly : ComputableInPolyTime needLen encUnary encUnary := by
    have hp1 : ComputableInPolyTime (fun k => (unpackParams k).1) encUnary encUnary :=
      (ComputableInPolyTime.fst encUnary _).comp computable_unpackParams
    exact ComputableInPolyTime.unary_add' (hs.comp hp1)
      (ComputableInPolyTime.unary_mul'
        (hsc_poly.comp computable_unpackParams) (hrLen_poly.comp hp1))
  obtain ⟨Cs, Ds, hneed_le⟩ := hneed_poly.polyBounded.exists_le
  let sched : ℕ → ℕ := fun k => Cs * (k + 1) ^ Ds + k + 1
  have hsched_poly : ComputableInPolyTime sched encUnary encUnary := by dsimp [sched]; fun_prop
  have hsched_strict : StrictMono sched := by
    intro a b hab
    have hpow : Cs * (a + 1) ^ Ds ≤ Cs * (b + 1) ^ Ds :=
      Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left (by omega) Ds)
    dsimp [sched]
    omega
  have hsched_ge_need (k : ℕ) : needLen k ≤ sched k := by
    have h := hneed_le k
    simp only [encUnary_apply, List.length_replicate] at h
    dsimp [sched]
    omega
  have hsched_gt (k : ℕ) : k < sched k := by dsimp [sched]; omega
  -- Define sample-generation function `f_sample`.
  let findK := nanFindK sched
  have hfindK_eq (k : ℕ) : findK (sched k) = k := by
    have hk : k ≤ sched k := (hsched_gt k).le
    have hspec := Nat.findGreatest_spec (P := fun j => sched j = sched k) hk rfl
    exact hsched_strict.injective hspec
  let sampleFromCoins := nanSampleFromCoins s rLen evalSamp eval
  let f_sample := nanFSample s rLen sched evalSamp eval
  have hf_poly : ComputableInPolyTime f_sample encBits encBits :=
    computable_nanFSample hs hrLen_poly hsched_poly hevalSamp heval
  -- Obtain a single PPT inverter succeeding at all `k ≥ K₀` with error `≤ 1 / (4 (sched k + 1)²)`.
  let qPoly : Polynomial ℕ := 4 * (Polynomial.X + 1) ^ 2
  have hqPoly_pos : ∀ N, 0 < qPoly.eval N := fun N => by
    simp [qPoly]
  obtain ⟨Inv, K₀, hInv_ppt, hInv_good⟩ :=
    exists_allSched_inverter_of_not_ioOWF hnoOWF hf_poly hsched_strict hqPoly_pos
  -- Build uniform strict-PPT `SampleLearner L` patching `k < K₀` by finite enumeration.
  let L : SampleLearner := nanLearner s sched eval Inv K₀
  have hLeff : L.IsEfficient :=
    isEfficient_nanLearner hs hsched_poly heval hInv_ppt
  -- Show `L` satisfies `IsHeurPACLearnableOn s eval ρ`, contradicting `hnot`.
  apply hnot
  refine ⟨L, hLeff, fun n epsInv deltaInv etaInv he hd heta => ?_⟩
  let p := (n, epsInv, deltaInv, etaInv)
  let k := packParams p
  let m := sampleCount p
  let ε : ℝ := 1 / (epsInv : ℝ)
  have heR : (0 : ℝ) < epsInv := by exact_mod_cast (by omega : 0 < epsInv)
  have hdR : (0 : ℝ) < deltaInv := by exact_mod_cast (by omega : 0 < deltaInv)
  have hetaR : (0 : ℝ) < etaInv := by exact_mod_cast (by omega : 0 < etaInv)
  have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast he) heR.le
  -- Bound the joint probability over `r ~ U_{s n}`, `S ~ drawLabeledSample`, `r' ~ L.learn`
  -- that `L.evalH` has error `> ε`.
  let failProb (r : List Bool) : ℝ :=
    ((L.runDist (eval n r) (ρ.dist n) p).toOuterMeasure
      {r' | ε < sampleError L.evalH n r' (eval n r) (ρ.dist n)}).toReal
  have hfail_le_compl (r : List Bool) :
      failProb r ≤ 1 / (deltaInv : ℝ) →
        L.LearnsConceptOn n (eval n r) (ρ.dist n) ε (1 / (deltaInv : ℝ)) p := by
    intro hle
    rw [SampleLearner.learnsConceptOn_iff]
    have hcomp := Probability.PMF.toOuterMeasure_toReal_add_compl
      (L.runDist (eval n r) (ρ.dist n) p)
      {r' | ε < sampleError L.evalH n r' (eval n r) (ρ.dist n)}
    have hset : ({r' | ε < sampleError L.evalH n r' (eval n r) (ρ.dist n)} : Set (List Bool))ᶜ =
        {r' | sampleError L.evalH n r' (eval n r) (ρ.dist n) ≤ ε} := by
      ext r'; simp [not_lt]
    rw [hset] at hcomp
    dsimp only [failProb] at hle
    linarith
  -- Step A: For every `r` of length `s n`, split `failProb r` into inconsistency + Occam error.
  let inconsProb (r : List Bool) : ℝ :=
    ((drawLabeledSample (eval n r) (ρ.dist n) m).bind fun S =>
      (ProbComp.eval (L.learn (p, S))).map fun r' =>
        decide (r'.length ≠ s n ∨ ∃ q ∈ S, eval n r' q.1 ≠ q.2)).toOuterMeasure {true} |>.toReal
  have hfail_split (r : List Bool) :
      failProb r ≤ inconsProb r + 1 / (4 * (deltaInv : ℝ) * (etaInv : ℝ)) := by
    have hocc : ((drawLabeledSample (eval n r) (ρ.dist n) m).toOuterMeasure
        {S | ∃ r' ∈ BitString.enumList (s n), (∀ q ∈ S, eval n r' q.1 = q.2) ∧
          ε < sampleError L.evalH n r' (eval n r) (ρ.dist n)}).toReal ≤
        1 / (4 * (deltaInv : ℝ) * (etaInv : ℝ)) :=
      (occam_union_bound n (s n) m eval (eval n r) (ρ.dist n) hε1).trans
        (occam_numeric_bound (s n) epsInv deltaInv etaInv he hd heta)
    let joint : PMF (List (List Bool × Bool) × List Bool) :=
      (drawLabeledSample (eval n r) (ρ.dist n) m).bind fun S =>
        (ProbComp.eval (L.learn (p, S))).map fun r' => (S, r')
    let Aset : Set (List (List Bool × Bool) × List Bool) :=
      {Sr | ε < sampleError L.evalH n Sr.2 (eval n r) (ρ.dist n)}
    let Bset : Set (List (List Bool × Bool) × List Bool) :=
      {Sr | Sr.2.length ≠ s n ∨ ∃ q ∈ Sr.1, eval n Sr.2 q.1 ≠ q.2}
    let Cset : Set (List (List Bool × Bool) × List Bool) :=
      {Sr | ∃ r' ∈ BitString.enumList (s n), (∀ q ∈ Sr.1, eval n r' q.1 = q.2) ∧
        ε < sampleError L.evalH n r' (eval n r) (ρ.dist n)}
    have hsub : Aset ⊆ Bset ∪ Cset := by
      rintro ⟨S, r'⟩ hA
      by_cases hB : r'.length ≠ s n ∨ ∃ q ∈ S, eval n r' q.1 ≠ q.2
      · exact Or.inl hB
      · push Not at hB
        exact Or.inr ⟨r', BitString.mem_enumList.mpr hB.1, hB.2, hA⟩
    have hA_eq : joint.toOuterMeasure Aset =
        (L.runDist (eval n r) (ρ.dist n) p).toOuterMeasure
          {r' | ε < sampleError L.evalH n r' (eval n r) (ρ.dist n)} := by
      rw [SampleLearner.runDist_eq]
      simp only [joint, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
      rfl
    have hB_eq : joint.toOuterMeasure Bset =
        ((drawLabeledSample (eval n r) (ρ.dist n) m).bind fun S =>
          (ProbComp.eval (L.learn (p, S))).map fun r' =>
            decide (r'.length ≠ s n ∨ ∃ q ∈ S, eval n r' q.1 ≠ q.2)).toOuterMeasure {true} := by
      simp only [joint, Bset, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
      congr 1 with S : 1
      congr 2
      ext r'
      simp
    have hC_eq : joint.toOuterMeasure Cset =
        (drawLabeledSample (eval n r) (ρ.dist n) m).toOuterMeasure
          {S | ∃ r' ∈ BitString.enumList (s n), (∀ q ∈ S, eval n r' q.1 = q.2) ∧
            ε < sampleError L.evalH n r' (eval n r) (ρ.dist n)} := by
      simp only [joint, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr fun S => ?_
      have huniv : (ProbComp.eval (L.learn (p, S))).toOuterMeasure Set.univ = 1 := by
        simp [PMF.toOuterMeasure_apply, PMF.tsum_coe]
      by_cases hC : ∃ r' ∈ BitString.enumList (s n), (∀ q ∈ S, eval n r' q.1 = q.2) ∧
          ε < sampleError L.evalH n r' (eval n r) (ρ.dist n)
      · have hpre : (fun r' => (S, r')) ⁻¹' Cset = Set.univ := by
          ext r'
          simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          exact hC
        rw [hpre, Set.indicator_of_mem hC, huniv, mul_one]
      · have hpre : (fun r' => (S, r')) ⁻¹' Cset = ∅ := by
          ext r'
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          exact hC
        rw [hpre, Set.indicator_of_notMem hC]
        simp
    have hle := MeasureTheory.measure_mono (μ := joint.toOuterMeasure) hsub |>.trans
      (MeasureTheory.measure_union_le Bset Cset)
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨Probability.PMF.toOuterMeasure_ne_top _ _,
        Probability.PMF.toOuterMeasure_ne_top _ _⟩) hle
    rw [ENNReal.toReal_add (Probability.PMF.toOuterMeasure_ne_top _ _)
      (Probability.PMF.toOuterMeasure_ne_top _ _), hA_eq, hB_eq, hC_eq] at htr
    exact htr.trans (add_le_add le_rfl hocc)
  -- Step B: Bound `𝔼_{r ~ U_{s n}}[inconsProb r] ≤ 1 / (4 * deltaInv * etaInv)`.
  have hincons_exp :
      ∑' r, ((BitString.uniformList (s n)) r).toReal * inconsProb r ≤
        1 / (4 * (deltaInv : ℝ) * (etaInv : ℝ)) := by
    by_cases hklt : k < K₀
    · -- Finite branch `k < K₀`: `findConsistent` always succeeds on every sample from `r`.
      have h0 : ∀ r ∈ (BitString.uniformList (s n)).support, inconsProb r = 0 := by
        intro r hr
        have hrlen : r.length = s n := BitString.length_of_mem_support_uniformList hr
        have hzero_enn : ((drawLabeledSample (eval n r) (ρ.dist n) m).bind fun S =>
            (ProbComp.eval (L.learn (p, S))).map fun r' =>
              decide (r'.length ≠ s n ∨ ∃ q ∈ S, eval n r' q.1 ≠ q.2)).toOuterMeasure
            {true} = 0 := by
          rw [PMF.toOuterMeasure_apply_singleton, PMF.bind_apply]
          refine tsum_eq_zero_iff.mpr fun S => ?_
          by_cases hS : S ∈ (drawLabeledSample (eval n r) (ρ.dist n) m).support
          · have hScons : ∀ q ∈ S, eval n r q.1 = q.2 := fun q hq =>
              ((mem_support_drawLabeledSample hS).2 q hq).2.symm
            have hmem_r : r ∈ BitString.enumList (s n) := BitString.mem_enumList.mpr hrlen
            have hall_r : S.all (fun q => eval n r q.1 == q.2) = true :=
              List.all_eq_true.mpr fun q hq => beq_iff_eq.mpr (hScons q hq)
            have hfind_ne : ((BitString.enumList (s n)).find? fun r' =>
                S.all fun q => eval n r' q.1 == q.2) ≠ none := by
              intro hnone
              have := (List.find?_eq_none.mp hnone) r hmem_r
              simp [hall_r] at this
            obtain ⟨r₀, hr₀⟩ := Option.ne_none_iff_exists'.mp hfind_ne
            have hr₀_mem : r₀ ∈ BitString.enumList (s n) := List.mem_of_find?_eq_some hr₀
            have hr₀_len : r₀.length = s n := BitString.length_of_mem_enumList hr₀_mem
            have hr₀_cons : ∀ q ∈ S, eval n r₀ q.1 = q.2 := by
              have hspec := List.find?_some hr₀
              intro q hq
              exact beq_iff_eq.mp (List.all_eq_true.mp hspec q hq)
            have hL_eq : ProbComp.eval (L.learn (p, S)) = PMF.pure r₀ := by
              dsimp only [L, nanLearner, nanFindConsistent]
              simp only [show packParams p < K₀ from hklt, ↓reduceIte, ProbComp.eval_pure]
              dsimp only [p]
              rw [hr₀]
              rfl
            rw [hL_eq, PMF.pure_map]
            have hdec : decide (r₀.length ≠ s n ∨ ∃ q ∈ S, eval n r₀ q.1 ≠ q.2) = false := by
              refine decide_eq_false_iff_not.mpr ?_
              push Not
              exact ⟨hr₀_len, hr₀_cons⟩
            rw [hdec, PMF.pure_apply]
            simp
          · have h0' : drawLabeledSample (eval n r) (ρ.dist n) m S = 0 :=
              (PMF.apply_eq_zero_iff _ _).mpr hS
            simp [h0']
        dsimp only [inconsProb]
        rw [hzero_enn]
        simp
      have htsum0 : ∑' r, ((BitString.uniformList (s n)) r).toReal * inconsProb r = 0 := by
        have hfun : (fun r => ((BitString.uniformList (s n)) r).toReal * inconsProb r) =
            fun _ => 0 := by
          funext r
          by_cases hr : r ∈ (BitString.uniformList (s n)).support
          · rw [h0 r hr, mul_zero]
          · have hzr : (BitString.uniformList (s n)) r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hr
            simp [hzr]
        rw [hfun, tsum_zero]
      rw [htsum0]
      positivity
    · -- Main branch `K₀ ≤ k`: reduce to `inversionGame f_sample Inv (sched k)`.
      have hkge : K₀ ≤ k := Nat.le_of_not_lt hklt
      have hinv_k := hInv_good k hkge
      -- Exact distribution match between `(w.take (s n), sampleFromCoins k w)` and `(r, S)`.
      have hlaw_pair :
          (BitString.uniformList (sched k)).map (fun w => (w.take (s n), sampleFromCoins k w)) =
            (BitString.uniformList (s n)).bind fun r =>
              (drawLabeledSample (eval n r) (ρ.dist n) m).map fun S => (r, S) := by
        have hneed_k : s n + m * rLen n ≤ sched k := by
          have h := hsched_ge_need k
          dsimp only [needLen] at h
          rw [show unpackParams k = p from unpackParams_packParams p] at h
          exact h
        have hsplit1 : sched k = s n + (m * rLen n + (sched k - (s n + m * rLen n))) := by
          omega
        rw [hsplit1]
        have hlhs1 :
            (BitString.uniformList (s n + (m * rLen n + (sched k - (s n + m * rLen n))))).map
              (fun w => (w.take (s n), sampleFromCoins k w)) =
          (BitString.uniformList (s n + (m * rLen n + (sched k - (s n + m * rLen n))))).bind
            (fun w => PMF.pure ((w.take (s n) ++ w.drop (s n)).take (s n),
              sampleFromCoins k (w.take (s n) ++ w.drop (s n)))) := by
          simp only [PMF.map, Function.comp_def, List.take_append_drop]
        rw [hlhs1, BitString.uniformList_bind_split (s n)
          (m * rLen n + (sched k - (s n + m * rLen n)))
          (next := fun r rest => PMF.pure ((r ++ rest).take (s n), sampleFromCoins k (r ++ rest)))]
        refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        have hrlen : r.length = s n := BitString.length_of_mem_support_uniformList hr
        have hdrop_r (rest : List Bool) :
            (r ++ rest).take (s n) = r ∧ (r ++ rest).drop (s n) = rest :=
          ⟨by rw [List.take_append_of_le_length hrlen.ge, List.take_of_length_le hrlen.le],
           by rw [List.drop_append_of_le_length hrlen.ge, List.drop_of_length_le hrlen.le,
             List.nil_append]⟩
        have hlhs2 : (BitString.uniformList (m * rLen n + (sched k - (s n + m * rLen n)))).bind
            (fun rest => PMF.pure ((r ++ rest).take (s n), sampleFromCoins k (r ++ rest))) =
          (BitString.uniformList (m * rLen n + (sched k - (s n + m * rLen n)))).bind
            (fun rest => PMF.pure (r,
              sampleFromCoins k
                (r ++ (rest.take (m * rLen n) ++ rest.drop (m * rLen n))))) := by
          refine PMF.bind_congr_on_support _ _ _ fun rest _ => ?_
          rw [(hdrop_r rest).1, List.take_append_drop]
        rw [hlhs2, BitString.uniformList_bind_split (m * rLen n) (sched k - (s n + m * rLen n))
          (next := fun pool tail => PMF.pure (r, sampleFromCoins k (r ++ (pool ++ tail))))]
        have hrows_indep (pool tail : List Bool) (hpool : pool.length = m * rLen n) :
            sampleFromCoins k (r ++ (pool ++ tail)) =
              (BitString.listRows m (rLen n) pool).map fun c =>
                (evalSamp n c, eval n r (evalSamp n c)) := by
          dsimp only [sampleFromCoins, nanSampleFromCoins]
          rw [show unpackParams k = p from unpackParams_packParams p]
          rw [(hdrop_r (pool ++ tail)).1, (hdrop_r (pool ++ tail)).2]
          congr 1
          change BitString.listRows m (rLen n) (pool ++ tail) = BitString.listRows m (rLen n) pool
          unfold BitString.listRows
          refine List.map_congr_left fun i hi => ?_
          have hilt : i < m := List.mem_range.mp hi
          unfold BitString.listRow
          have hle1 : i * rLen n ≤ pool.length := by
            rw [hpool]; exact Nat.mul_le_mul_right _ hilt.le
          have hle2 : rLen n ≤ (pool.drop (i * rLen n)).length := by
            rw [List.length_drop, hpool]
            have h1 : (i + 1) * rLen n ≤ m * rLen n := Nat.mul_le_mul_right _ hilt
            rw [Nat.succ_mul] at h1
            omega
          rw [List.drop_append_of_le_length hle1, List.append_assoc,
            List.take_append_of_le_length hle2, List.take_append_of_le_length hle2]
        trans (BitString.uniformList (m * rLen n)).bind fun pool =>
            PMF.pure (r, (BitString.listRows m (rLen n) pool).map fun c =>
              (evalSamp n c, eval n r (evalSamp n c)))
        · refine PMF.bind_congr_on_support _ _ _ fun pool hpool => ?_
          have hplen : pool.length = m * rLen n := BitString.length_of_mem_support_uniformList hpool
          simp only [hrows_indep pool _ hplen, PMF.bind_const]
        · rw [hrLen_law n, ← uniformList_map_listRows_eq_drawLabeledSample (eval n r) (evalSamp n)
            (rLen n) m, PMF.map_comp]
          rfl
      -- Relate `∑' r, U(r) * inconsProb r` to `1 - succProb(f_sample, Inv, sched k)`.
      have hsum_eq_err :
          ∑' r, ((BitString.uniformList (s n)) r).toReal * inconsProb r =
            (((BitString.uniformList (sched k)).bind fun w =>
              (ProbComp.eval (Inv (sched k) (f_sample w))).map fun w' =>
                decide ((w'.take (s n)).length ≠ s n ∨
                  ∃ q ∈ sampleFromCoins k w, eval n (w'.take (s n)) q.1 ≠ q.2)) true).toReal := by
        have hLHS :
            ∑' r, ((BitString.uniformList (s n)) r).toReal * inconsProb r =
              (((BitString.uniformList (s n)).bind fun r =>
                (drawLabeledSample (eval n r) (ρ.dist n) m).bind fun S =>
                  (ProbComp.eval (L.learn (p, S))).map fun r' =>
                    decide (r'.length ≠ s n ∨ ∃ q ∈ S, eval n r' q.1 ≠ q.2)) true).toReal := by
          rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun _ =>
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
          refine tsum_congr fun r => ?_
          dsimp only [inconsProb]
          rw [ENNReal.toReal_mul, PMF.toOuterMeasure_apply_singleton]
        rw [hLHS]
        congr 1
        refine congrFun (congrArg DFunLike.coe ?_) true
        have hstep1 :
            ((BitString.uniformList (s n)).bind fun r =>
              (drawLabeledSample (eval n r) (ρ.dist n) m).bind fun S =>
                (ProbComp.eval (L.learn (p, S))).map fun r' =>
                  decide (r'.length ≠ s n ∨ ∃ q ∈ S, eval n r' q.1 ≠ q.2)) =
            ((BitString.uniformList (s n)).bind fun r =>
              (drawLabeledSample (eval n r) (ρ.dist n) m).map fun S => (r, S)).bind fun rS =>
                (ProbComp.eval (L.learn (p, rS.2))).map fun r' =>
                  decide (r'.length ≠ s n ∨ ∃ q ∈ rS.2, eval n r' q.1 ≠ q.2) := by
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
        rw [hstep1, ← hlaw_pair, PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun w hw => ?_
        have hwlen : w.length = sched k := BitString.length_of_mem_support_uniformList hw
        have hf_w : f_sample w = encPair encUnary encLabeledSample (k, sampleFromCoins k w) := by
          dsimp only [f_sample, nanFSample]
          rw [hwlen, show nanFindK sched (sched k) = k from hfindK_eq k]
          simp [sampleFromCoins]
        dsimp only [L, nanLearner, Function.comp_def]
        simp only [show ¬packParams p < K₀ from hklt, ↓reduceIte, ProbComp.eval_map, PMF.map_comp,
          hf_w]
        rfl
      -- Whenever `f_sample w' = f_sample w` (with `w.length = sched k`), `w'.take (s n)` has length
      -- `s n` and is consistent with `sampleFromCoins k w`.
      have hsucc_imp :
          (((BitString.uniformList (sched k)).bind fun w =>
            (ProbComp.eval (Inv (sched k) (f_sample w))).map fun w' =>
              decide ((w'.take (s n)).length ≠ s n ∨
                ∃ q ∈ sampleFromCoins k w, eval n (w'.take (s n)) q.1 ≠ q.2)) true) ≤
          (((BitString.uniformList (sched k)).bind fun w =>
            (ProbComp.eval (Inv (sched k) (f_sample w))).map fun w' =>
              !(f_sample w' == f_sample w)) true) := by
        refine PMF.bind_apply_mono_on_support _ true fun w hw => ?_
        have hwlen : w.length = sched k := BitString.length_of_mem_support_uniformList hw
        refine PMF.map_true_mono _ fun w' _ hbad => ?_
        rw [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro heq
        have hf_w : f_sample w = encPair encUnary encLabeledSample (k, sampleFromCoins k w) := by
          dsimp only [f_sample, nanFSample]
          rw [hwlen, show nanFindK sched (sched k) = k from hfindK_eq k]
          simp [sampleFromCoins]
        have hf_ne_nil : f_sample w ≠ [] := by
          rw [hf_w]
          intro hnil
          have hlen0 := congrArg List.length hnil
          rw [length_encPair] at hlen0
          simp at hlen0
        have hcond_w' : sched (findK w'.length) = w'.length := by
          by_contra hne
          have : f_sample w' = [] := by
            dsimp only [f_sample, nanFSample]
            simp [show sched (nanFindK sched w'.length) ≠ w'.length from hne]
          exact hf_ne_nil (heq.symm.trans this)
        have hf_w' : f_sample w' =
            encPair encUnary encLabeledSample
              (findK w'.length, sampleFromCoins (findK w'.length) w') := by
          dsimp only [f_sample, nanFSample]
          simp [show sched (nanFindK sched w'.length) = w'.length from hcond_w', findK,
            sampleFromCoins]
        rw [hf_w', hf_w] at heq
        have hinj := (encPair encUnary encLabeledSample).injective heq
        have hk_eq : findK w'.length = k := congrArg Prod.fst hinj
        have hS_eq : sampleFromCoins k w' = sampleFromCoins k w := by
          have := congrArg Prod.snd hinj
          simpa [hk_eq] using this
        have hw'len : w'.length = sched k := by rw [← hcond_w', hk_eq]
        have hsn_le : s n ≤ sched k := by
          have h := hsched_ge_need k
          dsimp only [needLen] at h
          rw [show unpackParams k = p from unpackParams_packParams p] at h
          dsimp only [p] at h
          omega
        have htake_len : (w'.take (s n)).length = s n := by
          rw [List.length_take]; omega
        have hcons : ∀ q ∈ sampleFromCoins k w, eval n (w'.take (s n)) q.1 = q.2 := by
          intro q hq
          rw [← hS_eq] at hq
          dsimp only [sampleFromCoins, nanSampleFromCoins] at hq
          rw [show unpackParams k = p from unpackParams_packParams p] at hq
          rcases List.mem_map.mp hq with ⟨c, _, rfl⟩
          rfl
        have hbad' : (w'.take (s n)).length ≠ s n ∨
            ∃ q ∈ sampleFromCoins k w, eval n (w'.take (s n)) q.1 ≠ q.2 :=
          of_decide_eq_true hbad
        rcases hbad' with h1 | ⟨q, hq, h2⟩
        · exact h1 htake_len
        · exact h2 (hcons q hq)
      have hcompl_game :
          ((((BitString.uniformList (sched k)).bind fun w =>
            (ProbComp.eval (Inv (sched k) (f_sample w))).map fun w' =>
              !(f_sample w' == f_sample w)) true).toReal) =
            1 - (Game.succProbability
              (ProbComp.eval (inversionGame f_sample Inv (sched k))) : ℝ) := by
        have hev :
            ((BitString.uniformList (sched k)).bind fun w =>
              (ProbComp.eval (Inv (sched k) (f_sample w))).map fun w' =>
                !(f_sample w' == f_sample w)) =
            (ProbComp.eval (inversionGame f_sample Inv (sched k))).map Bool.not := by
          simp [inversionGame, inversionExperiment, PMF.map_bind, PMF.map_comp, Function.comp_def]
        rw [hev, PMF.map_not_true, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
          ENNReal.toReal_one, show (fun a : Bool => a) = id from rfl, PMF.map_id]
        rfl
      have hreal_le :
          ∑' r, ((BitString.uniformList (s n)) r).toReal * inconsProb r ≤
            1 - (Game.succProbability
              (ProbComp.eval (inversionGame f_sample Inv (sched k))) : ℝ) := by
        rw [hsum_eq_err, ← hcompl_game]
        exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hsucc_imp
      have hq_bound :
          1 / ((qPoly.eval (sched k) : ℕ) : ℝ) ≤ 1 / (4 * (deltaInv : ℝ) * (etaInv : ℝ)) := by
        have hde : deltaInv * etaInv ≤ (sched k + 1) ^ 2 := by
          have hd_le : deltaInv ≤ sched k + 1 :=
            (packParams_bounds p).2.2.1.trans (by have := hsched_gt k; omega)
          have heta_le : etaInv ≤ sched k + 1 :=
            (packParams_bounds p).2.2.2.trans (by have := hsched_gt k; omega)
          nlinarith
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h4 : 4 * deltaInv * etaInv ≤ 4 * (sched k + 1) ^ 2 := by nlinarith
        have hcast : ((qPoly.eval (sched k) : ℕ) : ℝ) = (4 * (sched k + 1) ^ 2 : ℕ) := by
          simp [qPoly]
        rw [hcast]
        exact_mod_cast h4
      linarith
  -- Step C: Combine `hfail_split` and `hincons_exp` via Markov's inequality over `U_{s n}`.
  let goodSet : Set (List Bool) :=
    {r | r.length = s n ∧ L.LearnsConceptOn n (eval n r) (ρ.dist n) ε (1 / (deltaInv : ℝ)) p}
  let badSet : Set (List Bool) :=
    {r | r.length = s n ∧ 1 / (deltaInv : ℝ) < failProb r}
  have hdisj_compl : (BitString.uniformList (s n)).support ⊆ goodSet ∪ badSet := by
    intro r hr
    have hrlen := BitString.length_of_mem_support_uniformList hr
    by_cases hlt : 1 / (deltaInv : ℝ) < failProb r
    · exact Or.inr ⟨hrlen, hlt⟩
    · exact Or.inl ⟨hrlen, hfail_le_compl r (le_of_not_gt hlt)⟩
  have hsum_fail :
      ∑' r, ((BitString.uniformList (s n)) r).toReal * failProb r ≤
        1 / (2 * (deltaInv : ℝ) * (etaInv : ℝ)) := by
    have hfin : (BitString.uniformList (s n)).support.Finite := by
      refine Set.Finite.subset (BitString.enumList (s n)).finite_toSet fun r hr => ?_
      exact BitString.mem_enumList.mpr (BitString.length_of_mem_support_uniformList hr)
    let Ufin : Finset (List Bool) := hfin.toFinset
    have htsum_eq (g : List Bool → ℝ) :
        ∑' r, ((BitString.uniformList (s n)) r).toReal * g r =
          ∑ r ∈ Ufin, ((BitString.uniformList (s n)) r).toReal * g r := by
      refine tsum_eq_sum fun r hr => ?_
      have hnot : r ∉ (BitString.uniformList (s n)).support := by
        simpa [Ufin] using hr
      have hzr : (BitString.uniformList (s n)) r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hnot
      simp [hzr]
    rw [htsum_eq failProb]
    rw [htsum_eq inconsProb] at hincons_exp
    have htot1 : ∑ r ∈ Ufin, ((BitString.uniformList (s n)) r).toReal = 1 := by
      have := Probability.PMF.tsum_toReal (BitString.uniformList (s n))
      rw [← this]
      refine (tsum_eq_sum fun r hr => ?_).symm
      have hnot : r ∉ (BitString.uniformList (s n)).support := by simpa [Ufin] using hr
      simp [(PMF.apply_eq_zero_iff _ _).mpr hnot]
    calc ∑ r ∈ Ufin, ((BitString.uniformList (s n)) r).toReal * failProb r
        ≤ ∑ r ∈ Ufin, ((BitString.uniformList (s n)) r).toReal *
            (inconsProb r + 1 / (4 * (deltaInv : ℝ) * (etaInv : ℝ))) :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (hfail_split r) ENNReal.toReal_nonneg
      _ = (∑ r ∈ Ufin, ((BitString.uniformList (s n)) r).toReal * inconsProb r) +
            (∑ r ∈ Ufin, ((BitString.uniformList (s n)) r).toReal) *
              (1 / (4 * (deltaInv : ℝ) * (etaInv : ℝ))) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ 1 / (4 * (deltaInv : ℝ) * (etaInv : ℝ)) +
            1 * (1 / (4 * (deltaInv : ℝ) * (etaInv : ℝ))) := by
          rw [htot1]; linarith
      _ = 1 / (2 * (deltaInv : ℝ) * (etaInv : ℝ)) := by ring
  have hbad_le : ((BitString.uniformList (s n)).toOuterMeasure badSet).toReal ≤
      1 / (etaInv : ℝ) := by
    have hfin : (BitString.uniformList (s n)).support.Finite := by
      refine Set.Finite.subset (BitString.enumList (s n)).finite_toSet fun r hr => ?_
      exact BitString.mem_enumList.mpr (BitString.length_of_mem_support_uniformList hr)
    let Ufin : Finset (List Bool) := hfin.toFinset
    have hmarkov :
        (1 / (deltaInv : ℝ)) * ((BitString.uniformList (s n)).toOuterMeasure badSet).toReal ≤
          ∑' r, ((BitString.uniformList (s n)) r).toReal * failProb r := by
      have hbad_eq : ((BitString.uniformList (s n)).toOuterMeasure badSet).toReal =
          ∑ r ∈ Ufin, if r ∈ badSet then ((BitString.uniformList (s n)) r).toReal else 0 := by
        rw [PMF.toOuterMeasure_apply,
          ENNReal.tsum_toReal_eq fun r => by
            by_cases h : r ∈ badSet <;> simp [h, PMF.apply_ne_top]]
        have hind (a : List Bool) :
            (badSet.indicator (⇑(BitString.uniformList (s n))) a).toReal =
              if a ∈ badSet then ((BitString.uniformList (s n)) a).toReal else 0 := by
          by_cases h : a ∈ badSet <;> simp [h]
        simp_rw [hind]
        refine tsum_eq_sum fun r hr => ?_
        have hnot : r ∉ (BitString.uniformList (s n)).support := by simpa [Ufin] using hr
        have hzr : (BitString.uniformList (s n)) r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hnot
        by_cases hb : r ∈ badSet <;> simp [hb, hzr]
      have hfail_eq : ∑' r, ((BitString.uniformList (s n)) r).toReal * failProb r =
          ∑ r ∈ Ufin, ((BitString.uniformList (s n)) r).toReal * failProb r := by
        refine tsum_eq_sum fun r hr => ?_
        have hnot : r ∉ (BitString.uniformList (s n)).support := by simpa [Ufin] using hr
        simp [(PMF.apply_eq_zero_iff _ _).mpr hnot]
      rw [hbad_eq, hfail_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hb : r ∈ badSet
      · simp only [hb, ↓reduceIte]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hb.2.le ENNReal.toReal_nonneg
      · simp only [hb, ↓reduceIte, mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hinv_d : (0 : ℝ) < 1 / (deltaInv : ℝ) := by positivity
    have hstep := hmarkov.trans hsum_fail
    have hstep2 : (1 / (deltaInv : ℝ)) *
        ((BitString.uniformList (s n)).toOuterMeasure badSet).toReal ≤
        (1 / (deltaInv : ℝ)) * (1 / (etaInv : ℝ)) := by
      have hhalf : 1 / (2 * (deltaInv : ℝ) * (etaInv : ℝ)) ≤
          (1 / (deltaInv : ℝ)) * (1 / (etaInv : ℝ)) := by
        have hden : (0 : ℝ) < (deltaInv : ℝ) * (etaInv : ℝ) := by positivity
        have heq1 : (1 / (deltaInv : ℝ)) * (1 / (etaInv : ℝ)) =
            1 / ((deltaInv : ℝ) * (etaInv : ℝ)) := by ring
        rw [heq1]
        exact one_div_le_one_div_of_le hden (by nlinarith)
      exact hstep.trans hhalf
    exact le_of_mul_le_mul_left hstep2 hinv_d
  -- Conclude `1 - 1 / etaInv ≤ Pr_{r ~ U_{s n}}[r ∈ goodSet]`.
  have hone : (BitString.uniformList (s n)).toOuterMeasure (goodSet ∪ badSet) = 1 :=
    toOuterMeasure_eq_one_of_support_subset _ hdisj_compl
  have hunion := MeasureTheory.measure_union_le (μ := (BitString.uniformList (s n)).toOuterMeasure)
    goodSet badSet
  rw [hone] at hunion
  have htr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨Probability.PMF.toOuterMeasure_ne_top _ _,
      Probability.PMF.toOuterMeasure_ne_top _ _⟩) hunion
  rw [ENNReal.toReal_one, ENNReal.toReal_add (Probability.PMF.toOuterMeasure_ne_top _ _)
    (Probability.PMF.toOuterMeasure_ne_top _ _)] at htr
  linarith

/-- **Heuristic learning hardness for straight-line NAND circuits (proved unconditionally under
standard Lean axioms)**:
if `P/poly` (represented via the canonical straight-line NAND circuit evaluator `evalNandCircuit`
at polynomial-time representation length `s`) is not efficiently distribution-specific
heurPAC-learnable over a polynomial-time samplable example ensemble `ρ`, then there exists an
infinitely-often one-way function. -/
theorem nanashima_ioOWF_of_not_heurPAC_PPoly
    (s : ℕ → ℕ) (hs : ComputableInPolyTime s encUnary encUnary)
    (ρ : Ensemble) (hρ : ρ.PSamp)
    (hnot : ¬IsHeurPACLearnableOn s evalNandCircuit ρ) :
    ∃ f : List Bool → List Bool, InfinitelyOftenOneWay f :=
  ioOWF_of_not_heurPACOn s hs evalNandCircuit computableInPolyTime_evalNandCircuit ρ hρ hnot

end CslibFrontier.Computability.Complexity
