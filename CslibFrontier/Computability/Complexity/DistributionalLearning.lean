module

public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Ensemble
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Crypto.Computational.OneWay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distributional PAC-learning, heuristic PAC-learning, and cryptographic hardness carriers

This module provides canonical, uniform polynomial-time carriers for Valiant's PAC-learning model,
Nanashima's heuristic PAC-learning (`heurPAC`), distributional PAC-learning (`distPAC`),
distribution-specific learning over `Cslib.Complexity.Ensemble`, infinitely-often one-way
functions, and polynomial-time / quantum worst-case lattice approximation problems (`uSVP`,
`GapSVP`, `GapSIVP`).

All computational efficiency predicates reuse `Turing.MultiTapeTM.ComputableInPolyTime`,
`Cslib.Probability.IsPPTOn`, `Cslib.Crypto.inversionGame`, `Cslib.Quantum.UniformCircuitFamily`,
`Cslib.Crypto.SVP.IsSolution`, and `Cslib.Crypto.GapSVP`.

## Main definitions

* `CslibFrontier.Computability.Complexity.SampleLearner`,
  `CslibFrontier.Computability.Complexity.SampleLearner.IsEfficient`: uniform
  strict PPT sample-based learning algorithms and their efficiency certificate.
* `CslibFrontier.Computability.Complexity.sampleError`,
  `CslibFrontier.Computability.Complexity.drawLabeledSample`: misclassification
  probability and i.i.d. labeled example sampling.
* `CslibFrontier.Computability.Complexity.IsPACLearnable`,
  `CslibFrontier.Computability.Complexity.IsDistPACLearnable`,
  `CslibFrontier.Computability.Complexity.IsWeakDistPACLearnable`,
  `CslibFrontier.Computability.Complexity.IsHeurPACLearnable`,
  `CslibFrontier.Computability.Complexity.IsDistPACLearnableOn`,
  `CslibFrontier.Computability.Complexity.IsHeurPACLearnableOn`:
  uniform polynomial-time learning definitions.
* `CslibFrontier.Computability.Complexity.evalNandCircuit`: total straight-line NAND circuit
  evaluator for uniform
  representations of `P/poly`.
* `CslibFrontier.Computability.Complexity.InfinitelyOftenOneWay`: infinitely-often one-way functions
  built on
  `Cslib.Crypto.inversionGame`.
* `CslibFrontier.Computability.Complexity.intLattice`,
  `CslibFrontier.Computability.Complexity.UniqueSVP`,
  `CslibFrontier.Computability.Complexity.HasPolyTimeUSVP`,
  `CslibFrontier.Computability.Complexity.HasBQPApproxSVP`,
  `CslibFrontier.Computability.Complexity.HasBQPApproxSIVP`: lattice problem carriers.

## Main results

* `CslibFrontier.Computability.Complexity.isDistPACLearnable_of_isPACLearnable`: worst-case
  PAC-learnability implies
  distPAC-learnability for every target distribution.
* `CslibFrontier.Computability.Complexity.isHeurPACLearnable_of_isDistPACLearnable`:
  distPAC-learnability under the
  uniform target distribution implies heurPAC-learnability.
* `CslibFrontier.Computability.Complexity.isDistPACLearnableOn_uniform_iff_isHeurPACLearnableOn`:
  distribution-specific
  distPAC-learning under the uniform target distribution coincides with distribution-specific
  heurPAC-learning.
* `CslibFrontier.Computability.Complexity.isWeakDistPACLearnable_of_isDistPACLearnable`: strong
  distPAC-learnability
  implies weak distPAC-learnability.
* `CslibFrontier.Computability.Complexity.InfinitelyOftenOneWay.of_oneWay`: every strong one-way
  function is
  infinitely-often one-way.
* `CslibFrontier.Computability.Complexity.not_infinitelyOftenOneWay_id`: the identity function is
  not infinitely-often
  one-way.
* `CslibFrontier.Computability.Complexity.hasPolyTimeUSVP_mono`,
  `CslibFrontier.Computability.Complexity.hasBQPApproxSVP_mono`,
  `CslibFrontier.Computability.Complexity.hasBQPApproxSIVP_mono`: monotonicity in the
  approximation factor.
* `CslibFrontier.Computability.Complexity.not_hasBQPApproxSVP_of_lt_one`: no uniform quantum circuit
  family solves
  `GapSVP_γ` for `γ < 1`.

-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib Cslib.BitString Cslib.Complexity Cslib.Crypto Cslib.Probability Cslib.Quantum
  Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Uniform strict-PPT sample-based learners -/

/-- Canonical unary encoding of learning parameters `(n, epsInv, deltaInv, etaInv)`. -/
@[expose] def encLearnParams : ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary encUnary))

/-- Characterization of `encLearnParams` as nested `encPair` of `encUnary`. -/
theorem encLearnParams_eq :
    encLearnParams = encPair encUnary (encPair encUnary (encPair encUnary encUnary)) :=
  rfl

/-- Applying `encLearnParams` to a 4-tuple expands to nested `encPair`. -/
@[simp]
theorem encLearnParams_apply (p : ℕ × ℕ × ℕ × ℕ) :
    encLearnParams p = encPair encUnary (encPair encUnary (encPair encUnary encUnary)) p :=
  rfl

/-- Canonical encoding of a labeled example list `List (List Bool × Bool)`. -/
@[expose] def encLabeledSample : List (List Bool × Bool) ↪ List Bool :=
  encList (encPair encBits encBool)

/-- `encLabeledSample` on the empty list. -/
@[simp]
theorem encLabeledSample_nil : encLabeledSample [] = encList (encPair encBits encBool) [] :=
  rfl

/-- `encLabeledSample` on a `cons` list. -/
@[simp]
theorem encLabeledSample_cons (p : List Bool × Bool) (rest : List (List Bool × Bool)) :
    encLabeledSample (p :: rest) = encList (encPair encBits encBool) (p :: rest) :=
  rfl

/-- A uniform sample-based learning algorithm: chooses a sample size from unary parameters
`(n, epsInv, deltaInv, etaInv)`, maps a labeled sample to a hypothesis description via `ProbComp`,
and evaluates hypotheses via `evalH`. -/
@[ext]
structure SampleLearner where
  /-- Number of labeled examples requested for parameters `(n, epsInv, deltaInv, etaInv)`. -/
  sampleSize : ℕ × ℕ × ℕ × ℕ → ℕ
  /-- Randomized learning map from parameters and labeled sample to hypothesis bits. -/
  learn : (ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool) → ProbComp (List Bool)
  /-- Deterministic hypothesis evaluator `(n, hypothesisBits, inputBits) ↦ Bool`. -/
  evalH : ℕ × List Bool × List Bool → Bool

/-- Native uniform strict-PPT efficiency certificate for a `SampleLearner`. -/
structure SampleLearner.IsEfficient (L : SampleLearner) : Prop where
  /-- The sample size is polynomial-time computable in unary. -/
  sampleSize_poly : ComputableInPolyTime L.sampleSize encLearnParams encUnary
  /-- The learning algorithm is uniform strict PPT. -/
  learn_ppt : IsPPTOn (encPair encLearnParams encLabeledSample) encBits L.learn
  /-- Hypothesis evaluation is deterministic polynomial time. -/
  evalH_poly : ComputableInPolyTime L.evalH (encPair encUnary (encPair encBits encBits)) encBool

/-- Misclassification error `Pr_{x ~ ρ}[evalH (n, h, x) ≠ f x]` of hypothesis `h` against `f`. -/
noncomputable def sampleError (evalH : ℕ × List Bool × List Bool → Bool) (n : ℕ)
    (h : List Bool) (f : List Bool → Bool) (ρ : PMF (List Bool)) : ℝ :=
  (ρ.toOuterMeasure {x | evalH (n, h, x) ≠ f x}).toReal

/-- Characterization of `sampleError` via `PMF.toOuterMeasure`. -/
theorem sampleError_eq (evalH : ℕ × List Bool × List Bool → Bool) (n : ℕ)
    (h : List Bool) (f : List Bool → Bool) (ρ : PMF (List Bool)) :
    sampleError evalH n h f ρ = (ρ.toOuterMeasure {x | evalH (n, h, x) ≠ f x}).toReal := by
  unfold sampleError; rfl

/-- Misclassification error is always nonnegative. -/
theorem sampleError_nonneg (evalH : ℕ × List Bool × List Bool → Bool) (n : ℕ)
    (h : List Bool) (f : List Bool → Bool) (ρ : PMF (List Bool)) :
    0 ≤ sampleError evalH n h f ρ :=
  ENNReal.toReal_nonneg

/-- Misclassification error is zero when the hypothesis agrees with `f` everywhere. -/
theorem sampleError_eq_zero_of_eq {evalH : ℕ × List Bool × List Bool → Bool} {n : ℕ}
    {h : List Bool} {f : List Bool → Bool} (heq : ∀ x, evalH (n, h, x) = f x)
    (ρ : PMF (List Bool)) :
    sampleError evalH n h f ρ = 0 := by
  have hempty : {x : List Bool | evalH (n, h, x) ≠ f x} = ∅ := by
    ext x; simp [heq x]
  simp [sampleError, hempty]

/-- Distribution of `m` i.i.d. labeled examples `(x, f x)` with `x ~ ρ`. -/
noncomputable def drawLabeledSample (f : List Bool → Bool) (ρ : PMF (List Bool)) :
    ℕ → PMF (List (List Bool × Bool))
  | 0 => PMF.pure []
  | m + 1 => ρ.bind fun x => (drawLabeledSample f ρ m).map fun rest => (x, f x) :: rest

/-- Drawing zero labeled examples yields the empty sample deterministically. -/
@[simp]
theorem drawLabeledSample_zero (f : List Bool → Bool) (ρ : PMF (List Bool)) :
    drawLabeledSample f ρ 0 = PMF.pure [] := by
  unfold drawLabeledSample; rfl

/-- Drawing `m + 1` labeled examples draws one example `(x, f x)` independently of the
remaining `m` examples. -/
@[simp]
theorem drawLabeledSample_succ (f : List Bool → Bool) (ρ : PMF (List Bool)) (m : ℕ) :
    drawLabeledSample f ρ (m + 1) =
      ρ.bind fun x => (drawLabeledSample f ρ m).map fun rest => (x, f x) :: rest := by
  conv_lhs => unfold drawLabeledSample

/-- Every sample in the support of `drawLabeledSample f ρ m` has length `m`, and every entry
is `(x, f x)` for some `x ∈ ρ.support`. -/
theorem mem_support_drawLabeledSample {f : List Bool → Bool} {ρ : PMF (List Bool)} {m : ℕ}
    {S : List (List Bool × Bool)} (hS : S ∈ (drawLabeledSample f ρ m).support) :
    S.length = m ∧ ∀ p ∈ S, p.1 ∈ ρ.support ∧ p.2 = f p.1 := by
  induction m generalizing S with
  | zero =>
    rw [drawLabeledSample_zero, PMF.support_pure, Set.mem_singleton_iff] at hS
    subst hS
    simp
  | succ m ih =>
    rw [drawLabeledSample_succ, PMF.mem_support_bind_iff] at hS
    obtain ⟨x, hx, hrest⟩ := hS
    rw [PMF.mem_support_map_iff] at hrest
    obtain ⟨rest, hrest, rfl⟩ := hrest
    obtain ⟨hlen, hmem⟩ := ih hrest
    refine ⟨by simp [hlen], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hx, rfl⟩
    · exact hmem p hp'

/-- Hypothesis output distribution of learner `L` given oracle access to `(f, ρ)`. -/
noncomputable def SampleLearner.runDist (L : SampleLearner) (f : List Bool → Bool)
    (ρ : PMF (List Bool)) (params : ℕ × ℕ × ℕ × ℕ) : PMF (List Bool) :=
  (drawLabeledSample f ρ (L.sampleSize params)).bind fun S =>
    ProbComp.eval (L.learn (params, S))

/-- Characterization of `SampleLearner.runDist`. -/
theorem SampleLearner.runDist_eq (L : SampleLearner) (f : List Bool → Bool)
    (ρ : PMF (List Bool)) (params : ℕ × ℕ × ℕ × ℕ) :
    L.runDist f ρ params =
      (drawLabeledSample f ρ (L.sampleSize params)).bind fun S =>
        ProbComp.eval (L.learn (params, S)) := by
  unfold SampleLearner.runDist; rfl

/-- Learner `L` succeeds on concept `f` and example distribution `ρ` with accuracy `ε` and
confidence `1 - δ` at parameter tuple `params`. -/
@[expose] def SampleLearner.LearnsConceptOn (L : SampleLearner) (n : ℕ) (f : List Bool → Bool)
    (ρ : PMF (List Bool)) (ε δ : ℝ) (params : ℕ × ℕ × ℕ × ℕ) : Prop :=
  1 - δ ≤ ((L.runDist f ρ params).toOuterMeasure {h | sampleError L.evalH n h f ρ ≤ ε}).toReal

/-- Characterization of `SampleLearner.LearnsConceptOn`. -/
theorem SampleLearner.learnsConceptOn_iff (L : SampleLearner) (n : ℕ) (f : List Bool → Bool)
    (ρ : PMF (List Bool)) (ε δ : ℝ) (params : ℕ × ℕ × ℕ × ℕ) :
    L.LearnsConceptOn n f ρ ε δ params ↔
      1 - δ ≤
        ((L.runDist f ρ params).toOuterMeasure {h | sampleError L.evalH n h f ρ ≤ ε}).toReal :=
  Iff.rfl

/-- Every word in the support of `ρ` has length `n`. -/
@[expose] def SupportedOnLength (n : ℕ) (ρ : PMF (List Bool)) : Prop :=
  ∀ x ∈ ρ.support, x.length = n

/-- Any event containing the full support of a PMF has outer measure `1`. -/
theorem toOuterMeasure_eq_one_of_support_subset {α : Type*} (p : PMF α) {S : Set α}
    (h : p.support ⊆ S) : p.toOuterMeasure S = 1 := by
  refine le_antisymm (Probability.PMF.toOuterMeasure_le_one _ _) ?_
  have hsupp1 : p.toOuterMeasure p.support = 1 := by
    rw [PMF.toOuterMeasure_apply]
    have hind : ∀ a, Set.indicator p.support p a = p a := fun a => by
      by_cases ha : p a = 0
      · rw [Set.indicator_of_notMem (by simp [ha]), ha]
      · rw [Set.indicator_of_mem (by simp [ha])]
    simp_rw [hind]
    exact p.tsum_coe
  exact hsupp1 ▸ MeasureTheory.measure_mono h

/-- The uniform distribution on `n`-bit strings is supported on words of length `n`. -/
theorem supportedOnLength_uniformList (n : ℕ) :
    SupportedOnLength n (BitString.uniformList n) := by
  intro x hx
  rw [BitString.uniformList, PMF.mem_support_map_iff] at hx
  obtain ⟨b, _, rfl⟩ := hx
  exact List.length_ofFn

/-! ### Learning models: PAC, distPAC, weak distPAC, heurPAC, and distribution-specific -/

/-- **Valiant's PAC-learning** for an `s(n)`-represented evaluation rule `eval`. -/
@[expose] def IsPACLearnable (s : ℕ → ℕ) (eval : ℕ → List Bool → List Bool → Bool) : Prop :=
  ∃ L : SampleLearner, L.IsEfficient ∧
    ∀ (n epsInv deltaInv : ℕ), 1 ≤ epsInv → 1 ≤ deltaInv →
      ∀ r : List Bool, r.length = s n →
        ∀ ρ : PMF (List Bool), SupportedOnLength n ρ →
          L.LearnsConceptOn n (eval n r) ρ (1 / (epsInv : ℝ)) (1 / (deltaInv : ℝ))
            (n, epsInv, deltaInv, 1)

/-- **Distributional PAC-learning (`distPAC`)** for evaluation rule `eval` and target distribution
`μ` over `s(n)`-bit concept representations. -/
@[expose] def IsDistPACLearnable (s : ℕ → ℕ) (eval : ℕ → List Bool → List Bool → Bool)
    (μ : ℕ → PMF (List Bool)) : Prop :=
  ∃ L : SampleLearner, L.IsEfficient ∧
    ∀ (n epsInv deltaInv etaInv : ℕ), 1 ≤ epsInv → 1 ≤ deltaInv → 1 ≤ etaInv →
      1 - 1 / (etaInv : ℝ) ≤
        ((μ n).toOuterMeasure
          {r | r.length = s n ∧ ∀ ρ : PMF (List Bool), SupportedOnLength n ρ →
            L.LearnsConceptOn n (eval n r) ρ (1 / (epsInv : ℝ)) (1 / (deltaInv : ℝ))
              (n, epsInv, deltaInv, etaInv)}).toReal

/-- **Weak distributional PAC-learning** for evaluation rule `eval` and target distribution `μ`:
achieves error `≤ 1 / 2 - 1 / (n + 2) ^ d` for a fixed polynomial degree `d ≥ 1`. -/
@[expose] def IsWeakDistPACLearnable (s : ℕ → ℕ) (eval : ℕ → List Bool → List Bool → Bool)
    (μ : ℕ → PMF (List Bool)) : Prop :=
  ∃ (L : SampleLearner) (d : ℕ), L.IsEfficient ∧ 1 ≤ d ∧
    ∀ (n deltaInv etaInv : ℕ), 1 ≤ deltaInv → 1 ≤ etaInv →
      1 - 1 / (etaInv : ℝ) ≤
        ((μ n).toOuterMeasure
          {r | r.length = s n ∧ ∀ ρ : PMF (List Bool), SupportedOnLength n ρ →
            L.LearnsConceptOn n (eval n r) ρ (1 / 2 - 1 / ((n + 2 : ℝ) ^ d)) (1 / (deltaInv : ℝ))
              (n, 1, deltaInv, etaInv)}).toReal

/-- **Nanashima's heuristic PAC-learning (`heurPAC`)** for an `s(n)`-represented evaluation rule
`eval` (under the uniform target distribution on `{0, 1}^{s(n)}`). -/
@[expose] def IsHeurPACLearnable (s : ℕ → ℕ) (eval : ℕ → List Bool → List Bool → Bool) : Prop :=
  ∃ L : SampleLearner, L.IsEfficient ∧
    ∀ (n epsInv deltaInv etaInv : ℕ), 1 ≤ epsInv → 1 ≤ deltaInv → 1 ≤ etaInv →
      ∀ ρ : PMF (List Bool), SupportedOnLength n ρ →
        1 - 1 / (etaInv : ℝ) ≤
          ((BitString.uniformList (s n)).toOuterMeasure
            {r | L.LearnsConceptOn n (eval n r) ρ (1 / (epsInv : ℝ)) (1 / (deltaInv : ℝ))
              (n, epsInv, deltaInv, etaInv)}).toReal

/-- **Distribution-specific distPAC-learning** over a fixed example ensemble `ρ`. -/
@[expose] def IsDistPACLearnableOn (s : ℕ → ℕ) (eval : ℕ → List Bool → List Bool → Bool)
    (μ : ℕ → PMF (List Bool)) (ρ : Ensemble) : Prop :=
  ∃ L : SampleLearner, L.IsEfficient ∧
    ∀ (n epsInv deltaInv etaInv : ℕ), 1 ≤ epsInv → 1 ≤ deltaInv → 1 ≤ etaInv →
      1 - 1 / (etaInv : ℝ) ≤
        ((μ n).toOuterMeasure
          {r | r.length = s n ∧
            L.LearnsConceptOn n (eval n r) (ρ.dist n) (1 / (epsInv : ℝ)) (1 / (deltaInv : ℝ))
              (n, epsInv, deltaInv, etaInv)}).toReal

/-- **Distribution-specific heurPAC-learning** over a fixed example ensemble `ρ`. -/
@[expose] def IsHeurPACLearnableOn (s : ℕ → ℕ) (eval : ℕ → List Bool → List Bool → Bool)
    (ρ : Ensemble) : Prop :=
  IsDistPACLearnableOn s eval (fun n => BitString.uniformList (s n)) ρ

/-! ### Foundational implications between learning models -/

/-- Worst-case PAC-learnability implies distPAC-learnability for every target distribution `μ`
supported on representations of length `s n`. -/
theorem isDistPACLearnable_of_isPACLearnable {s : ℕ → ℕ}
    {eval : ℕ → List Bool → List Bool → Bool} {μ : ℕ → PMF (List Bool)}
    (hμ : ∀ n, SupportedOnLength (s n) (μ n))
    (hpac : IsPACLearnable s eval) :
    IsDistPACLearnable s eval μ := by
  obtain ⟨L, hLeff, hL⟩ := hpac
  let L' : SampleLearner :=
    { sampleSize := fun p => L.sampleSize (p.1, p.2.1, p.2.2.1, 1)
      learn := fun q => L.learn ((q.1.1, q.1.2.1, q.1.2.2.1, 1), q.2)
      evalH := L.evalH }
  have hproj : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ => (p.1, p.2.1, p.2.2.1, (1 : ℕ)))
      encLearnParams encLearnParams := by
    unfold encLearnParams
    fun_prop
  have hL'eff : L'.IsEfficient :=
    { sampleSize_poly := hLeff.sampleSize_poly.comp hproj
      learn_ppt := hLeff.learn_ppt.preprocess
        (prepare := fun q : (ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool) =>
          ((q.1.1, q.1.2.1, q.1.2.2.1, 1), q.2))
        (hproj.comp (ComputableInPolyTime.fst _ _) |>.prod (ComputableInPolyTime.snd _ _))
      evalH_poly := hLeff.evalH_poly }
  refine ⟨L', hL'eff, fun n epsInv deltaInv etaInv he hd heta => ?_⟩
  have hsup : (μ n).support ⊆
      {r | r.length = s n ∧ ∀ ρ, SupportedOnLength n ρ →
        L'.LearnsConceptOn n (eval n r) ρ (1 / (epsInv : ℝ)) (1 / (deltaInv : ℝ))
          (n, epsInv, deltaInv, etaInv)} := by
    intro r hr
    refine ⟨hμ n r hr, fun ρ hρ => hL n epsInv deltaInv he hd r (hμ n r hr) ρ hρ⟩
  have hone : (μ n).toOuterMeasure
      {r | r.length = s n ∧ ∀ ρ, SupportedOnLength n ρ →
        L'.LearnsConceptOn n (eval n r) ρ (1 / (epsInv : ℝ)) (1 / (deltaInv : ℝ))
          (n, epsInv, deltaInv, etaInv)} = 1 := by
    refine le_antisymm (Probability.PMF.toOuterMeasure_le_one _ _) ?_
    have hsupp1 : (μ n).toOuterMeasure (μ n).support = 1 := by
      rw [PMF.toOuterMeasure_apply]
      have hind : ∀ a, Set.indicator (μ n).support (μ n) a = μ n a := fun a => by
        by_cases ha : μ n a = 0
        · rw [Set.indicator_of_notMem (by simp [ha]), ha]
        · rw [Set.indicator_of_mem (by simp [ha])]
      simp_rw [hind]
      exact (μ n).tsum_coe
    exact hsupp1 ▸ MeasureTheory.measure_mono hsup
  rw [hone, ENNReal.toReal_one]
  have hpos : (0 : ℝ) ≤ 1 / (etaInv : ℝ) := by positivity
  linarith

/-- Distributional PAC-learnability under the uniform target distribution implies Nanashima's
heuristic PAC-learnability. -/
theorem isHeurPACLearnable_of_isDistPACLearnable {s : ℕ → ℕ}
    {eval : ℕ → List Bool → List Bool → Bool}
    (h : IsDistPACLearnable s eval (fun n => BitString.uniformList (s n))) :
    IsHeurPACLearnable s eval := by
  obtain ⟨L, hLeff, hL⟩ := h
  refine ⟨L, hLeff, fun n epsInv deltaInv etaInv he hd heta ρ hρ => ?_⟩
  have hmono :
      {r | r.length = s n ∧ ∀ ρ', SupportedOnLength n ρ' →
        L.LearnsConceptOn n (eval n r) ρ' (1 / (epsInv : ℝ)) (1 / (deltaInv : ℝ))
          (n, epsInv, deltaInv, etaInv)} ⊆
      {r | L.LearnsConceptOn n (eval n r) ρ (1 / (epsInv : ℝ)) (1 / (deltaInv : ℝ))
        (n, epsInv, deltaInv, etaInv)} :=
    fun _ hr => hr.2 ρ hρ
  exact (hL n epsInv deltaInv etaInv he hd heta).trans
    (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hmono))

/-- Distribution-specific distPAC-learning under the uniform target distribution coincides with
distribution-specific heurPAC-learning. -/
theorem isDistPACLearnableOn_uniform_iff_isHeurPACLearnableOn (s : ℕ → ℕ)
    (eval : ℕ → List Bool → List Bool → Bool) (ρ : Ensemble) :
    IsDistPACLearnableOn s eval (fun n => BitString.uniformList (s n)) ρ ↔
      IsHeurPACLearnableOn s eval ρ := by
  unfold IsHeurPACLearnableOn; exact Iff.rfl

/-- Strong distPAC-learnability implies weak distPAC-learnability. -/
theorem isWeakDistPACLearnable_of_isDistPACLearnable {s : ℕ → ℕ}
    {eval : ℕ → List Bool → List Bool → Bool} {μ : ℕ → PMF (List Bool)}
    (h : IsDistPACLearnable s eval μ) :
    IsWeakDistPACLearnable s eval μ := by
  obtain ⟨L, hLeff, hL⟩ := h
  let L' : SampleLearner :=
    { sampleSize := fun p => L.sampleSize (p.1, 4, p.2.2.1, p.2.2.2)
      learn := fun q => L.learn ((q.1.1, 4, q.1.2.2.1, q.1.2.2.2), q.2)
      evalH := L.evalH }
  have hproj : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ => (p.1, (4 : ℕ), p.2.2.1, p.2.2.2))
      encLearnParams encLearnParams := by
    unfold encLearnParams
    fun_prop
  have hL'eff : L'.IsEfficient :=
    { sampleSize_poly := hLeff.sampleSize_poly.comp hproj
      learn_ppt := hLeff.learn_ppt.preprocess
        (prepare := fun q : (ℕ × ℕ × ℕ × ℕ) × List (List Bool × Bool) =>
          ((q.1.1, 4, q.1.2.2.1, q.1.2.2.2), q.2))
        (hproj.comp (ComputableInPolyTime.fst _ _) |>.prod (ComputableInPolyTime.snd _ _))
      evalH_poly := hLeff.evalH_poly }
  refine ⟨L', 2, hL'eff, by decide, fun n deltaInv etaInv hd heta => ?_⟩
  have hstrong := hL n 4 deltaInv etaInv (by decide) hd heta
  refine hstrong.trans (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun r hr => ⟨hr.1, fun ρ hρ => ?_⟩))
  have hr' := hr.2 ρ hρ
  have heps : (1 / (4 : ℝ)) ≤ 1 / 2 - 1 / ((n + 2 : ℝ) ^ 2) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h4 : (4 : ℝ) ≤ (n + 2 : ℝ) ^ 2 := by nlinarith
    have hinv : 1 / ((n + 2 : ℝ) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  refine hr'.trans (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun h hh => le_trans hh heps))

/-- Positive non-vacuity witness: the constant-`false` concept class is efficiently PAC-, distPAC-,
and heurPAC-learnable. -/
theorem isPACLearnable_const_false (s : ℕ → ℕ) :
    IsPACLearnable s (fun _ _ _ => false) := by
  let L : SampleLearner :=
    { sampleSize := fun _ => 0
      learn := fun _ => pure []
      evalH := fun _ => false }
  have hLeff : L.IsEfficient :=
    { sampleSize_poly := ComputableInPolyTime.const 0
      learn_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
      evalH_poly := ComputableInPolyTime.const false }
  refine ⟨L, hLeff, fun n epsInv deltaInv he hd r _ ρ _ => ?_⟩
  have hrun : L.runDist (fun _ => false) ρ (n, epsInv, deltaInv, 1) = PMF.pure [] := by
    simp [SampleLearner.runDist, L]
  have herr : sampleError L.evalH n [] (fun _ => false) ρ = 0 := by
    simp [sampleError, L]
  have hmem : ([] : List Bool) ∈ {h | sampleError L.evalH n h (fun _ => false) ρ ≤
    1 / (epsInv : ℝ)} := by
    simp only [Set.mem_ofPred_eq, herr]
    positivity
  unfold SampleLearner.LearnsConceptOn
  rw [hrun, PMF.toOuterMeasure_pure_apply]
  simp only [hmem, ↓reduceIte, ENNReal.toReal_one]
  have : (0 : ℝ) ≤ 1 / (deltaInv : ℝ) := by positivity
  linarith

/-! ### Canonical straight-line NAND circuit evaluator for `P/poly` -/

/-- Read a natural number from a slice of `desc` (LSB-first). -/
private def readIndex (bits : List Bool) : ℕ :=
  bits.foldr (fun b acc => b.toNat + 2 * acc) 0

/-- Evaluate one straight-line NAND gate step given current wire values `wires` and two index
chunks. -/
private def nandGateStep (wires : List Bool) (i j : ℕ) : List Bool :=
  let len := wires.length
  let a := if len = 0 then false else wires.getD (i % len) false
  let b := if len = 0 then false else wires.getD (j % len) false
  wires ++ [!(a && b)]

/-- Run `g` NAND gates decoded in `2 * w`-bit blocks from `desc` starting from wire list `wires`. -/
private def evalNandGates (w : ℕ) : ℕ → List Bool → List Bool → List Bool
  | 0, _, wires => wires
  | g + 1, desc, wires =>
    let i := readIndex (desc.take w)
    let j := readIndex ((desc.drop w).take w)
    evalNandGates w g (desc.drop (2 * w)) (nandGateStep wires i j)

/-- Canonical total straight-line NAND circuit evaluator on `n`-bit inputs `x` and circuit
description `desc`. Every De Morgan circuit of polynomial size has a polynomial-length
description under `evalNandCircuit`. -/
def evalNandCircuit (n : ℕ) (desc : List Bool) (x : List Bool) : Bool :=
  let w := Nat.clog 2 (n + desc.length + 2) + 1
  let g := desc.length / (2 * w)
  let init := (List.range n).map fun k => x.getD k false
  let final := evalNandGates w g desc (init ++ [false, true])
  final.getLastD false

private theorem readIndex_eq_binaryValue_reverse (bits : List Bool) :
    readIndex bits = Cslib.BitString.binaryValue bits.reverse := by
  induction bits with
  | nil => simp [readIndex, Cslib.BitString.binaryValue]
  | cons b bs ih =>
    simp only [readIndex, List.foldr_cons, List.reverse_cons, Cslib.BitString.binaryValue_snoc]
    rw [← readIndex, ih]
    omega

private def evalNandStep (w : ℕ) (st : List Bool × List Bool) : List Bool × List Bool :=
  (st.1.drop (2 * w),
    nandGateStep st.2 (readIndex (st.1.take w)) (readIndex ((st.1.drop w).take w)))

private theorem evalNandGates_eq_iterate (w g : ℕ) (desc wires : List Bool) :
    evalNandGates w g desc wires = ((evalNandStep w)^[g] (desc, wires)).2 := by
  induction g generalizing desc wires with
  | zero => rfl
  | succ g ih =>
    simp only [evalNandGates, Function.iterate_succ_apply, evalNandStep]
    exact ih _ _

private theorem evalNandStep_iterate_lengths (w i : ℕ) (desc wires : List Bool) :
    ((evalNandStep w)^[i] (desc, wires)).1.length ≤ desc.length ∧
      ((evalNandStep w)^[i] (desc, wires)).2.length = wires.length + i := by
  induction i generalizing desc wires with
  | zero => simp
  | succ i ih =>
    simp only [Function.iterate_succ_apply, evalNandStep]
    have ⟨h1, h2⟩ := ih (desc.drop (2 * w))
      (nandGateStep wires (readIndex (desc.take w)) (readIndex ((desc.drop w).take w)))
    have hdrop : (desc.drop (2 * w)).length ≤ desc.length := by simp
    have hstep_len : (nandGateStep wires (readIndex (desc.take w))
        (readIndex ((desc.drop w).take w))).length = wires.length + 1 := by
      simp [nandGateStep]
    exact ⟨h1.trans hdrop, by rw [h2, hstep_len]; omega⟩

private theorem getLastD_eq_reverse_headD (l : List Bool) (d : Bool) :
    l.getLastD d = l.reverse.headD d := by
  induction l generalizing d with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b bs =>
      rw [List.getLastD_cons, ih a]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      cases bs.reverse with
      | nil => simp [List.headD]
      | cons c cs => simp [List.headD]

/-- `evalNandCircuit` is deterministic polynomial-time computable in `(n, desc, x)`. -/
theorem computableInPolyTime_evalNandCircuit :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => evalNandCircuit p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool := by
  let E := encPair encUnary (encPair encBits encBits)
  let ESt := encPair encBits encBits
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) E encUnary := by
    fun_prop
  have hdesc : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) E encBits := by
    fun_prop
  have hx : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) E encBits := by
    fun_prop
  have hw : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => Nat.clog 2 (p.1 + p.2.1.length + 2) + 1) E encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.unary_clog_const 2).comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.length_bits.comp hdesc))
          (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.const 1)
  have hg : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        p.2.1.length / (2 * (Nat.clog 2 (p.1 + p.2.1.length + 2) + 1))) E encUnary :=
    ComputableInPolyTime.unary_div'
      (ComputableInPolyTime.length_bits.comp hdesc)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hw)
  have hinit_bits : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        ((List.range p.1).map fun k => p.2.2.getD k false) ++ [false, true]) E encBits := by
    have hmap : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          (List.range p.1).map fun k => p.2.2.getD k false) E encBits :=
      ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
        (ComputableInPolyTime.range.comp hn)
        (show ComputableInPolyTime
            (fun p : (ℕ × List Bool × List Bool) × ℕ => p.1.2.2.getD p.2 false)
            (encPair E encUnary) encBool by
          simpa only [Function.comp_def] using
            ComputableInPolyTime.bitsGetDWithInput
              (hx.comp (ComputableInPolyTime.fst E encUnary))
              (ComputableInPolyTime.snd E encUnary) false)
    exact ComputableInPolyTime.bitsAppend hmap (ComputableInPolyTime.const [false, true])
  have hstep : ComputableInPolyTime
      (fun q : ℕ × (List Bool × List Bool) => evalNandStep q.1 q.2)
      (encPair encUnary ESt) ESt := by
    let EQ := encPair encUnary ESt
    have hqw : ComputableInPolyTime (fun q : ℕ × (List Bool × List Bool) => q.1) EQ encUnary := by
      fun_prop
    have hqd : ComputableInPolyTime (fun q : ℕ × (List Bool × List Bool) => q.2.1) EQ encBits := by
      fun_prop
    have hqwire : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) => q.2.2) EQ encBits := by fun_prop
    have h2w : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) => 2 * q.1) EQ encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hqw
    have hnext_d : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) => q.2.1.drop (2 * q.1)) EQ encBits :=
      ComputableInPolyTime.bitsDropWithInput hqd h2w
    have hi_bits : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) => q.2.1.take q.1) EQ encBits :=
      ComputableInPolyTime.bitsTakeWithInput hqd hqw
    have hj_bits : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) => (q.2.1.drop q.1).take q.1) EQ encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hqd hqw) hqw
    have hi_nat : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) => readIndex (q.2.1.take q.1)) EQ encNat := by
      have h := ComputableInPolyTime.bitsBinaryValue.comp
        (ComputableInPolyTime.bitsReverse.comp hi_bits)
      convert h using 1
      funext q
      exact readIndex_eq_binaryValue_reverse _
    have hj_nat : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) => readIndex ((q.2.1.drop q.1).take q.1))
        EQ encNat := by
      have h := ComputableInPolyTime.bitsBinaryValue.comp
        (ComputableInPolyTime.bitsReverse.comp hj_bits)
      convert h using 1
      funext q
      exact readIndex_eq_binaryValue_reverse _
    have hlen : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) => q.2.2.length) EQ encUnary :=
      ComputableInPolyTime.length_bits.comp hqwire
    have hlen_bin : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) => q.2.2.length) EQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp hlen
    have hi_idx : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) =>
          min q.2.2.length (readIndex (q.2.1.take q.1) % q.2.2.length))
        EQ encUnary :=
      ComputableInPolyTime.binary_min_unary' hlen
        (ComputableInPolyTime.binary_mod' hi_nat hlen_bin)
    have hj_idx : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) =>
          min q.2.2.length (readIndex ((q.2.1.drop q.1).take q.1) % q.2.2.length))
        EQ encUnary :=
      ComputableInPolyTime.binary_min_unary' hlen
        (ComputableInPolyTime.binary_mod' hj_nat hlen_bin)
    have hcond0 : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) => decide (q.2.2.length = 0)) EQ encBool :=
      ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 0)
    have ha : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) =>
          if q.2.2.length = 0 then false
          else q.2.2.getD (readIndex (q.2.1.take q.1) % q.2.2.length) false) EQ encBool := by
      have hget := ComputableInPolyTime.bitsGetDWithInput hqwire hi_idx false
      have hite := ComputableInPolyTime.ite_decide hcond0 (ComputableInPolyTime.const false) hget
      convert hite using 1
      funext q
      by_cases h0 : q.2.2.length = 0
      · simp [h0]
      · have hlt : readIndex (q.2.1.take q.1) % q.2.2.length < q.2.2.length :=
          Nat.mod_lt _ (Nat.pos_of_ne_zero h0)
        simp [h0, Nat.min_eq_right hlt.le]
    have hb : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) =>
          if q.2.2.length = 0 then false
          else q.2.2.getD (readIndex ((q.2.1.drop q.1).take q.1) % q.2.2.length) false)
        EQ encBool := by
      have hget := ComputableInPolyTime.bitsGetDWithInput hqwire hj_idx false
      have hite := ComputableInPolyTime.ite_decide hcond0 (ComputableInPolyTime.const false) hget
      convert hite using 1
      funext q
      by_cases h0 : q.2.2.length = 0
      · simp [h0]
      · have hlt : readIndex ((q.2.1.drop q.1).take q.1) % q.2.2.length < q.2.2.length :=
          Nat.mod_lt _ (Nat.pos_of_ne_zero h0)
        simp [h0, Nat.min_eq_right hlt.le]
    have hbit' : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List Bool) =>
          [!((if q.2.2.length = 0 then false
              else q.2.2.getD (readIndex (q.2.1.take q.1) % q.2.2.length) false) &&
             (if q.2.2.length = 0 then false
              else q.2.2.getD (readIndex ((q.2.1.drop q.1).take q.1) % q.2.2.length) false))])
        EQ encBits := by
      have hnot_and : ComputableInPolyTime
          (fun q : ℕ × (List Bool × List Bool) =>
            decide ((!((if q.2.2.length = 0 then false
                else q.2.2.getD (readIndex (q.2.1.take q.1) % q.2.2.length) false) &&
               (if q.2.2.length = 0 then false
                else q.2.2.getD (readIndex ((q.2.1.drop q.1).take q.1) % q.2.2.length) false))) =
              true))
          EQ encBool := by
        have hraw : ComputableInPolyTime
            (fun q : ℕ × (List Bool × List Bool) =>
              !((if q.2.2.length = 0 then false
                  else q.2.2.getD (readIndex (q.2.1.take q.1) % q.2.2.length) false) &&
                 (if q.2.2.length = 0 then false
                  else q.2.2.getD (readIndex ((q.2.1.drop q.1).take q.1) % q.2.2.length) false)))
            EQ encBool := by fun_prop
        convert hraw using 1
        funext q
        simp
      have hite := ComputableInPolyTime.ite_decide hnot_and
        (ComputableInPolyTime.const (encOut := encBits) [true])
        (ComputableInPolyTime.const (encOut := encBits) [false])
      convert hite using 1
      funext q
      cases (!((if q.2.2.length = 0 then false
          else q.2.2.getD (readIndex (q.2.1.take q.1) % q.2.2.length) false) &&
         (if q.2.2.length = 0 then false
          else q.2.2.getD (readIndex ((q.2.1.drop q.1).take q.1) % q.2.2.length) false))) <;>
        rfl
    exact hnext_d.prod (ComputableInPolyTime.bitsAppend hqwire hbit')
  have hiter : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (evalNandStep (Nat.clog 2 (p.1 + p.2.1.length + 2) + 1))^[
          p.2.1.length / (2 * (Nat.clog 2 (p.1 + p.2.1.length + 2) + 1))]
          (p.2.1, ((List.range p.1).map fun k => p.2.2.getD k false) ++ [false, true]))
      E ESt := by
    refine ComputableInPolyTime.iterateWith hw hg (hdesc.prod hinit_bits) hstep
      (bound := fun p => 4 * ((E p).length + 1))
      (PolyBounded.of_forall_le 4 1 fun p => by simp) ?_
    intro p i hi
    have hdiv_le : p.2.1.length / (2 * (Nat.clog 2 (p.1 + p.2.1.length + 2) + 1)) ≤ p.2.1.length :=
      Nat.div_le_self _ _
    have ⟨h1, h2⟩ := evalNandStep_iterate_lengths
      (Nat.clog 2 (p.1 + p.2.1.length + 2) + 1) i p.2.1
      (((List.range p.1).map fun k => p.2.2.getD k false) ++ [false, true])
    have hElen : p.1 + p.2.1.length ≤ (E p).length := by
      simp only [E, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      omega
    simp only [ESt, length_encPair, encBits_apply]
    simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
      List.length_nil] at h2
    omega
  have hfinal_rev : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (evalNandGates (Nat.clog 2 (p.1 + p.2.1.length + 2) + 1)
          (p.2.1.length / (2 * (Nat.clog 2 (p.1 + p.2.1.length + 2) + 1)))
          p.2.1 (((List.range p.1).map fun k => p.2.2.getD k false) ++ [false, true])).reverse)
      E encBits := by
    have h := ComputableInPolyTime.bitsReverse.comp
      ((ComputableInPolyTime.snd encBits encBits).comp hiter)
    convert h using 1
    funext p
    simp [evalNandGates_eq_iterate]
  have hhead :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hfinal_rev
  have heq : (fun p : ℕ × List Bool × List Bool => evalNandCircuit p.1 p.2.1 p.2.2) =
      (fun list => list.headD false) ∘
        (fun p : ℕ × List Bool × List Bool =>
          (evalNandGates (Nat.clog 2 (p.1 + p.2.1.length + 2) + 1)
            (p.2.1.length / (2 * (Nat.clog 2 (p.1 + p.2.1.length + 2) + 1)))
            p.2.1 (((List.range p.1).map fun k => p.2.2.getD k false) ++
              [false, true])).reverse) := by
    funext p
    simp only [Function.comp_def, evalNandCircuit, getLastD_eq_reverse_headD]
  rw [heq]
  exact hhead

/-! ### Infinitely-often one-way functions -/

/-- **Infinitely-often one-way function**: a deterministic polynomial-time function `f` for which
there exists an infinite set `S ⊆ ℕ` of input lengths on which every uniform strict-PPT inverter
succeeds with negligible probability in `Cslib.Crypto.inversionGame`. -/
structure InfinitelyOftenOneWay (f : List Bool → List Bool) : Prop where
  /-- Deterministic polynomial-time evaluation. -/
  polyTime : ComputableInPolyTime f encBits encBits
  /-- Infinite set of input lengths on which every PPT inverter has negligible success. -/
  infSecure : ∃ S : Set ℕ, S.Infinite ∧
    ∀ (adversary : Inverter), IsPPT encBits adversary →
      ∀ c : ℕ, ∃ N : ℕ, ∀ n ∈ S, N ≤ n →
        Game.succProbability (ProbComp.eval (inversionGame f adversary n)) ≤
          ((n + 1 : ℝ≥0) ^ c)⁻¹

/-- Every strong `Cslib.Crypto.OneWay` function is infinitely-often one-way (witnessed by
`S = Set.univ`). -/
theorem InfinitelyOftenOneWay.of_oneWay {f : List Bool → List Bool} (hf : OneWay f) :
    InfinitelyOftenOneWay f where
  polyTime := hf.polyTime
  infSecure := by
    refine ⟨Set.univ, Set.infinite_univ, fun adversary hPPT c => ?_⟩
    have hneg := hf.inversion_negligible adversary hPPT
    have hp : PolynomiallyBounded (fun n : ℕ => (n + 1) ^ c) := by fun_prop
    have hev := hneg.eventually_le_inv_polynomial hp (fun n => by positivity)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n _ hn => ?_⟩
    have hR := hN n hn
    rw [one_div] at hR
    exact_mod_cast hR

/-- The identity function is not infinitely-often one-way. -/
theorem not_infinitelyOftenOneWay_id : ¬InfinitelyOftenOneWay (fun x : List Bool => x) := by
  intro h
  obtain ⟨S, hSinf, hsec⟩ := h.infSecure
  let inv : Inverter := fun _ y => pure y
  have hinv : IsPPT encBits inv :=
    (ComputableInPolyTime.snd encUnary encBits).isPPTOn
  obtain ⟨N, hN⟩ := hsec inv hinv 1
  obtain ⟨n, hnS, hnN⟩ := hSinf.exists_gt (max N 1)
  have hsucc :
      Game.succProbability (ProbComp.eval (inversionGame (fun x : List Bool => x) inv n)) = 1 := by
    simp [inversionGame, inversionExperiment, inv, Game.succProbability]
  have hle := hN n hnS (le_trans (le_max_left N 1) hnN.le)
  rw [hsucc, pow_one] at hle
  have hgt : (1 : ℝ≥0) < (n + 1 : ℝ≥0) := by
    have : 1 < n + 1 := by omega
    exact_mod_cast this
  have hlt : ((n + 1 : ℝ≥0))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  exact not_lt_of_ge hle hlt

/-! ### Worst-case lattice problem carriers (`uSVP`, `GapSVP`, `GapSIVP`) -/

/-- Integer lattice in `EuclideanSpace ℝ (Fin n)` spanned by the columns of
`B : Matrix (Fin n) (Fin n) ℤ`. -/
noncomputable def intLattice (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range fun j : Fin n => WithLp.toLp 2 fun i : Fin n => (B i j : ℝ))

/-- Canonical binary encoding of a pair `(n, B)` representing an `n × n` integer matrix. -/
def encIntMatrix : (Σ n : ℕ, Matrix (Fin n) (Fin n) ℤ) ↪ List Bool where
  toFun p :=
    encPair encUnary (encList encIntBin)
      (p.1, (List.finRange p.1).flatMap fun i => (List.finRange p.1).map fun j => p.2 i j)
  inj' := by
    rintro ⟨n₁, B₁⟩ ⟨n₂, B₂⟩ h
    have hpair := (encPair encUnary (encList encIntBin)).injective h
    obtain rfl : n₁ = n₂ := congrArg Prod.fst hpair
    have hlist := congrArg Prod.snd hpair
    dsimp only at hlist
    congr 1
    ext i j
    have hnpos : 0 < n₁ := Nat.zero_lt_of_lt i.isLt
    have hlen_flat (f : Fin n₁ → Fin n₁ → ℤ) : ∀ l : List (Fin n₁),
        (l.flatMap fun r => (List.finRange n₁).map fun c => f r c).length = l.length * n₁ := by
      intro l
      induction l with
      | nil => simp
      | cons r rs ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
    have hlen (B : Matrix (Fin n₁) (Fin n₁) ℤ) :
        ((List.finRange n₁).flatMap fun r => (List.finRange n₁).map fun c => B r c).getD
          (i.val * n₁ + j.val) 0 = B i j := by
      have hidx : i.val * n₁ + j.val <
          ((List.finRange n₁).flatMap fun r => (List.finRange n₁).map fun c => B r c).length := by
        rw [hlen_flat (fun r c => B r c), List.length_finRange]
        nlinarith [i.isLt, j.isLt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      have hget : ∀ (l : List (Fin n₁)) (f : Fin n₁ → Fin n₁ → ℤ) (k : ℕ)
          (hk : k < (l.flatMap fun r => (List.finRange n₁).map fun c => f r c).length),
          (l.flatMap fun r => (List.finRange n₁).map fun c => f r c)[k]'hk =
            f (l[k / n₁]'(by
              rw [hlen_flat] at hk
              exact (Nat.div_lt_iff_lt_mul hnpos).mpr hk))
              ⟨k % n₁, Nat.mod_lt _ hnpos⟩ := by
        intro l
        induction l with
        | nil => intro f k hk; simp at hk
        | cons r rs ih =>
          intro f k hk
          simp only [List.flatMap_cons] at hk ⊢
          by_cases hkn : k < n₁
          · rw [List.getElem_append_left (by simp [hkn])]
            simp [Nat.div_eq_of_lt hkn, Nat.mod_eq_of_lt hkn]
          · have hge : n₁ ≤ k := Nat.le_of_not_lt hkn
            rw [List.getElem_append_right (by simp [hge])]
            have hk' : k -
              n₁ < (rs.flatMap fun r => (List.finRange n₁).map fun c => f r c).length := by
              simp only [List.length_append, List.length_map, List.length_finRange] at hk
              omega
            have hrec := ih f (k - n₁) hk'
            simp only [List.length_map, List.length_finRange]
            rw [hrec]
            congr 1
            · have hdiv : k / n₁ = (k - n₁) / n₁ + 1 := by
                rw [Nat.div_eq_sub_div hnpos hge]
              simp [hdiv]
            · ext
              simp [Nat.mod_eq_sub_mod hge]
      have hres := hget (List.finRange n₁) B (i.val * n₁ + j.val) hidx
      have hdiv : (i.val * n₁ + j.val) / n₁ = i.val := by
        rw [mul_comm i.val n₁, Nat.mul_add_div hnpos, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (i.val * n₁ + j.val) % n₁ = j.val := by
        rw [mul_comm i.val n₁, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      simpa [hdiv, hmod] using hres
    have h1 := hlen B₁
    have h2 := hlen B₂
    rw [hlist] at h1
    exact h1.symm.trans h2

/-- A lattice `L` is a `γ`-unique SVP (`γ`-uSVP) instance if it has a shortest nonzero vector `v`
such that every vector in `L` not parallel to `v` has norm strictly exceeding `γ * ‖v‖`. -/
@[expose] def UniqueSVP {n : ℕ} (γ : ℝ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < ZLattice.minimum L ∧
    ∃ v : EuclideanSpace ℝ (Fin n), v ∈ L ∧ v ≠ 0 ∧ ‖v‖ = ZLattice.minimum L ∧
      ∀ w ∈ L, (∀ k : ℤ, w ≠ k • v) → γ * ‖v‖ < ‖w‖

/-- Monotonicity: a `γ₂`-uSVP lattice with `γ₁ ≤ γ₂` is also a `γ₁`-uSVP lattice. -/
theorem UniqueSVP.anti {n : ℕ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (h : UniqueSVP γ₂ L) :
    UniqueSVP γ₁ L := by
  obtain ⟨hpos, v, hvL, hv0, hvmin, huniq⟩ := h
  refine ⟨hpos, v, hvL, hv0, hvmin, fun w hw hnp => ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hγ (norm_nonneg v)) (huniq w hw hnp)

/-- A deterministic polynomial-time algorithm solves `γ(n)`-uSVP on full-rank integer lattices. -/
@[expose] def HasPolyTimeUSVP (γ : ℕ → ℝ) : Prop :=
  ∃ solve : List Bool → List Bool, ComputableInPolyTime solve encBits encBits ∧
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ), 1 ≤ n → B.det ≠ 0 →
      UniqueSVP (γ n) (intLattice n B) →
        ∃ (c : Fin n → ℤ),
          solve (encIntMatrix ⟨n, B⟩) = encList encIntBin (List.ofFn c) ∧
          SVP.IsSolution 1 (intLattice n B)
            (WithLp.toLp 2 fun i : Fin n => ∑ j : Fin n, (c j : ℝ) * (B i j : ℝ))

/-- Encoding of a `GapSVP` / `GapSIVP` instance `(n, B, d)` with rational threshold
`d = p / q`. -/
def encLatticeGapInstance : (Σ n : ℕ, Matrix (Fin n) (Fin n) ℤ) × ℕ × ℕ ↪ List Bool :=
  encPair encIntMatrix (encPair encNat encNat)

/-- A uniform polynomial-time quantum circuit family (`BQP`) solves `GapSVP_{γ(n)}` on full-rank
integer lattices, separating `λ₁(L) ≤ d` from `γ(n) * d < λ₁(L)`. -/
@[expose] def HasBQPApproxSVP (γ : ℕ → ℝ) : Prop :=
  ∃ F : UniformCircuitFamily,
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (p q : ℕ), 1 ≤ n → B.det ≠ 0 → 0 < q →
      (ZLattice.minimum (intLattice n B) ≤ (p : ℝ) / q →
        2 / 3 ≤ F.acceptProb (encLatticeGapInstance (⟨n, B⟩, p, q))) ∧
      (γ n * ((p : ℝ) / q) < ZLattice.minimum (intLattice n B) →
        F.acceptProb (encLatticeGapInstance (⟨n, B⟩, p, q)) ≤ 1 / 3)

/-- A uniform polynomial-time quantum circuit family (`BQP`) solves `GapSIVP_{γ(n)}` on full-rank
integer lattices, separating `λ_n(L) ≤ d` from `γ(n) * d < λ_n(L)`. -/
@[expose] def HasBQPApproxSIVP (γ : ℕ → ℝ) : Prop :=
  ∃ F : UniformCircuitFamily,
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (p q : ℕ), 1 ≤ n → B.det ≠ 0 → 0 < q →
      (ZLattice.successiveMinimum (intLattice n B) n ≤ (p : ℝ) / q →
        2 / 3 ≤ F.acceptProb (encLatticeGapInstance (⟨n, B⟩, p, q))) ∧
      (γ n * ((p : ℝ) / q) < ZLattice.successiveMinimum (intLattice n B) n →
        F.acceptProb (encLatticeGapInstance (⟨n, B⟩, p, q)) ≤ 1 / 3)

/-- Monotonicity of `HasPolyTimeUSVP` in the approximation factor. -/
theorem hasPolyTimeUSVP_mono {γ₁ γ₂ : ℕ → ℝ} (h : ∀ n, γ₁ n ≤ γ₂ n)
    (h1 : HasPolyTimeUSVP γ₁) : HasPolyTimeUSVP γ₂ := by
  obtain ⟨solve, hpoly, hok⟩ := h1
  exact ⟨solve, hpoly, fun n B hn hdet hu => hok n B hn hdet (hu.anti (h n))⟩

/-- Monotonicity of `HasBQPApproxSVP` in the approximation factor. -/
theorem hasBQPApproxSVP_mono {γ₁ γ₂ : ℕ → ℝ} (h : ∀ n, γ₁ n ≤ γ₂ n)
    (h1 : HasBQPApproxSVP γ₁) : HasBQPApproxSVP γ₂ := by
  obtain ⟨F, hF⟩ := h1
  refine ⟨F, fun n B p q hn hdet hq => ⟨(hF n B p q hn hdet hq).1, fun hno => ?_⟩⟩
  refine (hF n B p q hn hdet hq).2 ?_
  have hd : (0 : ℝ) ≤ (p : ℝ) / q := by positivity
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h n) hd) hno

/-- Monotonicity of `HasBQPApproxSIVP` in the approximation factor. -/
theorem hasBQPApproxSIVP_mono {γ₁ γ₂ : ℕ → ℝ} (h : ∀ n, γ₁ n ≤ γ₂ n)
    (h1 : HasBQPApproxSIVP γ₁) : HasBQPApproxSIVP γ₂ := by
  obtain ⟨F, hF⟩ := h1
  refine ⟨F, fun n B p q hn hdet hq => ⟨(hF n B p q hn hdet hq).1, fun hno => ?_⟩⟩
  refine (hF n B p q hn hdet hq).2 ?_
  have hd : (0 : ℝ) ≤ (p : ℝ) / q := by positivity
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h n) hd) hno

/-- Sharpness: no uniform quantum circuit family solves `GapSVP_γ` when `γ 1 < 1` (since on the
unit integer lattice `ℤ`, `λ₁(ℤ) = 1`, so `d = 1` is simultaneously a YES and NO instance). -/
theorem not_hasBQPApproxSVP_of_lt_one {γ : ℕ → ℝ} (hγ : γ 1 < 1) : ¬HasBQPApproxSVP γ := by
  rintro ⟨F, hF⟩
  let B : Matrix (Fin 1) (Fin 1) ℤ := 1
  have hdet : B.det ≠ 0 := by simp [B]
  have hmin : ZLattice.minimum (intLattice 1 B) = 1 := by
    let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => (1 : ℝ)
    have he0_mem : e0 ∈ intLattice 1 B :=
      Submodule.subset_span ⟨0, by ext i; fin_cases i; simp [B, e0]⟩
    have he0_norm : ‖e0‖ = 1 := by
      simp [e0, EuclideanSpace.norm_eq]
    have he0_ne : e0 ≠ 0 := fun h => by rw [h, norm_zero] at he0_norm; norm_num at he0_norm
    have hL : intLattice 1 B ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨e0, he0_mem, he0_ne⟩
    refine le_antisymm ((ZLattice.minimum_le_norm he0_mem he0_ne).trans_eq he0_norm) ?_
    refine (ZLattice.le_minimum_iff hL).2 fun v hvL hv0 => ?_
    have hv_int : ∃ k : ℤ, k • e0 = v := by
      have hspan : intLattice 1 B = Submodule.span ℤ ({e0} : Set (EuclideanSpace ℝ (Fin 1))) := by
        unfold intLattice
        congr 1
        ext w
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨j, rfl⟩
          fin_cases j
          ext i; fin_cases i; simp [B, e0]
        · rintro rfl
          exact ⟨0, by ext i; fin_cases i; simp [B, e0]⟩
      rw [hspan, Submodule.mem_span_singleton] at hvL
      exact hvL
    obtain ⟨k, rfl⟩ := hv_int
    have hk0 : k ≠ 0 := fun h => hv0 (by simp [h])
    rw [← Int.cast_smul_eq_zsmul ℝ k e0, norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
      ← Int.cast_abs]
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast h1
  have ⟨hyes, hno⟩ := hF 1 B 1 1 le_rfl hdet Nat.one_pos
  have hacc1 : 2 / 3 ≤ F.acceptProb (encLatticeGapInstance (⟨1, B⟩, 1, 1)) :=
    hyes (by simp [hmin])
  have hacc2 : F.acceptProb (encLatticeGapInstance (⟨1, B⟩, 1, 1)) ≤ 1 / 3 :=
    hno (by simp [hmin, hγ])
  linarith

end CslibFrontier.Computability.Complexity
