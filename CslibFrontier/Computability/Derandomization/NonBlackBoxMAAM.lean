/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Derandomization
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PerfectCompleteness
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
public import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
public import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.SeedEnumeration
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.Schedule
public import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
public import CslibFrontier.Computability.Complexity.HardnessEncoding.Program
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Derandomization
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Queries
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Reconstruction
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Sampling

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Combinatorics.Lautemann
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Finite.List

/-!
# Non-black-box hardness-versus-randomness and promise Arthur–Merlin derandomization

This module develops promise Arthur–Merlin protocols, instance-dependent (non-black-box) targeted
pseudorandom and hitting-set generators, and derandomization theorems collapsing `PromiseBPP` to
`PromiseP` and `PromiseMA` (or `PromiseAM`) to `PromiseNP`.

## Main definitions

* `Cslib.Complexity.PromiseProblem.SolvesAsMerlinArthur`, `Cslib.Complexity.PromiseMA`:
  two-sided bounded-error promise Merlin–Arthur protocols.
* `Cslib.Complexity.PromiseProblem.SolvesAsArthurMerlin`, `Cslib.Complexity.PromiseAM`:
  two-sided bounded-error promise Arthur–Merlin protocols.
* `Cslib.Complexity.PromiseProblem.SolvesAsMerlinArthurOne`, `Cslib.Complexity.PromiseMAOne`,
  `Cslib.Complexity.PromiseProblem.SolvesAsArthurMerlinOne`, `Cslib.Complexity.PromiseAMOne`:
  perfect-completeness promise Merlin–Arthur and Arthur–Merlin protocols.
* `Cslib.Complexity.TargetedFoolsAt`, `Cslib.Complexity.IsPolyTimeTargetedPRG`:
  instance-dependent polynomial-time pseudorandom generators fooling a verifier on almost all
  instances.
* `Cslib.Complexity.TargetedHitsAt`, `Cslib.Complexity.IsPolyTimeTargetedHSG`:
  instance-dependent polynomial-time hitting-set generators hitting dense tests on almost all
  instances.
* `Cslib.Complexity.batchFn`, `Cslib.Complexity.targetedNWGen`, `Cslib.Complexity.encodedBatch`:
  instance-dependent truth tables from fast batch-computable sequences, the targeted
  Nisan–Wigderson generator, and its concatenated Reed–Muller and Hadamard encoding.
* `Cslib.Complexity.extendMask`, `Cslib.Complexity.nwUniformQueryTables`,
  `Cslib.Complexity.nwUniformPredictor`: explicit polynomial-time uniform non-adaptive query
  reconstructor matching the Nisan–Wigderson trial predictor bit for bit.

## Main results

* `Cslib.Complexity.ofSet_mem_PromiseMA`, `Cslib.Complexity.ofSet_mem_PromiseAM`: exact agreement
  with `MA` and `AM` on decision problems.
* `Cslib.Complexity.PromiseMA_subset_PromiseAM`, `Cslib.Complexity.PromiseMA_eq_PromiseMAOne`,
  `Cslib.Complexity.PromiseAM_eq_PromiseAMOne`: structural inclusions, error amplification, and
  Lautemann shift-based perfect completeness for promise Arthur–Merlin protocols.
* `Cslib.Complexity.PromiseMA_eq_PromiseNP_of_PromiseBPP_subset_PromiseP`: promise derandomization
  of `PromiseBPP` on instance–witness pairs collapses `PromiseMA` to `PromiseNP`.
* `Cslib.Complexity.PromiseBPP_eq_PromiseP_of_targetedPRG`,
  `Cslib.Complexity.PromiseBPP_eq_PromiseP_of_targetedHSG`,
  `Cslib.Complexity.PromiseMA_eq_PromiseNP_of_targetedHSG`,
  `Cslib.Complexity.PromiseAM_eq_PromiseNP_of_nondetTargetedHSG`: non-black-box targeted PRG and
  two-stage Lautemann targeted hitting-set derandomization theorems.
* `Cslib.Complexity.PromiseBPP_eq_PromiseP_of_batchAverageCaseHard`,
  `Cslib.Complexity.PromiseMA_eq_PromiseNP_of_batchAverageCaseHard`,
  `Cslib.Complexity.PromiseBPP_eq_PromiseP_of_batchWorstCaseHard`,
  `Cslib.Complexity.PromiseMA_eq_PromiseNP_of_batchWorstCaseHard`: derandomization from fast
  batch-computable average-case and worst-case hard sequences on almost all inputs.
* `Cslib.Complexity.nwUniform_reconstruction_dichotomy`,
  `Cslib.Complexity.PromiseBPP_eq_PromiseP_of_uniformAlmostAllHard`,
  `Cslib.Complexity.PromiseMA_eq_PromiseNP_of_uniformAlmostAllHard`,
  `Cslib.Complexity.nwUniform_listDecoding_recovery`: purely uniform non-adaptive query
  reconstruction, list-decoding recovery, and derandomization from uniform almost-all-inputs
  hardness.
-/

@[expose] public section

namespace Cslib.Complexity

open Finset Filter Turing.MultiTapeTM PromiseProblem

section PromiseArthurMerlin

variable {α β : Type} {enc : α ↪ List Bool} {Q : PromiseProblem α} {A : Set α}

/-! ### Promise Merlin–Arthur and Arthur–Merlin definitions -/

namespace PromiseProblem

/-- `V` solves the promise problem `Q` as a Merlin–Arthur verifier, with proofs of length `q` and
random strings of length `p`, both evaluated at the length of the encoded instance: on every
yes-instance some proof is accepted on at least two thirds of the random strings, and on every
no-instance every proof is rejected on at least two thirds of them. Instances outside the promise
are unconstrained. -/
def SolvesAsMerlinArthur (enc : α ↪ List Bool) (q p : Polynomial ℕ)
    (V : α × List Bool → Bool) (Q : PromiseProblem α) : Prop :=
  ∀ a, (a ∈ Q.yes → ∃ y : Fin (q.eval (enc a).length) → Bool,
      BoundedErrorAt enc p (fun z => V (z.1, List.ofFn y ++ z.2)) a true) ∧
    (a ∈ Q.no → ∀ y : Fin (q.eval (enc a).length) → Bool,
      BoundedErrorAt enc p (fun z => V (z.1, List.ofFn y ++ z.2)) a false)

/-- `V` solves the promise problem `Q` as a Merlin–Arthur verifier with error exponent `e`: on every
yes-instance some proof fails on at most a `2 ^ (-e(n))` fraction of random strings, and on every
no-instance every proof succeeds on at most a `2 ^ (-e(n))` fraction of random strings. -/
def SolvesAsMerlinArthurWithErrorExponent (enc : α ↪ List Bool) (e q p : Polynomial ℕ)
    (V : α × List Bool → Bool) (Q : PromiseProblem α) : Prop :=
  ∀ a, (a ∈ Q.yes → ∃ y : Fin (q.eval (enc a).length) → Bool,
      ErrorExponentAt enc e p (fun z => V (z.1, List.ofFn y ++ z.2)) a true) ∧
    (a ∈ Q.no → ∀ y : Fin (q.eval (enc a).length) → Bool,
      ErrorExponentAt enc e p (fun z => V (z.1, List.ofFn y ++ z.2)) a false)

/-- `V` solves the promise problem `Q` as a perfectly complete Merlin–Arthur verifier with soundness
error `1 / 2`: on every yes-instance some proof is accepted on every random string, and on every
no-instance every proof is accepted on at most half of the random strings. -/
def SolvesAsMerlinArthurOne (enc : α ↪ List Bool) (q p : Polynomial ℕ)
    (V : α × List Bool → Bool) (Q : PromiseProblem α) : Prop :=
  ∀ a, (a ∈ Q.yes → ∃ y : Fin (q.eval (enc a).length) → Bool,
      ∀ r : Fin (p.eval (enc a).length) → Bool, V (a, List.ofFn y ++ List.ofFn r) = true) ∧
    (a ∈ Q.no → ∀ y : Fin (q.eval (enc a).length) → Bool,
      2 * (univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
        V (a, List.ofFn y ++ List.ofFn r) = true).card ≤ 2 ^ p.eval (enc a).length)

/-- `V` solves the promise problem `Q` as an Arthur–Merlin verifier, with random strings of length
`p` and replies of length `q`, both evaluated at the length of the encoded instance: on every
yes-instance at least two thirds of random strings have an accepted reply, and on every no-instance
at least two thirds have none. -/
def SolvesAsArthurMerlin (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V : α × List Bool → Bool) (Q : PromiseProblem α) : Prop :=
  ∀ a, (a ∈ Q.yes → 2 * 2 ^ p.eval (enc a).length ≤
      3 * (univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
        ∃ y : Fin (q.eval (enc a).length) → Bool, V (a, List.ofFn r ++ List.ofFn y) = true).card) ∧
    (a ∈ Q.no → 2 * 2 ^ p.eval (enc a).length ≤
      3 * (univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
        ∀ y : Fin (q.eval (enc a).length) → Bool, V (a, List.ofFn r ++ List.ofFn y) = false).card)

/-- `V` solves the promise problem `Q` as an Arthur–Merlin verifier with error exponent `e`: on
every yes-instance at most a `2 ^ (-e(n))` fraction of random strings have no accepted reply, and on
every no-instance at most a `2 ^ (-e(n))` fraction have one. -/
def SolvesAsArthurMerlinWithErrorExponent (enc : α ↪ List Bool) (e p q : Polynomial ℕ)
    (V : α × List Bool → Bool) (Q : PromiseProblem α) : Prop :=
  ∀ a, (a ∈ Q.yes → 2 ^ e.eval (enc a).length *
      (univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
        ∀ y : Fin (q.eval (enc a).length) → Bool, V (a, List.ofFn r ++ List.ofFn y) = false).card ≤
      2 ^ p.eval (enc a).length) ∧
    (a ∈ Q.no → 2 ^ e.eval (enc a).length *
      (univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
        ∃ y : Fin (q.eval (enc a).length) → Bool, V (a, List.ofFn r ++ List.ofFn y) = true).card ≤
      2 ^ p.eval (enc a).length)

/-- `V` solves the promise problem `Q` as a perfectly complete Arthur–Merlin verifier with soundness
error `1 / 2`: on every yes-instance every random string has an accepted reply, and on every
no-instance at most half of the random strings have one. -/
def SolvesAsArthurMerlinOne (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V : α × List Bool → Bool) (Q : PromiseProblem α) : Prop :=
  ∀ a, (a ∈ Q.yes → ∀ r : Fin (p.eval (enc a).length) → Bool,
      ∃ y : Fin (q.eval (enc a).length) → Bool, V (a, List.ofFn r ++ List.ofFn y) = true) ∧
    (a ∈ Q.no → 2 * (univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
      ∃ y : Fin (q.eval (enc a).length) → Bool, V (a, List.ofFn r ++ List.ofFn y) = true).card ≤
        2 ^ p.eval (enc a).length)

/-- An Arthur–Merlin promise verifier is equivalent to a bounded-error promise solver via
existential quantification over Merlin's reply. -/
theorem solvesAsArthurMerlin_iff_solvesWithBoundedError {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} :
    Q.SolvesAsArthurMerlin enc p q V ↔
      Q.SolvesWithBoundedError enc p (arthurMerlinSlice enc q V) := by
  simp only [SolvesAsArthurMerlin, SolvesWithBoundedError, BoundedErrorAt, arthurMerlinSlice,
    decide_eq_true_iff, decide_eq_false_iff_not, not_exists, Bool.not_eq_true]

/-- An Arthur–Merlin promise verifier with error exponent `e` is equivalent to an error-exponent
promise solver via existential quantification over Merlin's reply. -/
theorem solvesAsArthurMerlinWithErrorExponent_iff_solvesWithErrorExponent {e p q : Polynomial ℕ}
    {V : α × List Bool → Bool} :
    Q.SolvesAsArthurMerlinWithErrorExponent enc e p q V ↔
      Q.SolvesWithErrorExponent enc e p (arthurMerlinSlice enc q V) := by
  simp only [SolvesAsArthurMerlinWithErrorExponent, SolvesWithErrorExponent, ErrorExponentAt,
    Bool.not_true, Bool.not_false, arthurMerlinSlice, decide_eq_true_iff, decide_eq_false_iff_not,
    not_exists, Bool.not_eq_true]

end PromiseProblem

/-- The promise problems solved by polynomial-time Merlin–Arthur verifiers with two-sided bounded
error (`1 / 3`). -/
def PromiseMA (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ (q p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encPair enc encBits) encBool ∧ Q.SolvesAsMerlinArthur enc q p V}

/-- The promise problems solved by polynomial-time perfectly complete Merlin–Arthur verifiers with
soundness error `1 / 2`. -/
def PromiseMAOne (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ (q p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encPair enc encBits) encBool ∧ Q.SolvesAsMerlinArthurOne enc q p V}

/-- The promise problems solved by polynomial-time Arthur–Merlin verifiers with two-sided bounded
error (`1 / 3`). -/
def PromiseAM (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encPair enc encBits) encBool ∧ Q.SolvesAsArthurMerlin enc p q V}

/-- The promise problems solved by polynomial-time perfectly complete Arthur–Merlin verifiers with
soundness error `1 / 2`. -/
def PromiseAMOne (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encPair enc encBits) encBool ∧ Q.SolvesAsArthurMerlinOne enc p q V}

theorem mem_PromiseMA_iff :
    Q ∈ PromiseMA enc ↔ ∃ (q p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime V (encPair enc encBits) encBool ∧ Q.SolvesAsMerlinArthur enc q p V :=
  Iff.rfl

theorem mem_PromiseAM_iff :
    Q ∈ PromiseAM enc ↔ ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime V (encPair enc encBits) encBool ∧ Q.SolvesAsArthurMerlin enc p q V :=
  Iff.rfl

/-- `PromiseMA` agrees with `MA` on decision problems. -/
@[simp] theorem ofSet_mem_PromiseMA : ofSet A ∈ PromiseMA enc ↔ A ∈ MA enc := Iff.rfl

/-- `PromiseAM` agrees with `AM` on decision problems. -/
@[simp] theorem ofSet_mem_PromiseAM : ofSet A ∈ PromiseAM enc ↔ A ∈ AM enc := Iff.rfl

/-- `PromiseMAOne` agrees with `MAOne` on decision problems. -/
@[simp] theorem ofSet_mem_PromiseMAOne : ofSet A ∈ PromiseMAOne enc ↔ A ∈ MAOne enc := Iff.rfl

/-- `PromiseAMOne` agrees with `AMOne` on decision problems. -/
@[simp] theorem ofSet_mem_PromiseAMOne : ofSet A ∈ PromiseAMOne enc ↔ A ∈ AMOne enc := Iff.rfl

/-- Every promise problem separated by a language in `MA` belongs to `PromiseMA`. -/
theorem promiseClass_MA_subset_PromiseMA : promiseClass (MA enc) ⊆ PromiseMA enc := by
  rintro Q ⟨B, ⟨q, p, V, hV, hB⟩, hyes, hno⟩
  exact ⟨q, p, V, hV, fun a => ⟨fun ha => (hB a).1 (hyes ha),
    fun ha => (hB a).2 (Set.disjoint_right.1 hno ha)⟩⟩

/-- Every promise problem separated by a language in `AM` belongs to `PromiseAM`. -/
theorem promiseClass_AM_subset_PromiseAM : promiseClass (AM enc) ⊆ PromiseAM enc := by
  rintro Q ⟨B, ⟨p, q, V, hV, hB⟩, hyes, hno⟩
  exact ⟨p, q, V, hV, fun a => ⟨fun ha => (hB a).1 (hyes ha),
    fun ha => (hB a).2 (Set.disjoint_right.1 hno ha)⟩⟩

/-- **`PromiseNP ⊆ PromiseMA`**: an `NP` verifier flips no coins. -/
theorem PromiseNP_subset_PromiseMA : PromiseNP enc ⊆ PromiseMA enc :=
  (promiseClass_mono NP_subset_MA).trans promiseClass_MA_subset_PromiseMA

/-- **`PromiseBPP ⊆ PromiseMA`**: a bounded-error promise solver reads an empty proof. -/
theorem PromiseBPP_subset_PromiseMA : PromiseBPP enc ⊆ PromiseMA enc := by
  rintro Q ⟨p, V, hV, hQ⟩
  have hnil (a : α) (y : Fin ((0 : Polynomial ℕ).eval (enc a).length) → Bool) :
      List.ofFn y = [] :=
    List.eq_nil_of_length_eq_zero (by simp)
  refine ⟨0, p, V, hV, fun a => ⟨fun ha => ⟨fun _ => false, ?_⟩, fun ha y => ?_⟩⟩
  · simpa only [hnil, List.nil_append] using (hQ a).1 ha
  · simpa only [hnil, List.nil_append] using (hQ a).2 ha

/-! ### Error reduction for `PromiseMA` and `PromiseAM` -/

private theorem merlinArthurRepeat_ofFn_append_local {q r p : Polynomial ℕ}
    {V : α × List Bool → Bool}
    (a : α) (y : Fin (q.eval (enc a).length) → Bool) (w : List Bool) :
    merlinArthurRepeat enc q r p V (a, List.ofFn y ++ w) =
      repeatMajority enc r p (fun z => V (z.1, List.ofFn y ++ z.2)) (a, w) := by
  rw [merlinArthurRepeat, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]

/-- **Error reduction for `PromiseMA`**: taking the strict majority of `12 e(n)` independent runs
on one fixed proof reduces the error to at most `2 ^ (-e(n))` without changing the proof length. -/
theorem PromiseProblem.SolvesAsMerlinArthur.repeatMajority {q p : Polynomial ℕ}
    {V : α × List Bool → Bool} (h : Q.SolvesAsMerlinArthur enc q p V) (e : Polynomial ℕ) :
    Q.SolvesAsMerlinArthurWithErrorExponent enc e q (12 * e * p)
      (merlinArthurRepeat enc q (6 * e) p V) :=
  fun a => ⟨fun ha => let ⟨y, hy⟩ := (h a).1 ha
      ⟨y, (hy.repeatMajority e).congr fun _ => (merlinArthurRepeat_ofFn_append_local a y _).symm⟩,
    fun ha y => (((h a).2 ha y).repeatMajority e).congr fun _ =>
      (merlinArthurRepeat_ofFn_append_local a y _).symm⟩

/-- Error at most `2 ^ (-e(n)) ≤ 1 / 4` implies bounded error `1 / 3` for `PromiseMA`. -/
theorem PromiseProblem.SolvesAsMerlinArthurWithErrorExponent.solvesAsMerlinArthur
    {e q p : Polynomial ℕ} {V : α × List Bool → Bool}
    (h : Q.SolvesAsMerlinArthurWithErrorExponent enc e q p V) (he : ∀ n, 2 ≤ e.eval n) :
    Q.SolvesAsMerlinArthur enc q p V :=
  fun a => ⟨fun ha => let ⟨y, hy⟩ := (h a).1 ha; ⟨y, hy.boundedErrorAt (he _)⟩,
    fun ha y => ((h a).2 ha y).boundedErrorAt (he _)⟩

/-- A promise problem is in `PromiseMA` iff it has a fixed polynomial proof length `q` and, for
every polynomial `e`, a polynomial-time Merlin–Arthur verifier with error at most `2 ^ (-e(n))`. -/
theorem mem_PromiseMA_iff_exists_forall_errorExponent :
    Q ∈ PromiseMA enc ↔ ∃ q : Polynomial ℕ, ∀ e : Polynomial ℕ, ∃ (p : Polynomial ℕ)
      (V : α × List Bool → Bool), ComputableInPolyTime V (encPair enc encBits) encBool ∧
        Q.SolvesAsMerlinArthurWithErrorExponent enc e q p V :=
  ⟨fun ⟨q, p, V, hV, h⟩ => ⟨q, fun e => ⟨12 * e * p, _,
      computableInPolyTime_merlinArthurRepeat hV _ _ _, h.repeatMajority e⟩⟩,
    fun ⟨q, h⟩ => let ⟨p, V, hV, h⟩ := h 2
      ⟨q, p, V, hV, h.solvesAsMerlinArthur fun _ => by simp⟩⟩

private theorem arthurMerlinSlice_arthurMerlinRepeat_local {e p q : Polynomial ℕ}
    {V : α × List Bool → Bool} (a : α)
    (x : Fin ((12 * e * p).eval (enc a).length) → Bool) :
    repeatMajority enc (6 * e) p (arthurMerlinSlice enc q V) (a, List.ofFn x) =
      arthurMerlinSlice enc (12 * e * q) (arthurMerlinRepeat enc (6 * e) p q V)
        (a, List.ofFn x) := by
  have hlen (s : Polynomial ℕ) : (12 * e * s).eval (enc a).length =
      2 * (6 * e).eval (enc a).length * s.eval (enc a).length := by
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
    ring
  revert x
  rw [hlen p]
  intro x
  rw [repeatMajority_ofFn, arthurMerlinSlice, hlen q]
  simp only [arthurMerlinSlice, decide_eq_true_iff,
    exists_arthurMerlinRepeat_ofFn_append_ofFn_iff]

/-- **Error reduction for `PromiseAM`**: taking the strict majority of `12 e(n)` parallel runs
reduces the error to at most `2 ^ (-e(n))`. -/
theorem PromiseProblem.SolvesAsArthurMerlin.repeatMajority {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} (h : Q.SolvesAsArthurMerlin enc p q V) (e : Polynomial ℕ) :
    Q.SolvesAsArthurMerlinWithErrorExponent enc e (12 * e * p) (12 * e * q)
      (arthurMerlinRepeat enc (6 * e) p q V) := by
  rw [solvesAsArthurMerlinWithErrorExponent_iff_solvesWithErrorExponent]
  have h' := (solvesAsArthurMerlin_iff_solvesWithBoundedError.1 h).repeatMajority e
  exact fun a => ⟨fun ha => ((h' a).1 ha).congr (arthurMerlinSlice_arthurMerlinRepeat_local a),
    fun ha => ((h' a).2 ha).congr (arthurMerlinSlice_arthurMerlinRepeat_local a)⟩

/-- Error at most `2 ^ (-e(n)) ≤ 1 / 4` implies bounded error `1 / 3` for `PromiseAM`. -/
theorem PromiseProblem.SolvesAsArthurMerlinWithErrorExponent.solvesAsArthurMerlin
    {e p q : Polynomial ℕ} {V : α × List Bool → Bool}
    (h : Q.SolvesAsArthurMerlinWithErrorExponent enc e p q V) (he : ∀ n, 2 ≤ e.eval n) :
    Q.SolvesAsArthurMerlin enc p q V :=
  solvesAsArthurMerlin_iff_solvesWithBoundedError.2
    ((solvesAsArthurMerlinWithErrorExponent_iff_solvesWithErrorExponent.1
      h).solvesWithBoundedError he)

/-- A promise problem is in `PromiseAM` iff, for every polynomial `e`, it has a polynomial-time
Arthur–Merlin verifier with error at most `2 ^ (-e(n))`. -/
theorem mem_PromiseAM_iff_forall_errorExponent :
    Q ∈ PromiseAM enc ↔ ∀ e : Polynomial ℕ, ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime V (encPair enc encBits) encBool ∧
        Q.SolvesAsArthurMerlinWithErrorExponent enc e p q V :=
  ⟨fun ⟨p, q, V, hV, h⟩ e => ⟨12 * e * p, 12 * e * q, _,
      computableInPolyTime_arthurMerlinRepeat hV _ _ _, h.repeatMajority e⟩,
    fun h => let ⟨p, q, V, hV, h⟩ := h 2
      ⟨p, q, V, hV, h.solvesAsArthurMerlin fun _ => by simp⟩⟩

/-! ### `PromiseMA ⊆ PromiseAM` -/

/-- **`PromiseMA ⊆ PromiseAM`**: amplify a promise Merlin–Arthur verifier to error at most
`2 ^ (-(q(n) + 2))` without lengthening Merlin's `q(n)`-bit proof, then let Arthur send his coins
first and Merlin reply with the proof. On yes-instances the good proof succeeds on at least `3 / 4`
of random strings; on no-instances a union bound over all `2 ^ q(n)` proofs leaves at most a `1 / 4`
fraction of random strings with any accepted proof. -/
theorem PromiseMA_subset_PromiseAM : PromiseMA enc ⊆ PromiseAM enc := by
  rintro Q ⟨q, p, V, hV, hMA⟩
  set e : Polynomial ℕ := q + 2
  set P : Polynomial ℕ := 12 * e * p
  set W : α × List Bool → Bool := merlinArthurRepeat enc q (6 * e) p V
  have hW : ComputableInPolyTime W (encPair enc encBits) encBool :=
    computableInPolyTime_merlinArthurRepeat hV _ _ _
  have hamp : Q.SolvesAsMerlinArthurWithErrorExponent enc e q P W := hMA.repeatMajority e
  -- Swap the order of Arthur's random string (length `P`) and Merlin's reply (length `q`).
  let V' : α × List Bool → Bool := fun x =>
    W (x.1, x.2.drop (P.eval (enc x.1).length) ++ x.2.take (P.eval (enc x.1).length))
  have hV' : ComputableInPolyTime V' (encPair enc encBits) encBool := by
    refine hW.comp ((ComputableInPolyTime.fst enc encBits).prod ?_)
    have hP : ComputableInPolyTime (fun x : α × List Bool => P.eval (enc x.1).length)
        (encPair enc encBits) encUnary :=
      (ComputableInPolyTime.unary_eval P).comp
        ((ComputableInPolyTime.encoding_length enc).comp (.fst enc encBits))
    exact ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsDropWithInput (.snd enc encBits) hP)
      (ComputableInPolyTime.bitsTakeWithInput (.snd enc encBits) hP)
  have hswap (a : α) (r : BitString (P.eval (enc a).length))
      (y : BitString (q.eval (enc a).length)) :
      V' (a, List.ofFn r ++ List.ofFn y) = W (a, List.ofFn y ++ List.ofFn r) := by
    simp only [V', List.drop_left' List.length_ofFn, List.take_left' List.length_ofFn]
  refine ⟨P, q, V', hV', fun a => ?_⟩
  set Pn := P.eval (enc a).length
  set Qn := q.eval (enc a).length
  have heVal : e.eval (enc a).length = Qn + 2 := by
    simp [e, Qn]
  constructor
  · intro ha
    obtain ⟨y, hy⟩ := (hamp a).1 ha
    simp only [ErrorExponentAt, Bool.not_true, heVal] at hy
    have h4 : 4 * #{r : BitString Pn | W (a, List.ofFn y ++ List.ofFn r) = false} ≤ 2 ^ Pn := by
      have hpow : 4 ≤ 2 ^ (Qn + 2) := by
        rw [pow_add]
        exact Nat.le_mul_of_pos_left 4 (Nat.two_pow_pos Qn)
      exact (Nat.mul_le_mul_right _ hpow).trans hy
    have hgood : #{r : BitString Pn | W (a, List.ofFn y ++ List.ofFn r) = true} ≤
        #{r : BitString Pn | ∃ y' : BitString Qn, V' (a, List.ofFn r ++ List.ofFn y') = true} :=
      card_le_card fun r hr => mem_filter.2 ⟨mem_univ _, y, by
        rw [hswap]; exact (mem_filter.1 hr).2⟩
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (BitString Pn)))
      (fun r => W (a, List.ofFn y ++ List.ofFn r) = true)
    simp only [Bool.not_eq_true, card_univ, BitString.card] at hsum
    change 2 * 2 ^ Pn ≤ 3 * #{r : BitString Pn |
      ∃ y' : BitString Qn, V' (a, List.ofFn r ++ List.ofFn y') = true}
    omega
  · intro ha
    have hbad (y : BitString Qn) :
        2 ^ (Qn + 2) * #{r : BitString Pn | W (a, List.ofFn y ++ List.ofFn r) = true} ≤ 2 ^ Pn := by
      simpa only [ErrorExponentAt, Bool.not_false, heVal] using (hamp a).2 ha y
    have hsub : (univ.filter fun r : BitString Pn =>
          ∃ y : BitString Qn, V' (a, List.ofFn r ++ List.ofFn y) = true) ⊆
        univ.biUnion fun y : BitString Qn =>
          univ.filter fun r : BitString Pn => W (a, List.ofFn y ++ List.ofFn r) = true := by
      intro r hr
      obtain ⟨y, hy⟩ := (mem_filter.1 hr).2
      rw [hswap] at hy
      exact mem_biUnion.2 ⟨y, mem_univ _, mem_filter.2 ⟨mem_univ _, hy⟩⟩
    have hunion : 4 * #{r : BitString Pn |
        ∃ y : BitString Qn, V' (a, List.ofFn r ++ List.ofFn y) = true} ≤ 2 ^ Pn := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos Qn)
      calc 2 ^ Qn * (4 * #{r : BitString Pn |
              ∃ y : BitString Qn, V' (a, List.ofFn r ++ List.ofFn y) = true})
          ≤ 2 ^ Qn * (4 * ∑ y : BitString Qn,
              #{r : BitString Pn | W (a, List.ofFn y ++ List.ofFn r) = true}) := by
            gcongr
            exact (card_le_card hsub).trans card_biUnion_le
        _ = ∑ y : BitString Qn,
              2 ^ (Qn + 2) * #{r : BitString Pn | W (a, List.ofFn y ++ List.ofFn r) = true} := by
            rw [pow_add, mul_sum, mul_sum]
            exact sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ _y : BitString Qn, 2 ^ Pn := sum_le_sum fun y _ => hbad y
        _ = 2 ^ Qn * 2 ^ Pn := by rw [sum_const, card_univ, smul_eq_mul, BitString.card]
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (BitString Pn)))
      (fun r => ∃ y : BitString Qn, V' (a, List.ofFn r ++ List.ofFn y) = true)
    simp only [not_exists, Bool.not_eq_true, card_univ, BitString.card] at hsum
    have hcardEq : #{r : BitString Pn |
          ∀ y : BitString Qn, V' (a, List.ofFn r ++ List.ofFn y) = false} =
        #{r : Fin Pn → Bool |
          ∀ y : Fin Qn → Bool, V' (a, List.ofFn r ++ List.ofFn y) = false} :=
      congrArg card (filter_congr fun _ _ => Iff.rfl)
    change 2 * 2 ^ Pn ≤ 3 * #{r : Fin Pn → Bool |
      ∀ y : Fin Qn → Bool, V' (a, List.ofFn r ++ List.ofFn y) = false}
    omega

/-- **`PromiseNP ⊆ PromiseAM`**. -/
theorem PromiseNP_subset_PromiseAM : PromiseNP enc ⊆ PromiseAM enc :=
  PromiseNP_subset_PromiseMA.trans PromiseMA_subset_PromiseAM

/-- **`PromiseBPP ⊆ PromiseAM`**. -/
theorem PromiseBPP_subset_PromiseAM : PromiseBPP enc ⊆ PromiseAM enc :=
  PromiseBPP_subset_PromiseMA.trans PromiseMA_subset_PromiseAM

/-! ### Perfect completeness for `PromiseMA` and `PromiseAM` -/

private theorem two_mul_two_pow_le_three_mul_card_two_trials_forall {r m : ℕ} (hr : r = 1)
    (P : BitString m → Prop) [DecidablePred P] (hP : ∀ s, P s) :
    2 * 2 ^ (2 * r * m) ≤
      3 * #{x : BitString (2 * r * m) | r < #{i : Fin (2 * r) | P (BitString.block x i)}} := by
  subst hr
  rw [filter_true_of_mem fun x _ => by
    rw [filter_true_of_mem fun i _ => hP (BitString.block x i)]
    decide, card_univ, BitString.card]
  omega

private theorem two_mul_two_pow_le_three_mul_card_two_trials_not {r m : ℕ}
    (hr : r = 1) (P : BitString m → Prop) [DecidablePred P]
    (hP : 2 * #{s : BitString m | P s} ≤ 2 ^ m) :
    2 * 2 ^ (2 * r * m) ≤
      3 * #{x : BitString (2 * r * m) | ¬ r < #{i : Fin (2 * r) | P (BitString.block x i)}} := by
  subst hr
  refine BitString.two_mul_two_pow_le_of_four_mul_card_filter_not_le
    (fun x : BitString (2 * 1 * m) => ¬ 1 < #{i : Fin (2 * 1) | P (BitString.block x i)}) ?_
  simp only [not_not]
  refine (Nat.mul_le_mul_left (2 ^ (2 * 1)) (card_le_card fun x hx => ?_)).trans
    (BitString.two_pow_mul_card_filter_forall_block_le P hP)
  have hx' := (mem_filter.1 hx).2
  exact mem_filter.2 ⟨mem_univ _, fun i => filter_eq_self.1 (eq_of_subset_of_card_le
    (filter_subset (fun j => P (BitString.block x j)) univ)
    (by simp only [card_univ, Fintype.card_fin]; omega)) i (mem_univ i)⟩

/-- Two independent trials reduce the soundness error of a `PromiseMAOne` verifier from `1 / 2` to
`1 / 4 ≤ 1 / 3` while preserving perfect completeness. -/
theorem PromiseMAOne_subset_PromiseMA : PromiseMAOne enc ⊆ PromiseMA enc := by
  rintro Q ⟨q, p, V, hV, h⟩
  refine ⟨q, 2 * 1 * p, merlinArthurRepeat enc q 1 p V,
    computableInPolyTime_merlinArthurRepeat hV q 1 p, fun a => ?_⟩
  have hlen : (2 * 1 * p).eval (enc a).length =
      2 * (1 : Polynomial ℕ).eval (enc a).length * p.eval (enc a).length := by
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
  have hrep (y : Fin (q.eval (enc a).length) → Bool)
      (x : BitString (2 * (1 : Polynomial ℕ).eval (enc a).length * p.eval (enc a).length)) :
      merlinArthurRepeat enc q 1 p V (a, List.ofFn y ++ List.ofFn x) =
        decide ((1 : Polynomial ℕ).eval (enc a).length <
          #{i : Fin (2 * (1 : Polynomial ℕ).eval (enc a).length) |
            V (a, List.ofFn y ++ List.ofFn (BitString.block x i)) = true}) := by
    rw [merlinArthurRepeat, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
      repeatMajority_ofFn]
  refine ⟨fun ha => ?_, fun ha y => ?_⟩
  · obtain ⟨y, hy⟩ := (h a).1 ha
    refine ⟨y, ?_⟩
    rw [BoundedErrorAt, hlen]
    simpa only [hrep y, decide_eq_true_iff] using
      two_mul_two_pow_le_three_mul_card_two_trials_forall Polynomial.eval_one _ hy
  · rw [BoundedErrorAt, hlen]
    simpa only [hrep y, decide_eq_false_iff_not] using
      two_mul_two_pow_le_three_mul_card_two_trials_not Polynomial.eval_one _ ((h a).2 ha y)

/-- Two parallel trials reduce the soundness error of a `PromiseAMOne` verifier from `1 / 2` to
`1 / 4 ≤ 1 / 3` while preserving perfect completeness. -/
theorem PromiseAMOne_subset_PromiseAM : PromiseAMOne enc ⊆ PromiseAM enc := by
  rintro Q ⟨p, q, V, hV, h⟩
  refine ⟨2 * 1 * p, 2 * 1 * q, arthurMerlinRepeat enc 1 p q V,
    computableInPolyTime_arthurMerlinRepeat hV 1 p q, fun a => ?_⟩
  have hlen (r : Polynomial ℕ) : (2 * 1 * r).eval (enc a).length =
      2 * (1 : Polynomial ℕ).eval (enc a).length * r.eval (enc a).length := by
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
  have hex := exists_arthurMerlinRepeat_ofFn_append_ofFn_iff (enc := enc) (r := 1) (p := p) (q := q)
    (V := V) a
  rw [hlen p, hlen q]
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · rw [filter_true_of_mem fun x _ => by
        rw [hex, filter_true_of_mem fun i _ => (h a).1 ha (BitString.block x i)]
        simp,
      card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  · exact (two_mul_two_pow_le_three_mul_card_two_trials_not Polynomial.eval_one
      (fun r : BitString (p.eval (enc a).length) =>
        ∃ z : Fin (q.eval (enc a).length) → Bool, V (a, List.ofFn r ++ List.ofFn z) = true)
      ((h a).2 ha)).trans_eq (congrArg (3 * ·) (congrArg card (filter_congr fun _ _ => by
        simp only [← Bool.not_eq_true, ← not_exists, hex])))

private theorem two_mul_eval_le_two_pow_local (p : Polynomial ℕ) (n : ℕ) :
    2 * (12 * p + 1).eval n ≤ 2 ^ (12 * p + 1).eval n := by
  rw [Polynomial.eval_add, Polynomial.eval_one, pow_succ']
  exact Nat.mul_le_mul_left 2 Nat.lt_two_pow_self

/-- **Perfect completeness for `PromiseMA` via Lautemann's shift-covering lemma**: amplifying a
promise Merlin–Arthur verifier and letting Merlin include `12 p(n) + 1` shifts in his proof yields
perfect completeness with soundness error at most `1 / 2`. -/
theorem PromiseMA_subset_PromiseMAOne : PromiseMA enc ⊆ PromiseMAOne enc := by
  rintro Q ⟨q, p, V, hV, h⟩
  set e : Polynomial ℕ := 12 * p + 1
  set P : Polynomial ℕ := 12 * e * p
  set W : α × List Bool → Bool := merlinArthurRepeat enc q (6 * e) p V
  have hW : ComputableInPolyTime W (encPair enc encBits) encBool :=
    computableInPolyTime_merlinArthurRepeat hV _ _ _
  have hamp : Q.SolvesAsMerlinArthurWithErrorExponent enc e q P W := h.repeatMajority e
  refine ⟨q + e * P, P, ArthurMerlin.sigmaTwoVerifier enc q e P W,
    ArthurMerlin.computableInPolyTime_sigmaTwoVerifier hW _ _ _,
    fun a => ⟨fun ha => ?_, fun ha w => ?_⟩⟩
  · obtain ⟨y, hy⟩ := (hamp a).1 ha
    have hS : 2 ^ e.eval (enc a).length * #(univ.filter fun r : BitString (P.eval (enc a).length) =>
        W (a, List.ofFn y ++ List.ofFn r) = true)ᶜ ≤ 2 ^ P.eval (enc a).length := by
      simpa only [compl_filter, Bool.not_eq_true, ErrorExponentAt, Bool.not_true] using hy
    obtain ⟨u, hu⟩ := BitString.exists_forall_exists_add_mem_of_two_pow_mul_card_compl_le _ hS
      (show P.eval (enc a).length < e.eval (enc a).length * e.eval (enc a).length from
        ArthurMerlin.eval_lt_mul p (enc a).length)
    have hwlen : (List.ofFn y ++ List.ofFn (BitString.blocksEquiv.symm u)).length =
        (q + e * P).eval (enc a).length := by
      simp [Polynomial.eval_add, Polynomial.eval_mul]
    refine ⟨BitString.ofList _ (List.ofFn y ++ List.ofFn (BitString.blocksEquiv.symm u)),
      fun r => ?_⟩
    rw [BitString.ofFn_ofList hwlen, ArthurMerlin.sigmaTwoVerifier_append_ofFn (by simp),
      List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, BitString.ofList_ofFn,
      BitString.block_blocksEquiv_symm]
    obtain ⟨i, hi⟩ := hu r
    exact ⟨i, (mem_filter.1 hi).2⟩
  · have hw : (List.ofFn w).length =
        q.eval (enc a).length + e.eval (enc a).length * P.eval (enc a).length := by
      simp [Polynomial.eval_add, Polynomial.eval_mul]
    set y : BitString (q.eval (enc a).length) :=
      BitString.ofList _ ((List.ofFn w).take (q.eval (enc a).length))
    set u : Fin (e.eval (enc a).length) → BitString (P.eval (enc a).length) :=
      BitString.block (BitString.ofList _ ((List.ofFn w).drop (q.eval (enc a).length)))
    have hy : List.ofFn y = (List.ofFn w).take (q.eval (enc a).length) :=
      BitString.ofFn_ofList (by simp)
    set S : Finset (BitString (P.eval (enc a).length)) :=
      univ.filter fun z => W (a, List.ofFn y ++ List.ofFn z) = true
    refine (Nat.mul_le_mul_left 2 (card_le_card fun r hr => ?_)).trans
      (BitString.two_mul_card_filter_exists_add_mem_le S ((hamp a).2 ha y)
        (two_mul_eval_le_two_pow_local p _) u)
    obtain ⟨i, hi⟩ := (ArthurMerlin.sigmaTwoVerifier_append_ofFn hw r).1 (mem_filter.1 hr).2
    exact mem_filter.2 ⟨mem_univ _, i, mem_filter.2 ⟨mem_univ _, by rwa [hy]⟩⟩

/-- **`PromiseMA = PromiseMAOne`**: two-sided bounded-error promise Merlin–Arthur protocols equal
perfectly complete ones with soundness error `1 / 2`. -/
theorem PromiseMA_eq_PromiseMAOne : PromiseMA enc = PromiseMAOne enc :=
  Set.Subset.antisymm PromiseMA_subset_PromiseMAOne PromiseMAOne_subset_PromiseMA

/-- **Perfect completeness for `PromiseAM` via Lautemann's shift-covering lemma**: amplifying a
promise Arthur–Merlin verifier and letting Arthur send `12 p(n) + 1` shifts while Merlin replies
with a base random string and answers for every shift yields perfect completeness with soundness
error at most `1 / 2`. -/
theorem PromiseAM_subset_PromiseAMOne : PromiseAM enc ⊆ PromiseAMOne enc := by
  rintro Q ⟨p, q, V, hV, h⟩
  set e : Polynomial ℕ := 12 * p + 1
  set P : Polynomial ℕ := 12 * e * p
  set R : Polynomial ℕ := 12 * e * q
  set W : α × List Bool → Bool := arthurMerlinRepeat enc (6 * e) p q V
  have hW : ComputableInPolyTime W (encPair enc encBits) encBool :=
    computableInPolyTime_arthurMerlinRepeat hV _ _ _
  have hamp : Q.SolvesAsArthurMerlinWithErrorExponent enc e P R W := h.repeatMajority e
  refine ⟨e * P, P + e * R, ArthurMerlin.piTwoVerifier enc e P R W,
    ArthurMerlin.computableInPolyTime_piTwoVerifier hW _ _ _,
    fun a => ⟨fun ha u => ?_, fun ha => ?_⟩⟩
  · have hS : 2 ^ e.eval (enc a).length * #(univ.filter fun r : BitString (P.eval (enc a).length) =>
        ∃ y : BitString (R.eval (enc a).length), W (a, List.ofFn r ++ List.ofFn y) = true)ᶜ ≤
        2 ^ P.eval (enc a).length := by
      simpa only [compl_filter, not_exists, Bool.not_eq_true] using (hamp a).1 ha
    have hshifts : e.eval (enc a).length < 2 ^ e.eval (enc a).length := Nat.lt_two_pow_self
    have hulen : (List.ofFn u).length = e.eval (enc a).length * P.eval (enc a).length := by
      simp [Polynomial.eval_mul]
    obtain ⟨r, hr⟩ := BitString.exists_forall_add_notMem_of_two_pow_mul_card_le _ hS hshifts
      (BitString.block (BitString.ofList (e.eval (enc a).length * P.eval (enc a).length)
        (List.ofFn u)))
    have hY (i : Fin (e.eval (enc a).length)) : ∃ y : BitString (R.eval (enc a).length),
        W (a, List.ofFn (r + BitString.block (BitString.ofList
          (e.eval (enc a).length * P.eval (enc a).length) (List.ofFn u)) i) ++ List.ofFn y) =
          true := by
      simpa only [mem_compl, mem_filter, mem_univ, true_and, not_not] using hr i
    choose Y hY using hY
    have hvlen : (List.ofFn r ++ List.ofFn (BitString.blocksEquiv.symm Y)).length =
        (P + e * R).eval (enc a).length := by
      simp [Polynomial.eval_add, Polynomial.eval_mul]
    refine ⟨BitString.ofList _ (List.ofFn r ++ List.ofFn (BitString.blocksEquiv.symm Y)), ?_⟩
    rw [BitString.ofFn_ofList hvlen, ArthurMerlin.piTwoVerifier_append hulen,
      BitString.ofList_append_of_le (by simp), BitString.ofList_ofFn,
      List.drop_left' List.length_ofFn, BitString.ofList_ofFn, BitString.block_blocksEquiv_symm]
    exact hY
  · set K := e.eval (enc a).length
    set m := P.eval (enc a).length
    set S : Finset (BitString m) := univ.filter fun z =>
      ∃ y : BitString (R.eval (enc a).length), W (a, List.ofFn z ++ List.ofFn y) = true
    have hbij : #{u : BitString (K * m) | ∃ r : BitString m, ∀ i, r + BitString.block u i ∈ S} =
        #{u : Fin K → BitString m | ∃ r : BitString m, ∀ i, r + u i ∈ S} :=
      card_nbij' BitString.blocksEquiv BitString.blocksEquiv.symm
        (fun _ hu => by simpa using hu) (fun _ hu => by simpa using hu)
        (fun _ _ => by simp) (fun _ _ => by simp)
    rw [Polynomial.eval_mul]
    refine (Nat.mul_le_mul_left 2 (card_le_card fun u hu => ?_)).trans
      (hbij.symm ▸ BitString.two_mul_card_filter_exists_forall_add_mem_le S ((hamp a).2 ha)
        (ArthurMerlin.eval_lt_mul p _))
    obtain ⟨v, hv⟩ := (mem_filter.1 hu).2
    have hall := (ArthurMerlin.piTwoVerifier_append List.length_ofFn (List.ofFn v)).1 hv
    exact mem_filter.2 ⟨mem_univ _, BitString.ofList m (List.ofFn v),
      fun i => mem_filter.2 ⟨mem_univ _, _, by simpa only [BitString.ofList_ofFn] using hall i⟩⟩

/-- **`PromiseAM = PromiseAMOne`**: two-sided bounded-error promise Arthur–Merlin protocols equal
perfectly complete ones with soundness error `1 / 2`. -/
theorem PromiseAM_eq_PromiseAMOne : PromiseAM enc = PromiseAMOne enc :=
  Set.Subset.antisymm PromiseAM_subset_PromiseAMOne PromiseAMOne_subset_PromiseAM

/-! ### Closure of `PromiseMA` and `PromiseAM` under polynomial-time promise reductions -/

private theorem exists_truncated_verifier_append_local {encB : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTime f enc encB) (p₁ p₂ : Polynomial ℕ)
    {V : β × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encB encBits) encBool) :
    ∃ (P₁ P₂ : Polynomial ℕ) (V' : α × List Bool → Bool),
      ComputableInPolyTime V' (encPair enc encBits) encBool ∧
      (∀ a, p₁.eval (encB (f a)).length ≤ P₁.eval (enc a).length) ∧
      (∀ a, p₂.eval (encB (f a)).length ≤ P₂.eval (enc a).length) ∧
      ∀ (a : α) (u : Fin (P₁.eval (enc a).length) → Bool)
        (v : Fin (P₂.eval (enc a).length) → Bool),
        V' (a, List.ofFn u ++ List.ofFn v) =
          V (f a, (List.ofFn u).take (p₁.eval (encB (f a)).length) ++
            (List.ofFn v).take (p₂.eval (encB (f a)).length)) := by
  obtain ⟨P₁, T₁, hT₁, hP₁, hT₁e⟩ := exists_truncated_verifier hf p₁ (.snd encB encBits)
  obtain ⟨P₂, T₂, hT₂, hP₂, hT₂e⟩ := exists_truncated_verifier hf p₂ (.snd encB encBits)
  have hP₁u : ComputableInPolyTime (fun a => P₁.eval (enc a).length) enc encUnary :=
    (ComputableInPolyTime.unary_eval P₁).comp (ComputableInPolyTime.encoding_length enc)
  refine ⟨P₁, P₂, fun x => V (f x.1, T₁ x ++ T₂ (x.1, x.2.drop (P₁.eval (enc x.1).length))),
    hV.comp ((hf.comp (.fst enc encBits)).prod (.bitsAppend hT₁
      (hT₂.comp ((ComputableInPolyTime.fst enc encBits).prod
        (.bitsDropWithInput (.snd enc encBits) (hP₁u.comp (.fst enc encBits))))))),
    hP₁, hP₂, fun a u v => ?_⟩
  simp only [hT₁e, hT₂e]
  rw [List.take_append_of_le_length (by simpa using hP₁ a), List.drop_left' List.length_ofFn]

/-- **`PromiseMA` is closed under deterministic polynomial-time promise reductions.** -/
theorem PromiseProblem.PolyTimeReducible.mem_PromiseMA {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β}
    (h : PromiseProblem.PolyTimeReducible enc encB X Y) (hY : Y ∈ PromiseMA encB) :
    X ∈ PromiseMA enc := by
  obtain ⟨f, hf, hfyes, hfno⟩ := h
  obtain ⟨q, p, V, hV, hVY⟩ := hY
  obtain ⟨Q, P, V', hV', hQe, hPe, hsplit⟩ := exists_truncated_verifier_append_local hf q p hV
  refine ⟨Q, P, V', hV', fun a => ?_⟩
  dsimp only [BoundedErrorAt]
  simp only [hsplit]
  constructor
  · intro ha
    obtain ⟨y, hy⟩ := (hVY (f a)).1 (hfyes ha)
    refine ⟨BitString.ofList _ (List.ofFn y), ?_⟩
    rw [BitString.take_ofFn_ofList (hQe a)]
    exact BitString.mul_two_pow_le_mul_card_filter_take (hPe a)
      (fun w => V (f a, List.ofFn y ++ w) = true) hy
  · intro ha y
    have hy := (hVY (f a)).2 (hfno ha)
      (BitString.ofList _ ((List.ofFn y).take (q.eval (encB (f a)).length)))
    rw [BitString.ofFn_ofList (by simp [hQe a])] at hy
    exact BitString.mul_two_pow_le_mul_card_filter_take (hPe a)
      (fun w => V (f a, (List.ofFn y).take (q.eval (encB (f a)).length) ++ w) = false) hy

/-- **`PromiseAM` is closed under deterministic polynomial-time promise reductions.** -/
theorem PromiseProblem.PolyTimeReducible.mem_PromiseAM {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β}
    (h : PromiseProblem.PolyTimeReducible enc encB X Y) (hY : Y ∈ PromiseAM encB) :
    X ∈ PromiseAM enc := by
  obtain ⟨f, hf, hfyes, hfno⟩ := h
  obtain ⟨p, q, V, hV, hVY⟩ := hY
  obtain ⟨P, Q, V', hV', hPe, hQe, hsplit⟩ := exists_truncated_verifier_append_local hf p q hV
  refine ⟨P, Q, V', hV', fun a => ?_⟩
  have hex (r : Fin (P.eval (enc a).length) → Bool) :
      (∃ y : Fin (Q.eval (enc a).length) → Bool, V (f a, (List.ofFn r).take
          (p.eval (encB (f a)).length) ++ (List.ofFn y).take (q.eval (encB (f a)).length)) = true) ↔
        ∃ y : Fin (q.eval (encB (f a)).length) → Bool,
          V (f a, (List.ofFn r).take (p.eval (encB (f a)).length) ++ List.ofFn y) = true :=
    BitString.exists_take_ofFn_iff (hQe a)
      (g := fun w => V (f a, (List.ofFn r).take (p.eval (encB (f a)).length) ++ w) = true)
  have hall (r : Fin (P.eval (enc a).length) → Bool) :
      (∀ y : Fin (Q.eval (enc a).length) → Bool, V (f a, (List.ofFn r).take
          (p.eval (encB (f a)).length) ++ (List.ofFn y).take (q.eval (encB (f a)).length)) =
            false) ↔
        ∀ y : Fin (q.eval (encB (f a)).length) → Bool,
          V (f a, (List.ofFn r).take (p.eval (encB (f a)).length) ++ List.ofFn y) = false :=
    BitString.forall_take_ofFn_iff (hQe a)
      (g := fun w => V (f a, (List.ofFn r).take (p.eval (encB (f a)).length) ++ w) = false)
  simp only [hsplit, hex, hall]
  exact ⟨fun ha => BitString.mul_two_pow_le_mul_card_filter_take (hPe a)
      (fun w => ∃ y : Fin (q.eval (encB (f a)).length) → Bool, V (f a, w ++ List.ofFn y) = true)
      ((hVY (f a)).1 (hfyes ha)),
    fun ha => BitString.mul_two_pow_le_mul_card_filter_take (hPe a)
      (fun w => ∀ y : Fin (q.eval (encB (f a)).length) → Bool, V (f a, w ++ List.ofFn y) = false)
      ((hVY (f a)).2 (hfno ha))⟩

/-! ### `PromiseBPP ⊆ PromiseP` collapses `PromiseMA` to `PromiseNP` -/

/-- **Promise derandomization of `PromiseBPP` on pairs collapses `PromiseMA` to `PromiseNP`.**
Fixing a candidate proof turns Arthur's bounded-error check into a promise problem on
instance–proof pairs in `PromiseBPP`; solving that promise problem in `PromiseP` yields a
deterministic `PromiseNP` verifier. -/
theorem PromiseMA_subset_PromiseNP_of_PromiseBPP_subset_PromiseP
    (h : PromiseBPP (encPair enc encBits) ⊆ PromiseP (encPair enc encBits)) :
    PromiseMA enc ⊆ PromiseNP enc := by
  rintro Q ⟨q, p, V, hV, hMA⟩
  let arthur (w : List Bool) : α × List Bool → Bool := fun y => V (y.1, w ++ y.2)
  let Qpair : PromiseProblem (α × List Bool) :=
    { yes := {z | BoundedErrorAt enc p (arthur z.2) z.1 true}
      no := {z | BoundedErrorAt enc p (arthur z.2) z.1 false}
      disjoint := Set.disjoint_left.2 fun z htrue hfalse => by
        rw [Set.mem_ofPred_eq, boundedErrorAt_true_iff] at htrue
        rw [Set.mem_ofPred_eq, boundedErrorAt_false_iff] at hfalse
        have := Nat.one_le_two_pow (n := p.eval (enc z.1).length)
        omega }
  let V' : (α × List Bool) × List Bool → Bool := fun x =>
    V (x.1.1, x.1.2 ++ x.2.take (p.eval (enc x.1.1).length))
  have hV' : ComputableInPolyTime V' (encPair (encPair enc encBits) encBits) encBool :=
    hV.comp (ComputableInPolyTime.prod (by fun_prop)
      (ComputableInPolyTime.bitsAppend (by fun_prop)
        (ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop))))
  have htransfer (z : α × List Bool) (b : Bool) :
      BoundedErrorAt (encPair enc encBits) p V' z b ↔ BoundedErrorAt enc p (arthur z.2) z.1 b := by
    set K := p.eval (encPair enc encBits z).length
    set k := p.eval (enc z.1).length
    have hkK : k ≤ K := Polynomial.monotone_eval p (by
      simp only [encPair_apply, List.length_append, length_frame]
      omega)
    simp only [BoundedErrorAt]
    change 2 * 2 ^ K ≤ 3 * #{r : Fin K → Bool |
        V (z.1, z.2 ++ (List.ofFn r).take k) = b} ↔
      2 * 2 ^ k ≤ 3 * #{r : Fin k → Bool | V (z.1, z.2 ++ List.ofFn r) = b}
    rw [BitString.card_filter_take hkK fun u => V (z.1, z.2 ++ u) = b,
      ← Nat.sub_add_cancel hkK, pow_add, Nat.add_sub_cancel, mul_left_comm 2, mul_left_comm 3,
      mul_le_mul_iff_right₀ (Nat.two_pow_pos _)]
  obtain ⟨f, hf, hyes, hno⟩ := mem_PromiseP_iff.1 <|
    @h Qpair ⟨p, V', hV', fun z => ⟨(htransfer z true).2, (htransfer z false).2⟩⟩
  refine mem_PromiseNP_iff.2 ⟨q, f, hf, fun a ha => ?_, fun a ha w hw => ?_⟩
  · obtain ⟨y, hy⟩ := (hMA a).1 ha
    exact ⟨List.ofFn y, List.length_ofFn, hyes (a, List.ofFn y) hy⟩
  · exact hno (a, w) (BitString.ofFn_ofList hw ▸ (hMA a).2 ha (BitString.ofList _ w))

/-- **`PromiseBPP ⊆ PromiseP` on instance–witness pairs implies `PromiseMA = PromiseNP`.** -/
theorem PromiseMA_eq_PromiseNP_of_PromiseBPP_subset_PromiseP
    (h : PromiseBPP (encPair enc encBits) ⊆ PromiseP (encPair enc encBits)) :
    PromiseMA enc = PromiseNP enc :=
  (PromiseMA_subset_PromiseNP_of_PromiseBPP_subset_PromiseP h).antisymm PromiseNP_subset_PromiseMA

/-! ### Finite patching for almost-all-inputs derandomization -/

/-- Membership in a fixed finite list of encoded bit strings is computable in polynomial time. -/
private theorem computableInPolyTime_any_eq_enc (l : List (List Bool)) :
    ComputableInPolyTime (fun a : α => l.any fun w => decide (enc a = w)) enc encBool := by
  have henc : ComputableInPolyTime (fun a : α => enc a) enc encBits :=
    ComputableInPolyTime.of_eq (f := enc) (encOut := encBits) fun _ => rfl
  exact ComputableInPolyTime.anyConst l fun w _ =>
    ComputableInPolyTime.decide_eq' henc (ComputableInPolyTime.const w)

/-- Every subset of instances of encoded length strictly below `N₀` has a finite lookup table of
its encodings. -/
private theorem exists_short_yes_list (Q : PromiseProblem α) (N₀ : ℕ) :
    ∃ l : List (List Bool), ∀ a : α, (enc a).length < N₀ →
      (a ∈ Q.yes → (l.any fun w => decide (enc a = w)) = true) ∧
      (a ∈ Q.no → (l.any fun w => decide (enc a = w)) = false) := by
  classical
  have hfin_words : {w : List Bool | w.length < N₀}.Finite := by
    have hsub : {w : List Bool | w.length < N₀} ⊆ ⋃ k < N₀, {w : List Bool | w.length = k} :=
      fun w hw => Set.mem_iUnion₂.2 ⟨w.length, hw, rfl⟩
    exact ((Set.finite_lt_nat N₀).biUnion fun k _ => List.finite_length_eq Bool k).subset hsub
  have hfin : (enc '' {a ∈ Q.yes | (enc a).length < N₀}).Finite :=
    hfin_words.subset fun _ ⟨a, ⟨_, hlt⟩, hw⟩ => hw ▸ hlt
  refine ⟨hfin.toFinset.toList, fun a hlt => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · simp only [List.any_eq_true, decide_eq_true_eq, Finset.mem_toList, Set.Finite.mem_toFinset]
    exact ⟨enc a, ⟨a, ⟨ha, hlt⟩, rfl⟩, rfl⟩
  · simp only [List.any_eq_false, decide_eq_true_eq, Finset.mem_toList, Set.Finite.mem_toFinset]
    rintro _ ⟨b, ⟨hb, _⟩, rfl⟩ heq
    have : a = b := enc.injective heq
    exact Set.disjoint_left.1 Q.disjoint (this ▸ hb) ha

/-- **Finite patching for `PromiseP`**: a polynomial-time algorithm that solves `Q` on all
sufficiently long instances yields membership `Q ∈ PromiseP enc`. -/
theorem mem_PromiseP_of_eventually_solvedBy {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool)
    (hevent : ∀ᶠ n in atTop, ∀ a, (enc a).length = n →
      (a ∈ Q.yes → f a = true) ∧ (a ∈ Q.no → f a = false)) :
    Q ∈ PromiseP enc := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hevent
  obtain ⟨l, hl⟩ := exists_short_yes_list (enc := enc) Q N₀
  let f' : α → Bool := fun a =>
    if decide ((enc a).length < N₀) then l.any fun w => decide (enc a = w) else f a
  have hf' : ComputableInPolyTime f' enc encBool := by
    refine ComputableInPolyTime.ite_decide ?_ (computableInPolyTime_any_eq_enc l) hf
    exact ComputableInPolyTime.unary_lt' (ComputableInPolyTime.encoding_length enc) (.const N₀)
  refine mem_PromiseP_iff.2 ⟨f', hf', fun a ha => ?_, fun a ha => ?_⟩
  · by_cases hlt : (enc a).length < N₀
    · simpa [f', hlt] using (hl a hlt).1 ha
    · simpa [f', hlt] using (hN₀ _ (not_lt.1 hlt) a rfl).1 ha
  · by_cases hlt : (enc a).length < N₀
    · simpa [f', hlt] using (hl a hlt).2 ha
    · simpa [f', hlt] using (hN₀ _ (not_lt.1 hlt) a rfl).2 ha

/-- **Finite patching for `PromiseNP`**: a polynomial-time verifier that verifies `Q` with witness
length `q` on all sufficiently long instances yields membership `Q ∈ PromiseNP enc`. -/
theorem mem_PromiseNP_of_eventually_verified {q : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    (hevent : ∀ᶠ n in atTop, ∀ a, (enc a).length = n →
      (a ∈ Q.yes → ∃ w : List Bool, w.length = q.eval (enc a).length ∧ V (a, w) = true) ∧
      (a ∈ Q.no → ∀ w : List Bool, w.length = q.eval (enc a).length → V (a, w) = false)) :
    Q ∈ PromiseNP enc := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hevent
  obtain ⟨l, hl⟩ := exists_short_yes_list (enc := enc) Q N₀
  let V' : α × List Bool → Bool := fun x =>
    if decide ((enc x.1).length < N₀) then l.any fun w => decide (enc x.1 = w) else V x
  have hV' : ComputableInPolyTime V' (encPair enc encBits) encBool := by
    refine ComputableInPolyTime.ite_decide ?_
      ((computableInPolyTime_any_eq_enc l).comp (.fst enc encBits)) hV
    exact ComputableInPolyTime.unary_lt'
      ((ComputableInPolyTime.encoding_length enc).comp (.fst enc encBits)) (.const N₀)
  refine mem_PromiseNP_iff.2 ⟨q, V', hV', fun a ha => ?_, fun a ha w hw => ?_⟩
  · by_cases hlt : (enc a).length < N₀
    · refine ⟨List.replicate (q.eval (enc a).length) false, List.length_replicate, ?_⟩
      simpa [V', hlt] using (hl a hlt).1 ha
    · obtain ⟨w, hw, hVw⟩ := (hN₀ _ (not_lt.1 hlt) a rfl).1 ha
      exact ⟨w, hw, by simpa [V', hlt] using hVw⟩
  · by_cases hlt : (enc a).length < N₀
    · simpa [V', hlt] using (hl a hlt).2 ha
    · simpa [V', hlt] using (hN₀ _ (not_lt.1 hlt) a rfl).2 ha w hw

end PromiseArthurMerlin

/-! ## Non-black-box instance-dependent targeted PRGs and hitting-set generators -/

section TargetedGenerators

variable {α : Type} {enc : α ↪ List Bool}

/-- The instance-dependent generator `gen x` on seeds of length `seed x` `ε`-fools the verifier `V`
at instance `x` on random strings of length `p(|enc x|)`: the fraction of seeds on which `V` accepts
the generated string (truncated to `p(|enc x|)` bits) differs from the uniform acceptance fraction
by strictly less than `ε`. -/
def TargetedFoolsAt (enc : α ↪ List Bool) (gen : α → List Bool → List Bool) (seed : α → ℕ)
    (p : Polynomial ℕ) (V : α × List Bool → Bool) (ε : ℝ) (x : α) : Prop :=
  |(#{z : BitString (seed x) |
        V (x, (gen x (List.ofFn z)).take (p.eval (enc x).length)) = true} : ℝ) / 2 ^ seed x -
      (acceptCount V x (p.eval (enc x).length) : ℝ) / 2 ^ p.eval (enc x).length| < ε

/-- A **polynomial-time targeted pseudorandom generator** for `(p, V)` with error `ε` on almost all
instances: `gen` is polynomial-time in the instance and seed, `seed` is unary polynomial-time with
polynomially bounded seed space `2 ^ seed x`, and `gen x` `ε`-fools `V` at every sufficiently long
instance `x`. -/
def IsPolyTimeTargetedPRG (enc : α ↪ List Bool) (gen : α → List Bool → List Bool) (seed : α → ℕ)
    (p : Polynomial ℕ) (V : α × List Bool → Bool) (ε : ℝ) : Prop :=
  ComputableInPolyTime (fun q : α × List Bool => gen q.1 q.2) (encPair enc encBits) encBits ∧
  ComputableInPolyTime seed enc encUnary ∧
  PolyBounded (fun x => (enc x).length) (fun x => 2 ^ seed x) ∧
  ∀ᶠ n in atTop, ∀ x, (enc x).length = n → TargetedFoolsAt enc gen seed p V ε x

/-- The instance-dependent candidate list `H x` is a **`δ`-hitting set** for test `T` at instance
`x` on `m x`-bit strings: every string in `H x` has length `m x`, and whenever `T(x, ·)` accepts at
least a `δ` fraction of `m x`-bit strings, `H x` contains an accepted string. -/
def TargetedHitsAt (H : α → List (List Bool)) (m : α → ℕ) (T : α × List Bool → Bool)
    (δ : ℝ) (x : α) : Prop :=
  (∀ r ∈ H x, r.length = m x) ∧
  (δ ≤ (acceptCount T x (m x) : ℝ) / 2 ^ m x → ∃ r ∈ H x, T (x, r) = true)

/-- A **polynomial-time targeted hitting-set generator** for `(m, T)` with density threshold `δ` on
almost all instances: `H` is polynomial-time and outputs a `δ`-hitting set at every sufficiently
long instance `x`. -/
def IsPolyTimeTargetedHSG (enc : α ↪ List Bool) (H : α → List (List Bool)) (m : α → ℕ)
    (T : α × List Bool → Bool) (δ : ℝ) : Prop :=
  ComputableInPolyTime H enc (encList encBits) ∧
  ∀ᶠ n in atTop, ∀ x, (enc x).length = n → TargetedHitsAt H m T δ x

/-- Converting a targeted generator `(gen, seed)` into an explicit candidate list of `m`-bit
strings by enumerating all seeds of length `seed x` and taking the first `p(|enc x|)` bits. -/
def targetedHSGOfPRG (enc : α ↪ List Bool) (gen : α → List Bool → List Bool) (seed : α → ℕ)
    (p : Polynomial ℕ) (x : α) : List (List Bool) :=
  (BitString.enumList (seed x)).map fun z => (gen x z).take (p.eval (enc x).length)

/-- **Every polynomial-time targeted `ε`-PRG yields a polynomial-time targeted `δ`-HSG** whenever
`ε ≤ δ` and every generated string has length at least `p(|enc x|)`. -/
theorem IsPolyTimeTargetedPRG.toTargetedHSG {gen : α → List Bool → List Bool} {seed : α → ℕ}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {ε δ : ℝ}
    (hPRG : IsPolyTimeTargetedPRG enc gen seed p V ε)
    (hεδ : ε ≤ δ)
    (hlen : ∀ x z, z.length = seed x → p.eval (enc x).length ≤ (gen x z).length) :
    IsPolyTimeTargetedHSG enc (targetedHSGOfPRG enc gen seed p)
      (fun x => p.eval (enc x).length) V δ := by
  obtain ⟨hgen, hseed, hbudget, hfools⟩ := hPRG
  refine ⟨?_, ?_⟩
  · unfold targetedHSGOfPRG
    have hm : ComputableInPolyTime (fun q : α × List Bool => p.eval (enc q.1).length)
        (encPair enc encBits) encUnary :=
      (ComputableInPolyTime.unary_eval p).comp
        ((ComputableInPolyTime.encoding_length enc).comp (.fst enc encBits))
    exact ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.bitsEnumList_of_polyBounded hseed hbudget)
      (ComputableInPolyTime.bitsTakeWithInput hgen hm)
  · filter_upwards [hfools] with n hn x hx
    have hfx := hn x hx
    refine ⟨fun r hr => ?_, fun hdens => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
      rw [List.length_take, Nat.min_eq_left (hlen x z (BitString.length_of_mem_enumList hz))]
    · by_contra hno
      push Not at hno
      have hzero : #{z : BitString (seed x) |
          V (x, (gen x (List.ofFn z)).take (p.eval (enc x).length)) = true} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro z _
        have hmem : (gen x (List.ofFn z)).take (p.eval (enc x).length) ∈
            targetedHSGOfPRG enc gen seed p x :=
          List.mem_map.2 ⟨List.ofFn z, BitString.mem_enumList.2 List.length_ofFn, rfl⟩
        exact hno _ hmem
      rw [TargetedFoolsAt, hzero, Nat.cast_zero, zero_div, zero_sub, abs_neg,
        abs_of_nonneg (by positivity)] at hfx
      linarith

/-! ### Derandomizing `PromiseBPP`, `PromiseRP`, `PromiseCoRP`, `PromiseMA`, and `PromiseAM` -/

/-- **Non-black-box targeted PRG derandomization for a single promise problem**: if `V` solves `Q`
with bounded error and has a polynomial-time targeted `(1 / 6)`-PRG on almost all instances,
then `Q ∈ PromiseP enc`. -/
theorem mem_PromiseP_of_isPolyTimeTargetedPRG {Q : PromiseProblem α} {p : Polynomial ℕ}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    (hQ : Q.SolvesWithBoundedError enc p V)
    {gen : α → List Bool → List Bool} {seed : α → ℕ}
    (hPRG : IsPolyTimeTargetedPRG enc gen seed p V (1 / 6)) :
    Q ∈ PromiseP enc := by
  obtain ⟨hgen, hseed, hbudget, hfools⟩ := hPRG
  let genTrunc : α → List Bool → List Bool := fun x z => (gen x z).take (p.eval (enc x).length)
  have hgenTrunc : ComputableInPolyTime (fun q : α × List Bool => genTrunc q.1 q.2)
      (encPair enc encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput hgen
      ((ComputableInPolyTime.unary_eval p).comp
        ((ComputableInPolyTime.encoding_length enc).comp (.fst enc encBits)))
  refine mem_PromiseP_of_eventually_solvedBy
    (computableInPolyTime_seedDecider hV hgenTrunc hseed hbudget) ?_
  filter_upwards [hfools] with n hn x hx
  have hgap : |(#{z : Fin (seed x) → Bool | V (x, genTrunc x (List.ofFn z)) = true} : ℝ) /
      2 ^ seed x - acceptCount V x (p.eval (enc x).length) / 2 ^ p.eval (enc x).length| < 1 / 6 :=
    hn x hx
  refine ⟨fun hxyes => ?_, fun hxno => ?_⟩
  · exact seedDecider_eq_of_boundedError (b := true)
      (fun _ => boundedErrorAt_true_iff.1 ((hQ x).1 hxyes))
      (fun h => absurd h (by decide)) genTrunc seed hgap
  · exact seedDecider_eq_of_boundedError (b := false)
      (fun h => absurd h (by decide))
      (fun _ => boundedErrorAt_false_iff.1 ((hQ x).2 hxno)) genTrunc seed hgap

/-- **Universal polynomial-time targeted PRGs imply `PromiseBPP = PromiseP`.** -/
theorem PromiseBPP_eq_PromiseP_of_targetedPRG
    (h : ∀ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime V (encPair enc encBits) encBool →
      ∃ (gen : α → List Bool → List Bool) (seed : α → ℕ),
        IsPolyTimeTargetedPRG enc gen seed p V (1 / 6)) :
    PromiseBPP enc = PromiseP enc := by
  refine Set.Subset.antisymm ?_ PromiseP_subset_PromiseBPP
  rintro Q ⟨p, V, hV, hQ⟩
  obtain ⟨gen, seed, hPRG⟩ := h p V hV
  exact mem_PromiseP_of_isPolyTimeTargetedPRG hV hQ hPRG

/-- **Targeted hitting-set derandomization for `PromiseRP`**: a polynomial-time targeted
`(1 / 2)`-HSG for a one-sided-error verifier places `Q` in `PromiseP enc`. -/
theorem mem_PromiseP_of_isPolyTimeTargetedHSG_rp {Q : PromiseProblem α} {p : Polynomial ℕ}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    (hQ : Q.SolvesWithOneSidedError enc p V)
    {H : α → List (List Bool)}
    (hH : IsPolyTimeTargetedHSG enc H (fun x => p.eval (enc x).length) V (1 / 2)) :
    Q ∈ PromiseP enc := by
  obtain ⟨hHpoly, hHhits⟩ := hH
  let dec : α → Bool := fun x => (H x).any fun r => V (x, r)
  have hdec : ComputableInPolyTime dec enc encBool :=
    ComputableInPolyTime.anyWithInput hHpoly hV
  refine mem_PromiseP_of_eventually_solvedBy hdec ?_
  filter_upwards [hHhits] with n hn x hx
  obtain ⟨hlen, hhit⟩ := hn x hx
  refine ⟨fun hxyes => ?_, fun hxno => ?_⟩
  · have hhalf : (1 / 2 : ℝ) ≤ (acceptCount V x (p.eval (enc x).length) : ℝ) /
        2 ^ p.eval (enc x).length := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm _ (2 : ℝ)]
      exact_mod_cast (hQ x).1 hxyes
    obtain ⟨r, hr, hVr⟩ := hhit hhalf
    exact List.any_eq_true.2 ⟨r, hr, hVr⟩
  · refine List.any_eq_false.2 fun r hr => ?_
    have hrlen := hlen r hr
    have hno := (hQ x).2 hxno (BitString.ofList _ r)
    rw [BitString.ofFn_ofList hrlen] at hno
    simp [hno]

/-- **Targeted hitting-set derandomization for `PromiseCoRP`**: a polynomial-time targeted
`(1 / 2)`-HSG for the rejecting test `!V` of a `PromiseCoRP` verifier places `Q` in `PromiseP`. -/
theorem mem_PromiseP_of_isPolyTimeTargetedHSG_coRP {Q : PromiseProblem α} {p : Polynomial ℕ}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    (hyes : ∀ a ∈ Q.yes, ∀ r : Fin (p.eval (enc a).length) → Bool, V (a, List.ofFn r) = true)
    (hno : ∀ a ∈ Q.no, 2 ^ p.eval (enc a).length ≤
      2 * (univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
        V (a, List.ofFn r) = false).card)
    {H : α → List (List Bool)}
    (hH : IsPolyTimeTargetedHSG enc H (fun x => p.eval (enc x).length) (fun z => !V z) (1 / 2)) :
    Q ∈ PromiseP enc := by
  have hQcompl : Qᶜ.SolvesWithOneSidedError enc p (fun z => !V z) := fun a =>
    ⟨fun ha => by simpa [acceptCount] using hno a ha,
     fun ha r => by simp [hyes a ha r]⟩
  have hPcompl : Qᶜ ∈ PromiseP enc :=
    mem_PromiseP_of_isPolyTimeTargetedHSG_rp (ComputableInPolyTime.bool_not.comp hV) hQcompl hH
  obtain ⟨f, hf, hfyes, hfno⟩ := mem_PromiseP_iff.1 hPcompl
  exact mem_PromiseP_iff.2 ⟨fun a => !f a, ComputableInPolyTime.bool_not.comp hf,
    fun a ha => by simp [hfno a ha], fun a ha => by simp [hfyes a ha]⟩

/-- **Direct targeted hitting-set derandomization for `PromiseMAOne`**: a polynomial-time targeted
`(1 / 2)`-HSG for the rejecting test on instance–proof pairs derandomizes a perfectly complete
Merlin–Arthur verifier directly into `PromiseNP`. -/
theorem mem_PromiseNP_of_isPolyTimeTargetedHSG_maOne {Q : PromiseProblem α} {q p : Polynomial ℕ}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    (hQ : Q.SolvesAsMerlinArthurOne enc q p V)
    {H : α × List Bool → List (List Bool)}
    (hH : IsPolyTimeTargetedHSG (encPair enc encBits) H
      (fun z => p.eval (enc z.1).length) (fun z => !V (z.1.1, z.1.2 ++ z.2)) (1 / 2)) :
    Q ∈ PromiseNP enc := by
  obtain ⟨hHpoly, hHhits⟩ := hH
  let detV : α × List Bool → Bool := fun z => (H z).all fun r => V (z.1, z.2 ++ r)
  have hdetV : ComputableInPolyTime detV (encPair enc encBits) encBool :=
    ComputableInPolyTime.allWithInput hHpoly <|
      hV.comp (((ComputableInPolyTime.fst enc encBits).comp (.fst _ _)).prod
        (ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.snd enc encBits).comp (.fst _ _))
          (.snd _ _)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hHhits
  refine mem_PromiseNP_of_eventually_verified (q := q) hdetV
    (eventually_atTop.2 ⟨N₀, fun n hn a ha => ?_⟩)
  refine ⟨fun hayes => ?_, fun hano w hw => ?_⟩
  · obtain ⟨y, hy⟩ := (hQ a).1 hayes
    refine ⟨List.ofFn y, List.length_ofFn, ?_⟩
    have hlenPair : N₀ ≤ (encPair enc encBits (a, List.ofFn y)).length := by
      simp only [encPair_apply, List.length_append, length_frame]; omega
    obtain ⟨hrlen, -⟩ := hN₀ _ hlenPair (a, List.ofFn y) rfl
    refine List.all_eq_true.2 fun r hr => ?_
    have hspec := hy (BitString.ofList _ r)
    rwa [BitString.ofFn_ofList (hrlen r hr)] at hspec
  · have hlenPair : N₀ ≤ (encPair enc encBits (a, w)).length := by
      simp only [encPair_apply, List.length_append, length_frame]; omega
    obtain ⟨-, hhit⟩ := hN₀ _ hlenPair (a, w) rfl
    have hsound := (hQ a).2 hano (BitString.ofList _ w)
    rw [BitString.ofFn_ofList hw] at hsound
    have hsum := card_filter_add_card_filter_not
      (s := (univ : Finset (BitString (p.eval (enc a).length))))
      (fun r => V (a, w ++ List.ofFn r) = true)
    simp only [Bool.not_eq_true, card_univ, BitString.card] at hsum
    have hrej : 2 ^ p.eval (enc a).length ≤
        2 * acceptCount (fun z : (α × List Bool) × List Bool => !V (z.1.1, z.1.2 ++ z.2))
          (a, w) (p.eval (enc a).length) := by
      have hcardEq : #{r : BitString (p.eval (enc a).length) | V (a, w ++ List.ofFn r) = false} =
          acceptCount (fun z : (α × List Bool) × List Bool => !V (z.1.1, z.1.2 ++ z.2))
            (a, w) (p.eval (enc a).length) := by
        rw [acceptCount]
        exact congrArg card (filter_congr fun r _ => by simp)
      have hcardTrue : #{r : Fin (p.eval (enc a).length) → Bool | V (a, w ++ List.ofFn r) = true} =
          #{r : BitString (p.eval (enc a).length) | V (a, w ++ List.ofFn r) = true} := rfl
      omega
    have hhalf : (1 / 2 : ℝ) ≤
        (acceptCount (fun z : (α × List Bool) × List Bool => !V (z.1.1, z.1.2 ++ z.2))
          (a, w) (p.eval (enc a).length) : ℝ) / 2 ^ p.eval (enc a).length := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm _ (2 : ℝ)]
      exact_mod_cast hrej
    obtain ⟨r, hr, hVr⟩ := hhit hhalf
    exact List.all_eq_false.2 ⟨r, hr, by simpa using hVr⟩

/-- **Universal polynomial-time targeted hitting-set generators on instance–witness pairs collapse
`PromiseMA` to `PromiseNP`** directly through Lautemann perfect completeness (`PromiseMA =
PromiseMAOne`), without requiring two-sided pseudorandomness. -/
theorem PromiseMA_eq_PromiseNP_of_targetedHSG
    (h : ∀ (m : α × List Bool → ℕ) (T : (α × List Bool) × List Bool → Bool),
      ComputableInPolyTime m (encPair enc encBits) encUnary →
      ComputableInPolyTime T (encPair (encPair enc encBits) encBits) encBool →
      ∃ H : α × List Bool → List (List Bool),
        IsPolyTimeTargetedHSG (encPair enc encBits) H m T (1 / 2)) :
    PromiseMA enc = PromiseNP enc := by
  refine Set.Subset.antisymm ?_ PromiseNP_subset_PromiseMA
  rw [PromiseMA_eq_PromiseMAOne]
  rintro Q ⟨q, p, V, hV, hQ⟩
  have hm : ComputableInPolyTime (fun z : α × List Bool => p.eval (enc z.1).length)
      (encPair enc encBits) encUnary :=
    (ComputableInPolyTime.unary_eval p).comp
      ((ComputableInPolyTime.encoding_length enc).comp (.fst enc encBits))
  have hT : ComputableInPolyTime
      (fun z : (α × List Bool) × List Bool => !V (z.1.1, z.1.2 ++ z.2))
      (encPair (encPair enc encBits) encBits) encBool :=
    ComputableInPolyTime.bool_not.comp <|
      hV.comp (((ComputableInPolyTime.fst enc encBits).comp (.fst _ _)).prod
        (ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.snd enc encBits).comp (.fst _ _))
          (.snd _ _)))
  obtain ⟨H, hH⟩ := h _ _ hm hT
  exact mem_PromiseNP_of_isPolyTimeTargetedHSG_maOne hV hQ hH

/-- **Two-stage Lautemann targeted hitting-set derandomization for `PromiseBPP`**: if every
polynomial-time test on `α × List Bool` and every polynomial-time test on `α` has a
polynomial-time targeted `(1 / 2)`-HSG on almost all instances, then **`PromiseBPP enc =
PromiseP enc`**.

Stage 1 amplifies a `PromiseBPP` verifier to error `2 ^ (-(12 p + 1))` and replaces the universal
quantifier over random strings in Lautemann's shift-covering characterization by a targeted
`(1 / 2)`-HSG `H₂` on `(x, u)` pairs, producing a one-sided-error (`PromiseRP`-like) test on
shift tuples `u` for all sufficiently long `x`. Stage 2 applies a second targeted `(1 / 2)`-HSG
`H₁` on `x` to hit a covering shift tuple `u`, followed by finite patching of short inputs. -/
theorem PromiseBPP_eq_PromiseP_of_targetedHSG
    (hPair : ∀ (m : α × List Bool → ℕ) (T : (α × List Bool) × List Bool → Bool),
      ComputableInPolyTime m (encPair enc encBits) encUnary →
      ComputableInPolyTime T (encPair (encPair enc encBits) encBits) encBool →
      ∃ H : α × List Bool → List (List Bool),
        IsPolyTimeTargetedHSG (encPair enc encBits) H m T (1 / 2))
    (hSingle : ∀ (m : α → ℕ) (T : α × List Bool → Bool),
      ComputableInPolyTime m enc encUnary →
      ComputableInPolyTime T (encPair enc encBits) encBool →
      ∃ H : α → List (List Bool),
        IsPolyTimeTargetedHSG enc H m T (1 / 2)) :
    PromiseBPP enc = PromiseP enc := by
  refine Set.Subset.antisymm ?_ PromiseP_subset_PromiseBPP
  rintro Q ⟨p, V, hV, hQ⟩
  set e : Polynomial ℕ := 12 * p + 1
  set P : Polynomial ℕ := 12 * e * p
  set W : α × List Bool → Bool := repeatMajority enc (6 * e) p V
  have hW : ComputableInPolyTime W (encPair enc encBits) encBool :=
    computableInPolyTime_repeatMajority hV _ _
  have hamp : Q.SolvesWithErrorExponent enc e P W := hQ.repeatMajority e
  -- Shift-union test: accepts `(x, u)` and `r` when some shift `u_i` moves `r` into `W(x, ·)`.
  let shiftUnion : (α × List Bool) × List Bool → Bool := fun z =>
    let K := e.eval (enc z.1.1).length
    let m := P.eval (enc z.1.1).length
    (List.range K).any fun i =>
      W (z.1.1, List.zipWith Bool.xor z.2 (BitString.listRow m i z.1.2))
  have hShiftUnion : ComputableInPolyTime shiftUnion (encPair (encPair enc encBits) encBits)
      encBool := by
    unfold shiftUnion
    have hK : ComputableInPolyTime (fun z : (α × List Bool) × List Bool =>
        e.eval (enc z.1.1).length) (encPair (encPair enc encBits) encBits) encUnary :=
      (ComputableInPolyTime.unary_eval e).comp
        ((ComputableInPolyTime.encoding_length enc).comp
          ((ComputableInPolyTime.fst enc encBits).comp (.fst _ _)))
    have hm : ComputableInPolyTime (fun q : ((α × List Bool) × List Bool) × ℕ =>
        P.eval (enc q.1.1.1).length)
        (encPair (encPair (encPair enc encBits) encBits) encUnary) encUnary :=
      (ComputableInPolyTime.unary_eval P).comp
        ((ComputableInPolyTime.encoding_length enc).comp
          ((ComputableInPolyTime.fst enc encBits).comp
            ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))
    refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.unary_range' hK) ?_
    refine hW.comp (((ComputableInPolyTime.fst enc encBits).comp
      ((ComputableInPolyTime.fst _ _).comp (.fst _ _))).prod ?_)
    exact ComputableInPolyTime.bitsZipWithInput Bool.xor
      ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
      (ComputableInPolyTime.bitsRowWithInput hm (.snd _ _)
        ((ComputableInPolyTime.snd enc encBits).comp
          ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))
  have hmPair : ComputableInPolyTime (fun z : α × List Bool => P.eval (enc z.1).length)
      (encPair enc encBits) encUnary :=
    (ComputableInPolyTime.unary_eval P).comp
      ((ComputableInPolyTime.encoding_length enc).comp (.fst enc encBits))
  -- Stage 1: targeted `(1 / 2)`-HSG `H₂` for the complement of `shiftUnion`.
  obtain ⟨H₂, hH₂poly, hH₂hits⟩ := hPair _ (fun z => !shiftUnion z) hmPair
    (ComputableInPolyTime.bool_not.comp hShiftUnion)
  -- One-sided test on `(x, u)`: check `shiftUnion ((x, u), r)` for every `r ∈ H₂ (x, u)`.
  let Atest : α × List Bool → Bool := fun z => (H₂ z).all fun r => shiftUnion (z, r)
  have hAtest : ComputableInPolyTime Atest (encPair enc encBits) encBool :=
    ComputableInPolyTime.allWithInput hH₂poly hShiftUnion
  -- Stage 2: targeted `(1 / 2)`-HSG `H₁` for `Atest` on shift tuples `u` of length `e(|x|)*P(|x|)`.
  have hmSingle : ComputableInPolyTime (fun x : α => (e * P).eval (enc x).length) enc encUnary :=
    (ComputableInPolyTime.unary_eval (e * P)).comp (ComputableInPolyTime.encoding_length enc)
  obtain ⟨H₁, hH₁poly, hH₁hits⟩ := hSingle _ Atest hmSingle hAtest
  -- Final deterministic decider: accept iff some shift tuple `u ∈ H₁ x` passes `Atest`.
  let dec : α → Bool := fun x => (H₁ x).any fun u => Atest (x, u)
  have hdec : ComputableInPolyTime dec enc encBool :=
    ComputableInPolyTime.anyWithInput hH₁poly hAtest
  -- Helper identity evaluating `shiftUnion` on `u : BitString (K * m)` and `r : BitString m`.
  have hshiftEval (x : α) (u : BitString ((e * P).eval (enc x).length))
      (r : BitString (P.eval (enc x).length)) :
      shiftUnion ((x, List.ofFn u), List.ofFn r) = true ↔
        ∃ i : Fin (e.eval (enc x).length),
          W (x, List.ofFn (r + BitString.block
            (BitString.ofList (e.eval (enc x).length * P.eval (enc x).length) (List.ofFn u)) i)) =
            true := by
    set K := e.eval (enc x).length
    set m := P.eval (enc x).length
    have huLen : (List.ofFn u).length = K * m := by
      simp [K, m, Polynomial.eval_mul]
    simp only [shiftUnion, List.any_eq_true, List.mem_range, Fin.exists_iff]
    refine exists_congr fun i => exists_prop.symm.trans (exists_congr fun hi => ?_)
    rw [BitString.listRow_eq_ofFn (count := K) m ⟨i, hi⟩, ← BitString.ofFn_add]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hH₁hits
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hH₂hits
  refine mem_PromiseP_of_eventually_solvedBy hdec
    (eventually_atTop.2 ⟨max N₁ N₂, fun n hn x hx => ?_⟩)
  have hN₁x : N₁ ≤ (enc x).length := (le_max_left N₁ N₂).trans (hx ▸ hn)
  have hN₂x : N₂ ≤ (enc x).length := (le_max_right N₁ N₂).trans (hx ▸ hn)
  obtain ⟨hH₁len, hH₁hit⟩ := hN₁ (enc x).length hN₁x x rfl
  set K := e.eval (enc x).length
  set m := P.eval (enc x).length
  have hKM : (e * P).eval (enc x).length = K * m := Polynomial.eval_mul
  refine ⟨fun hxyes => ?_, fun hxno => ?_⟩
  · -- Yes-case: at least half of shift tuples `u` cover `{0,1}^m`, hence satisfy `Atest`.
    set Sbad : Finset (BitString m) := univ.filter fun r => W (x, List.ofFn r) = false
    have hSbad : 2 ^ K * #Sbad ≤ 2 ^ m := by
      simpa only [ErrorExponentAt, Bool.not_true, Sbad, K, m] using (hamp x).1 hxyes
    have hhalfBad : 2 * #{u : Fin K → BitString m | ∃ r : BitString m, ∀ i, r + u i ∈ Sbad} ≤
        2 ^ (K * m) :=
      BitString.two_mul_card_filter_exists_forall_add_mem_le Sbad hSbad
        (show m < K * K from ArthurMerlin.eval_lt_mul p (enc x).length)
    have hbij : #{u : BitString (K * m) | ∃ r : BitString m, ∀ i, r + BitString.block u i ∈ Sbad} =
        #{u : Fin K → BitString m | ∃ r : BitString m, ∀ i, r + u i ∈ Sbad} :=
      card_nbij' BitString.blocksEquiv BitString.blocksEquiv.symm
        (fun _ hu => by simpa using hu) (fun _ hu => by simpa using hu)
        (fun _ _ => by simp) (fun _ _ => by simp)
    have hcovCount : 2 ^ (K * m) ≤
        2 * #{u : BitString (K * m) |
          ∀ r : BitString m, ∃ i, W (x, List.ofFn (r + BitString.block u i)) = true} := by
      have hsum := card_filter_add_card_filter_not (s := (univ : Finset (BitString (K * m))))
        (fun u => ∃ r : BitString m, ∀ i, r + BitString.block u i ∈ Sbad)
      simp only [not_exists, not_forall, mem_filter, mem_univ, true_and, Bool.not_eq_false, Sbad,
        card_univ, BitString.card] at hsum
      have hbadEq : #{u : BitString (K * m) |
            ∃ r : BitString m, ∀ i, W (x, List.ofFn (r + BitString.block u i)) = false} =
          #{u : BitString (K * m) | ∃ r : BitString m, ∀ i, r + BitString.block u i ∈ Sbad} := by
        refine congrArg card (filter_congr fun _ _ => ?_)
        simp [Sbad]
      omega
    have hcovImp : ∀ u : BitString ((e * P).eval (enc x).length),
        (∀ r : BitString m, ∃ i : Fin K,
          W (x, List.ofFn (r + BitString.block
            (BitString.ofList (K * m) (List.ofFn u)) i)) = true) →
        Atest (x, List.ofFn u) = true := by
      intro u hu
      have hlenPair : N₂ ≤ (encPair enc encBits (x, List.ofFn u)).length := by
        simp only [encPair_apply, List.length_append, length_frame]; omega
      obtain ⟨hrlen, -⟩ := hN₂ _ hlenPair (x, List.ofFn u) rfl
      refine List.all_eq_true.2 fun r hr => ?_
      have hr' := (hshiftEval x u (BitString.ofList m r)).2 (hu (BitString.ofList m r))
      rwa [BitString.ofFn_ofList (hrlen r hr)] at hr'
    have hAcount : 2 ^ ((e * P).eval (enc x).length) ≤
        2 * acceptCount Atest x ((e * P).eval (enc x).length) := by
      have hle : #{u : BitString (K * m) |
            ∀ r : BitString m, ∃ i, W (x, List.ofFn (r + BitString.block u i)) = true} ≤
          acceptCount Atest x ((e * P).eval (enc x).length) := by
        rw [acceptCount]
        refine card_le_card_of_injOn (fun u => u ∘ Fin.cast hKM) ?_ ?_
        · intro u hu
          refine mem_filter.2 ⟨mem_univ _, hcovImp _ fun r => ?_⟩
          have hof : BitString.ofList (K * m) (List.ofFn (u ∘ Fin.cast hKM)) = u := by
            funext j
            rw [BitString.ofList, List.getD_eq_getElem _ _ (by simp [hKM]), List.getElem_ofFn]
            simp
          rw [hof]
          exact (mem_filter.1 hu).2 r
        · intro u₁ _ u₂ _ hEq
          funext j
          have := congrFun hEq (Fin.cast hKM.symm j)
          simpa using this
      calc 2 ^ ((e * P).eval (enc x).length) = 2 ^ (K * m) := by rw [hKM]
        _ ≤ 2 * #{u : BitString (K * m) |
              ∀ r : BitString m, ∃ i, W (x, List.ofFn (r + BitString.block u i)) = true} :=
            hcovCount
        _ ≤ 2 * acceptCount Atest x ((e * P).eval (enc x).length) := Nat.mul_le_mul_left 2 hle
    have hhalf : (1 / 2 : ℝ) ≤ (acceptCount Atest x ((e * P).eval (enc x).length) : ℝ) /
        2 ^ (e * P).eval (enc x).length := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm _ (2 : ℝ)]
      exact_mod_cast hAcount
    obtain ⟨u, hu, hAu⟩ := hH₁hit hhalf
    exact List.any_eq_true.2 ⟨u, hu, hAu⟩
  · -- No-case: for every `u ∈ H₁ x`, `H₂ (x, u)` hits an uncovered `r`, so `Atest (x, u) = false`.
    refine List.any_eq_false.2 fun u hu => ?_
    have huLen : u.length = (e * P).eval (enc x).length := hH₁len u hu
    have hlenPair : N₂ ≤ (encPair enc encBits (x, u)).length := by
      simp only [encPair_apply, List.length_append, length_frame]; omega
    obtain ⟨-, hH₂hit⟩ := hN₂ _ hlenPair (x, u) rfl
    set Sgood : Finset (BitString m) := univ.filter fun r => W (x, List.ofFn r) = true
    have hSgood : 2 ^ K * #Sgood ≤ 2 ^ m := by
      simpa only [ErrorExponentAt, Bool.not_false, Sgood, K, m] using (hamp x).2 hxno
    set uBlocks : Fin K → BitString m :=
      BitString.block (BitString.ofList (K * m) u)
    have hhalfHit := BitString.two_mul_card_filter_exists_add_mem_le Sgood hSgood
      (two_mul_eval_le_two_pow_local p _) uBlocks
    have hnotCount : 2 ^ m ≤
        2 * acceptCount (fun z : (α × List Bool) × List Bool => !shiftUnion z) (x, u) m := by
      have hsum := card_filter_add_card_filter_not (s := (univ : Finset (BitString m)))
        (fun r => ∃ i : Fin K, r + uBlocks i ∈ Sgood)
      simp only [card_univ, BitString.card] at hsum
      have hcardEq : #{r : BitString m | ¬ ∃ i : Fin K, r + uBlocks i ∈ Sgood} =
          acceptCount (fun z : (α × List Bool) × List Bool => !shiftUnion z) (x, u) m := by
        rw [acceptCount]
        refine congrArg card (filter_congr fun r _ => ?_)
        have huFn : List.ofFn (BitString.ofList ((e * P).eval (enc x).length) u) = u :=
          BitString.ofFn_ofList huLen
        have hs : shiftUnion ((x, u), List.ofFn r) = true ↔
            ∃ i : Fin K, W (x, List.ofFn (r + uBlocks i)) = true := by
          simpa only [huFn, uBlocks, K, m] using
            hshiftEval x (BitString.ofList ((e * P).eval (enc x).length) u) r
        simp only [Bool.not_eq_true', Bool.eq_false_iff, Sgood, mem_filter, mem_univ, true_and]
        exact not_congr hs.symm
      have hcardHit : #{r : BitString m | ∃ i : Fin K, r + uBlocks i ∈ Sgood} +
          acceptCount (fun z : (α × List Bool) × List Bool => !shiftUnion z) (x, u) m = 2 ^ m :=
        hcardEq ▸ hsum
      have hhalfHit' : 2 * #{r : BitString m | ∃ i : Fin K, r + uBlocks i ∈ Sgood} ≤ 2 ^ m := by
        convert hhalfHit using 2
      omega
    have hhalf : (1 / 2 : ℝ) ≤
        (acceptCount (fun z : (α × List Bool) × List Bool => !shiftUnion z) (x, u) m : ℝ) /
          2 ^ m := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm _ (2 : ℝ)]
      exact_mod_cast hnotCount
    obtain ⟨r, hr, hrej⟩ := hH₂hit hhalf
    have hfalse : Atest (x, u) = false := List.all_eq_false.2 ⟨r, hr, by simpa using hrej⟩
    simp [hfalse]

/-- **Targeted hitting-set derandomization for `PromiseAMOne`**: if the co-nondeterministic
rejecting slice `!arthurMerlinSlice enc q V` has a polynomial-time targeted `(1 / 2)`-HSG `H`,
then `Q ∈ PromiseNP enc`. Merlin sends a concatenated tuple of replies, one for each string in
`H x`, and the deterministic verifier checks all of them. -/
theorem mem_PromiseNP_of_isPolyTimeTargetedHSG_amOne {Q : PromiseProblem α} {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    (hQ : Q.SolvesAsArthurMerlinOne enc p q V)
    {H : α → List (List Bool)}
    (hH : IsPolyTimeTargetedHSG enc H (fun x => p.eval (enc x).length)
      (fun z => !arthurMerlinSlice enc q V z) (1 / 2)) :
    Q ∈ PromiseNP enc := by
  obtain ⟨hHpoly, hHhits⟩ := hH
  have hHlen : ComputableInPolyTime (fun x => (H x).length) enc encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hHpoly
  obtain ⟨c, d, hcd⟩ := hHlen.polyBounded.exists_le
  set Bpoly : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hB : ∀ x, (H x).length ≤ Bpoly.eval (enc x).length := fun x => by
    simpa [Bpoly] using hcd x
  -- Deterministic verifier checking that the `i`-th `q(|x|)`-bit block of `w` is an accepted reply
  -- to the `i`-th random string in `H x`, for every `i < (H x).length`.
  let detV : α × List Bool → Bool := fun z =>
    (List.range (H z.1).length).all fun i =>
      V (z.1, (H z.1).getD i [] ++ BitString.listRow (q.eval (enc z.1).length) i z.2)
  have hdetV : ComputableInPolyTime detV (encPair enc encBits) encBool := by
    unfold detV
    have hHlenPair : ComputableInPolyTime (fun z : α × List Bool => (H z.1).length)
        (encPair enc encBits) encUnary :=
      hHlen.comp (.fst enc encBits)
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hHlenPair) ?_
    refine hV.comp (((ComputableInPolyTime.fst enc encBits).comp (.fst _ _)).prod ?_)
    have hq : ComputableInPolyTime (fun z : (α × List Bool) × ℕ => q.eval (enc z.1.1).length)
        (encPair (encPair enc encBits) encUnary) encUnary :=
      (ComputableInPolyTime.unary_eval q).comp
        ((ComputableInPolyTime.encoding_length enc).comp
          ((ComputableInPolyTime.fst enc encBits).comp (.fst _ _)))
    exact ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.listGetDWithInput
        (hHpoly.comp ((ComputableInPolyTime.fst enc encBits).comp (.fst _ _))) (.snd _ _) [])
      (ComputableInPolyTime.bitsRowWithInput hq (.snd _ _)
        ((ComputableInPolyTime.snd enc encBits).comp (.fst _ _)))
  refine mem_PromiseNP_of_eventually_verified (q := Bpoly * q) hdetV ?_
  filter_upwards [hHhits] with n hn x hx
  obtain ⟨hrlen, hhit⟩ := hn x hx
  set K := Bpoly.eval (enc x).length
  set L := q.eval (enc x).length
  have hHL : (H x).length ≤ K := hB x
  refine ⟨fun hxyes => ?_, fun hxno w hw => ?_⟩
  · -- Yes-case: for every `i < (H x).length`, choose a valid reply `y i` and pack all `K` blocks.
    classical
    have hexReply (i : Fin K) : ∃ y : BitString L,
        ∀ hi : (i : ℕ) < (H x).length, V (x, (H x)[i.val]'hi ++ List.ofFn y) = true := by
      by_cases hi : (i : ℕ) < (H x).length
      · have hlen_i : ((H x)[i.val]'hi).length = p.eval (enc x).length :=
          hrlen _ (List.getElem_mem hi)
        obtain ⟨y, hy⟩ := (hQ x).1 hxyes (BitString.ofList _ ((H x)[i.val]'hi))
        rw [BitString.ofFn_ofList hlen_i] at hy
        exact ⟨y, fun _ => hy⟩
      · exact ⟨fun _ => false, fun h => absurd h hi⟩
    choose Y hY using hexReply
    refine ⟨List.ofFn (BitString.blocksEquiv.symm Y), by simp [K, L, Polynomial.eval_mul], ?_⟩
    refine List.all_eq_true.2 fun i hi => ?_
    have hi' : i < (H x).length := List.mem_range.1 hi
    have hiK : i < K := hi'.trans_le hHL
    rw [List.getD_eq_getElem _ _ hi',
      BitString.listRow_eq_ofFn (count := K) L ⟨i, hiK⟩,
      BitString.ofList_ofFn, BitString.block_blocksEquiv_symm]
    exact hY ⟨i, hiK⟩ hi'
  · -- No-case: `H x` hits a string `r` having no valid reply, so some index fails.
    have hsum := card_filter_add_card_filter_not
      (s := (univ : Finset (BitString (p.eval (enc x).length))))
      (fun r => ∃ y : BitString L, V (x, List.ofFn r ++ List.ofFn y) = true)
    simp only [not_exists, Bool.not_eq_true, card_univ, BitString.card] at hsum
    have hrej : 2 ^ p.eval (enc x).length ≤
        2 * acceptCount (fun z => !arthurMerlinSlice enc q V z) x (p.eval (enc x).length) := by
      have hcard : #{r : BitString (p.eval (enc x).length) |
            ∀ y : BitString L, V (x, List.ofFn r ++ List.ofFn y) = false} =
          acceptCount (fun z => !arthurMerlinSlice enc q V z) x (p.eval (enc x).length) := by
        rw [acceptCount]
        refine congrArg card (filter_congr fun r _ => ?_)
        simp only [arthurMerlinSlice, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
          Bool.not_eq_true, L]
      have hno : 2 * #{r : BitString (p.eval (enc x).length) |
          ∃ y : BitString L, V (x, List.ofFn r ++ List.ofFn y) = true} ≤
          2 ^ p.eval (enc x).length :=
        (hQ x).2 hxno
      omega
    have hhalf : (1 / 2 : ℝ) ≤
        (acceptCount (fun z => !arthurMerlinSlice enc q V z) x (p.eval (enc x).length) : ℝ) /
          2 ^ p.eval (enc x).length := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm _ (2 : ℝ)]
      exact_mod_cast hrej
    obtain ⟨r, hr, hrej_r⟩ := hhit hhalf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
    refine List.all_eq_false.2 ⟨i, List.mem_range.2 hi, ?_⟩
    rw [List.getD_eq_getElem _ _ hi]
    have hnoY : ∀ y : BitString L, V (x, (H x)[i] ++ List.ofFn y) = false := by
      simpa only [arthurMerlinSlice, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
        Bool.not_eq_true, L] using hrej_r
    have hiK : i < K := hi.trans_le hHL
    have hrowLen : (BitString.listRow L i w).length = L := by
      rw [BitString.listRow_eq_ofFn (count := K) L ⟨i, hiK⟩, List.length_ofFn]
    have hfalse := hnoY (BitString.ofList L (BitString.listRow L i w))
    rw [BitString.ofFn_ofList hrowLen] at hfalse
    exact Bool.eq_false_iff.1 hfalse

/-- **Universal polynomial-time targeted hitting-set generators against co-nondeterministic
(`arthurMerlinSlice`) tests collapse `PromiseAM` to `PromiseNP`** via Lautemann perfect
completeness (`PromiseAM = PromiseAMOne`). -/
theorem PromiseAM_eq_PromiseNP_of_nondetTargetedHSG
    (h : ∀ (p q : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime V (encPair enc encBits) encBool →
      ∃ H : α → List (List Bool),
        IsPolyTimeTargetedHSG enc H (fun x => p.eval (enc x).length)
          (fun z => !arthurMerlinSlice enc q V z) (1 / 2)) :
    PromiseAM enc = PromiseNP enc := by
  refine Set.Subset.antisymm ?_ PromiseNP_subset_PromiseAM
  rw [PromiseAM_eq_PromiseAMOne]
  rintro Q ⟨p, q, V, hV, hQ⟩
  obtain ⟨H, hH⟩ := h p q V hV
  exact mem_PromiseNP_of_isPolyTimeTargetedHSG_amOne hV hQ hH

end TargetedGenerators

/-! ## Fast batch-computable hard sequences and targeted Nisan–Wigderson derandomization -/

section BatchComputableNW

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto.PRG.NisanWigderson
open Cslib.HardnessEncoding Cslib.BinaryField Cslib.AffineDisperser

variable {α : Type} {enc : α ↪ List Bool}

/-- Computing `2 ^ f x` in unary is polynomial-time whenever `f` is unary polynomial-time and
`2 ^ f x` is polynomially bounded in the input length. -/
private theorem computableInPolyTime_two_pow_unary {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encUnary)
    (hbudget : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ f x) :
    ComputableInPolyTime (fun x => 2 ^ f x) encIn encUnary := by
  obtain ⟨c, d, hcd⟩ := hbudget.exists_le
  have hbound : ComputableInPolyTime (fun x => c * ((encIn x).length + 1) ^ d) encIn encUnary := by
    have hlen := ComputableInPolyTime.encoding_length encIn
    fun_prop
  exact ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_two_pow.comp hf) hbound hcd

/-- Read the bit of a batch-computed truth table `B (w, 2 ^ k)` indexed by the first `k` bits of
`u` in little-endian binary order (`BitString.equivFin`). -/
def batchBit (B : List Bool × ℕ → List Bool) (w : List Bool) (k : ℕ) (u : List Bool) : Bool :=
  (B (w, 2 ^ k)).getD (BitString.boundedBinaryValue (2 ^ k) (u.take k).reverse) false

/-- The `k`-bit Boolean function whose truth table is produced by the batch sequence `B` on
instance word `w` with batch size `2 ^ k`. -/
def batchFn (B : List Bool × ℕ → List Bool) (w : List Bool) (k : ℕ) : BooleanFunction k :=
  fun y => batchBit B w k (List.ofFn y)

/-- Evaluating `batchFn` at a bit string `y` reads entry `BitString.equivFin k y` of the batch
output `B (w, 2 ^ k)`. -/
theorem batchFn_apply (B : List Bool × ℕ → List Bool) (w : List Bool) (k : ℕ) (y : BitString k) :
    batchFn B w k y = (B (w, 2 ^ k)).getD (BitString.equivFin k y) false := by
  rw [batchFn, batchBit, List.take_of_length_le (by simp), BitString.boundedBinaryValue_eq,
    BitString.binaryValue_reverse_ofFn, Nat.min_eq_right (BitString.equivFin k y).isLt.le]

/-- **Instance-dependent (targeted) Nisan–Wigderson generator** built from a batch-computable
sequence `B`: on instance `x` and seed `z`, compute the batch truth table `B (enc x, 2 ^ block x)`
and evaluate it at each restricted mask of the greedy design. -/
def targetedNWGen (enc : α ↪ List Bool) (B : List Bool × ℕ → List Bool)
    (seed block overlap out : α → ℕ) (x : α) (z : List Bool) : List Bool :=
  listGenerator (batchBit B (enc x) (block x)) (block x)
    ((greedyMasks (seed x) (block x) (overlap x)).take (out x)) z

/-- Reading the restricted bits of a mask is polynomial-time. -/
private theorem computableInPolyTime_restrictMask_local :
    ComputableInPolyTime (fun p : List Bool × List Bool => restrictMask p.1 p.2)
      (encPair encBits encBits) encBits := by
  unfold restrictMask
  fun_prop

/-- **The instance-dependent targeted Nisan–Wigderson generator is polynomial-time** whenever the
batch sequence `B` is polynomial-time on `(encBits, encUnary)`, the design parameters are unary
polynomial-time, and both `2 ^ seed x` and `2 ^ block x` are polynomially bounded in `|enc x|`. -/
theorem computableInPolyTime_targetedNWGen {B : List Bool × ℕ → List Bool}
    (hB : ComputableInPolyTime B (encPair encBits encUnary) encBits)
    {seed block overlap out : α → ℕ}
    (hseed : ComputableInPolyTime seed enc encUnary)
    (hblock : ComputableInPolyTime block enc encUnary)
    (hoverlap : ComputableInPolyTime overlap enc encUnary)
    (hout : ComputableInPolyTime out enc encUnary)
    (hseedBudget : PolyBounded (fun x => (enc x).length) fun x => 2 ^ seed x)
    (hblockBudget : PolyBounded (fun x => (enc x).length) fun x => 2 ^ block x) :
    ComputableInPolyTime
      (fun p : α × List Bool => targetedNWGen enc B seed block overlap out p.1 p.2)
      (encPair enc encBits) encBits := by
  unfold targetedNWGen listGenerator
  have hfst : ∀ {u : α → ℕ}, PolyBounded (fun x => (enc x).length) u →
      PolyBounded (fun p : α × List Bool => (encPair enc encBits p).length) fun p => u p.1 :=
    fun hu => hu.comp (PolyBounded.self.mono fun p => by simp [length_frame]; omega)
  have hmasks : ComputableInPolyTime
      (fun p : α × List Bool => (greedyMasks (seed p.1) (block p.1) (overlap p.1)).take (out p.1))
      (encPair enc encBits) (encList encBits) := by
    have := computableInPolyTime_greedyMasks (hseed.comp (.fst enc encBits))
      (hblock.comp (.fst enc encBits)) (hoverlap.comp (.fst enc encBits)) (hfst hseedBudget)
    have houtP : ComputableInPolyTime (fun p : α × List Bool => out p.1)
        (encPair enc encBits) encUnary := hout.comp (.fst enc encBits)
    exact ComputableInPolyTime.listTakeWithInput this houtP
  have hpow : ComputableInPolyTime (fun x : α => 2 ^ block x) enc encUnary :=
    computableInPolyTime_two_pow_unary hblock hblockBudget
  have henc : ComputableInPolyTime (fun x : α => enc x) enc encBits :=
    ComputableInPolyTime.of_eq (f := enc) (encOut := encBits) fun _ => rfl
  have htab : ComputableInPolyTime (fun x : α => B (enc x, 2 ^ block x)) enc encBits :=
    hB.comp (henc.prod hpow)
  have htabQ : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool => B (enc q.1.1, 2 ^ block q.1.1))
      (encPair (encPair enc encBits) encBits) encBits :=
    htab.comp ((ComputableInPolyTime.fst enc encBits).comp (.fst _ _))
  have hpowQ : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool => 2 ^ block q.1.1)
      (encPair (encPair enc encBits) encBits) encUnary :=
    hpow.comp ((ComputableInPolyTime.fst enc encBits).comp (.fst _ _))
  have hblockQ : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool => block q.1.1)
      (encPair (encPair enc encBits) encBits) encUnary :=
    hblock.comp ((ComputableInPolyTime.fst enc encBits).comp (.fst _ _))
  have hread : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool => restrictMask q.2 q.1.2)
      (encPair (encPair enc encBits) encBits) encBits :=
    computableInPolyTime_restrictMask_local.comp
      ((ComputableInPolyTime.snd _ _).prod
        ((ComputableInPolyTime.snd enc encBits).comp (.fst _ _)))
  have hidx : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool =>
        BitString.boundedBinaryValue (2 ^ block q.1.1)
          (((restrictMask q.2 q.1.2).take (block q.1.1)).take (block q.1.1)).reverse)
      (encPair (encPair enc encBits) encBits) encUnary :=
    ComputableInPolyTime.bitsBoundedBinaryValueWithInput hpowQ <|
      ComputableInPolyTime.bitsReverse.comp <|
        ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsTakeWithInput hread hblockQ) hblockQ
  have hf : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool =>
        batchBit B (enc q.1.1) (block q.1.1) ((restrictMask q.2 q.1.2).take (block q.1.1)))
      (encPair (encPair enc encBits) encBits) encBool := by
    unfold batchBit
    exact ComputableInPolyTime.bitsGetDWithInput htabQ hidx false
  exact ComputableInPolyTime.mapToBitsWithInput hmasks hf

/-- On seeds of length `seed x`, `targetedNWGen` evaluates the mathematical Nisan–Wigderson
generator of `Design.greedy` on the instance-dependent function `batchFn B (enc x) (block x)`. -/
theorem targetedNWGen_eq_generator {B : List Bool × ℕ → List Bool}
    {seed block overlap out : α → ℕ} {x : α}
    (hlen : out x ≤ (greedyMasks (seed x) (block x) (overlap x)).length)
    (z : BitString (seed x)) :
    targetedNWGen enc B seed block overlap out x (List.ofFn z) =
      List.ofFn (generator (Design.greedy (seed x) (block x) (overlap x) (out x) hlen)
        (batchFn B (enc x) (block x)) z) := by
  rw [targetedNWGen, listGenerator_take_greedyMasks hlen]
  rfl

/-- Parameter arithmetic for the greedy Nisan–Wigderson design and circuit reconstruction bound. -/
private theorem targetedNW_design_and_size_bounds {c m Tc τ : ℕ} (hc : 0 < c) (hτ3 : 3 ≤ τ)
    (hBτ : 8 * (m + Tc + 5) ≤ 2 ^ τ) :
    m ≤ (greedyMasks ((2 ^ (8 * c + 1) + 1) * τ) (c * (4 * τ)) (τ - 1)).length ∧
    Tc + 2 + 1 + m * (2 ^ (τ - 1) * (2 * (τ - 1) + 3) + 1) + 1 ≤ 2 ^ (4 * τ) ∧
    (m : ℝ) < 1 / 6 * ((2 ^ (4 * τ) : ℕ) : ℝ) := by
  set b := 2 ^ (8 * c + 1) with hb
  set P := 2 ^ τ with hP
  have hP8 : 8 ≤ P := (Nat.pow_le_pow_right two_pos hτ3).trans_eq' rfl
  have hc4 : c * 4 ≤ b + 1 := by
    have h₁ : c < 2 ^ c := Nat.lt_two_pow_self
    have h₂ : 2 ^ c * 4 ≤ b := by
      rw [hb, show 2 ^ c * 4 = 2 ^ (c + 2) by rw [pow_add]; rfl]
      exact Nat.pow_le_pow_right two_pos (by omega)
    omega
  have hlen : m ≤ (greedyMasks ((b + 1) * τ) (c * (4 * τ)) (τ - 1)).length := by
    refine le_length_greedyMasks (by omega) (by nlinarith) (by nlinarith) ?_
    calc 4 ^ (c * (4 * τ)) * m ≤ 4 ^ (c * (4 * τ)) * P := Nat.mul_le_mul_left _ (by omega)
      _ = b ^ τ := by
        rw [hb, hP, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add]; ring_nf
  have hY : 2 ^ (τ - 1) * (2 * (τ - 1) + 3) + 1 ≤ P ^ 2 := by
    have hQ : 2 ^ (τ - 1) * 2 = P := by rw [hP, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have := Nat.lt_two_pow_self (n := τ - 1); have := @Nat.one_le_two_pow (τ - 1)
    rw [← hQ]; nlinarith
  have h₂ : 8 * (m * P ^ 2) ≤ P ^ 3 :=
    calc 8 * (m * P ^ 2) = 8 * m * P ^ 2 := by ring
      _ ≤ P * P ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = P ^ 3 := by ring
  have h₃ : 8 * P ^ 3 ≤ P ^ 4 := by
    rw [pow_succ P 3, mul_comm (P ^ 3)]; exact Nat.mul_le_mul_right _ hP8
  have h₄ : P ≤ P ^ 4 := Nat.le_self_pow (by norm_num) P
  have h₁ := Nat.mul_le_mul_left m hY
  have h6m : 6 * m < 2 ^ (4 * τ) := by rw [mul_comm 4 τ, pow_mul, ← hP]; omega
  refine ⟨hlen, by rw [mul_comm 4 τ, pow_mul, ← hP]; omega, ?_⟩
  have h6m' : (6 * m : ℝ) < ((2 ^ (4 * τ) : ℕ) : ℝ) := by exact_mod_cast h6m
  linarith

/-- **Non-black-box derandomization from fast batch-computable average-case hard sequences**:
let `B : List Bool × ℕ → List Bool` be a polynomial-time batch sequence and `c, d > 0`. If for all
sufficiently large `k` and every input word `w` with `w.length ≤ 2 ^ (k / d)`, the instance-wise
truth table `batchFn B w k` is average-case hard for circuits of size `2 ^ (k / c)`, then every
polynomial-time verifier has a polynomial-time targeted `(1 / 6)`-PRG, and hence
**`PromiseBPP enc = PromiseP enc`**. -/
theorem PromiseBPP_eq_PromiseP_of_batchAverageCaseHard {B : List Bool × ℕ → List Bool}
    (hB : ComputableInPolyTime B (encPair encBits encUnary) encBits)
    {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hard : ∀ᶠ k in atTop, ∀ w : List Bool, w.length ≤ 2 ^ (k / d) →
      IsAverageCaseHard (batchFn B w k) (2 ^ (k / c)))
    (enc : α ↪ List Bool) : PromiseBPP enc = PromiseP enc := by
  refine PromiseBPP_eq_PromiseP_of_targetedPRG fun p V hV => ?_
  obtain ⟨L', hL', hVL'⟩ := PPoly.exists_of_polyTime hV
  set Tc : ℕ → ℕ := fun N =>
    complexity interpretation (single (L'.slice (2 * N + 1 + p.eval N)))
  have hTcpoly : PolynomiallyBounded Tc :=
    (mem_PPoly.1 hL').comp (g := fun N => 2 * N + 1 + p.eval N) (by fun_prop)
  set Bound : ℕ → ℕ := fun N => p.eval N + Tc N + 5 with hBound
  have hBpoly : PolynomiallyBounded Bound := by simp only [hBound]; fun_prop
  obtain ⟨e₀, he₀⟩ := hBpoly.exists_clog_le_mul_log
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hard
  set E := max e₀ d + 1 with hE
  set t : ℕ → ℕ := fun N => k₀ + 3 + E * (Nat.log 2 N + 1) with ht
  set b := 2 ^ (8 * c + 1) with hb
  let seed : α → ℕ := fun x => (b + 1) * t (enc x).length
  let block : α → ℕ := fun x => c * (4 * t (enc x).length)
  let overlap : α → ℕ := fun x => t (enc x).length - 1
  let out : α → ℕ := fun x => p.eval (enc x).length
  let gen : α → List Bool → List Bool := targetedNWGen enc B seed block overlap out
  have hlog2 : ComputableInPolyTime (fun x : α => Nat.log 2 (enc x).length) enc encUnary :=
    ComputableInPolyTime.binary_log_two.comp
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.encoding_length enc))
  have htPoly : ComputableInPolyTime (fun x : α => t (enc x).length) enc encUnary := by
    dsimp only [t]; fun_prop
  have hseedPoly : ComputableInPolyTime seed enc encUnary := by dsimp only [seed]; fun_prop
  have hblockPoly : ComputableInPolyTime block enc encUnary := by dsimp only [block]; fun_prop
  have hoverlapPoly : ComputableInPolyTime overlap enc encUnary := by dsimp only [overlap]; fun_prop
  have houtPoly : ComputableInPolyTime out enc encUnary := by dsimp only [out]; fun_prop
  have hseedBudget : PolyBounded (fun x => (enc x).length) fun x => 2 ^ seed x := by
    dsimp only [seed, t]; growth_poly
  have hblockBudget : PolyBounded (fun x => (enc x).length) fun x => 2 ^ block x := by
    dsimp only [block, t]; growth_poly
  refine ⟨gen, seed,
    computableInPolyTime_targetedNWGen hB hseedPoly hblockPoly hoverlapPoly houtPoly
      hseedBudget hblockBudget,
    hseedPoly, hseedBudget, eventually_atTop.2 ⟨0, fun n _ x _ => ?_⟩⟩
  set N := (enc x).length
  set τ := t N with hτ
  set m := p.eval N
  have hτ3 : k₀ + 3 ≤ τ := by simp only [hτ, ht]; omega
  have hBτ : 8 * Bound N ≤ 2 ^ τ := by
    have heE : e₀ * (Nat.log 2 N + 1) ≤ E * (Nat.log 2 N + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hτ, ht, pow_add]
    exact Nat.mul_le_mul (by rw [pow_add]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
      ((Nat.le_pow_clog one_lt_two _).trans
        (Nat.pow_le_pow_right two_pos ((he₀ N).trans heE)))
  obtain ⟨hlen, hs, hεs⟩ := targetedNW_design_and_size_bounds hc (by omega) hBτ
  have hdivN : Nat.log 2 N + 1 ≤ c * (4 * τ) / d := by
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
    have h1 : d * (Nat.log 2 N + 1) ≤ E * (Nat.log 2 N + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : E * (Nat.log 2 N + 1) ≤ τ := by simp only [hτ, ht]; omega
    have h3 : τ ≤ c * (4 * τ) := by nlinarith
    omega
  have hNle : N ≤ 2 ^ (c * (4 * τ) / d) :=
    (Nat.lt_pow_succ_log_self one_lt_two N).le.trans (Nat.pow_le_pow_right two_pos hdivN)
  have hhard : IsAverageCaseHard (batchFn B (enc x) (c * (4 * τ))) (2 ^ (4 * τ)) := by
    have h := hk₀ (c * (4 * τ)) (by nlinarith) (enc x) hNle
    rwa [Nat.mul_div_cancel_left _ hc] at h
  set test : BooleanFunction m := fun r => V (x, List.ofFn r) with htest_def
  have htest : complexity interpretation (single test) ≤ Tc N + 2 := by
    have h := complexity_le_of_append_take L' (frame (enc x)) le_rfl (f := test) fun r => by
      rw [htest_def, List.take_of_length_le (by simp), hVL', encPair_apply, encBits_apply]
    rwa [length_frame] at h
  have hgap := abs_card_div_sub_card_div_lt (Design.greedy _ _ _ _ hlen) hhard hs hεs test htest
  have hseeds : #{z : BitString (seed x) |
        V (x, (gen x (List.ofFn z)).take m) = true} =
      #{z | test (generator (Design.greedy ((b + 1) * τ) (c * (4 * τ)) (τ - 1) m hlen)
        (batchFn B (enc x) (c * (4 * τ))) z) = true} := by
    refine congrArg Finset.card (filter_congr fun z _ => ?_)
    have hgenEq : gen x (List.ofFn z) =
        List.ofFn (generator (Design.greedy ((b + 1) * τ) (c * (4 * τ)) (τ - 1) m hlen)
          (batchFn B (enc x) (c * (4 * τ))) z) :=
      targetedNWGen_eq_generator hlen z
    rw [hgenEq, List.take_of_length_le (by simp), htest_def]
  rw [TargetedFoolsAt, hseeds]
  exact hgap

/-- **Fast batch-computable average-case hard sequences collapse `PromiseMA` to `PromiseNP`.** -/
theorem PromiseMA_eq_PromiseNP_of_batchAverageCaseHard {B : List Bool × ℕ → List Bool}
    (hB : ComputableInPolyTime B (encPair encBits encUnary) encBits)
    {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hard : ∀ᶠ k in atTop, ∀ w : List Bool, w.length ≤ 2 ^ (k / d) →
      IsAverageCaseHard (batchFn B w k) (2 ^ (k / c)))
    (enc : α ↪ List Bool) : PromiseMA enc = PromiseNP enc :=
  PromiseMA_eq_PromiseNP_of_PromiseBPP_subset_PromiseP
    (PromiseBPP_eq_PromiseP_of_batchAverageCaseHard hB hc hd hard (encPair enc encBits)).subset

/-! ### Worst-case-to-average-case encoding for fast batch-computable sequences -/

/-- The Reed–Muller + Hadamard encoded batch sequence of `B` with block factor `M`: on input
`(w, N)`, sets `k = ⌊log₂ N⌋` and `b = blockLength M k`, computes the batch truth table
`B (w, 2 ^ (M * b))`, and outputs the `2 ^ k`-bit truth table of its concatenated Reed–Muller and
Hadamard encoding. -/
def encodedBatch (M : ℕ) (B : List Bool × ℕ → List Bool) (p : List Bool × ℕ) : List Bool :=
  let k := Nat.log 2 p.2
  let b := blockLength M k
  if b = 0 then List.replicate (2 ^ k) false else
    let tab := fieldTable (4 * b)
    let E := BitString.enumList b
    let T := B (p.1, 2 ^ (M * b))
    let pts := (BitString.enumList (M * b)).filter fun z =>
      T.getD (BitString.boundedBinaryValue (2 ^ (M * b)) (z.take (M * b)).reverse) false
    (BitString.enumList k).map fun y =>
      traceBit ((y.drop (M * (4 * b))).take (4 * b))
        (ldeVal tab (4 * b) b M E pts
          ((List.range M).map fun i => (y.drop (i * (4 * b))).take (4 * b)))

/-- **The Reed–Muller + Hadamard encoded batch sequence is polynomial-time** whenever the
underlying batch sequence `B` is polynomial-time. -/
theorem computableInPolyTime_encodedBatch (M : ℕ) {B : List Bool × ℕ → List Bool}
    (hB : ComputableInPolyTime B (encPair encBits encUnary) encBits) :
    ComputableInPolyTime (encodedBatch M B) (encPair encBits encUnary) encBits := by
  have hk : ComputableInPolyTime (fun p : List Bool × ℕ => Nat.log 2 p.2)
      (encPair encBits encUnary) encUnary :=
    ComputableInPolyTime.binary_log_two.comp
      (ComputableInPolyTime.unary_to_binary.comp (.snd encBits encUnary))
  have hb : ComputableInPolyTime (fun p : List Bool × ℕ => blockLength M (Nat.log 2 p.2))
      (encPair encBits encUnary) encUnary := by
    unfold blockLength; fun_prop
  have h2k_le : ∀ p : List Bool × ℕ, 2 ^ Nat.log 2 p.2 ≤ p.2 + 1 := fun p => by
    rcases Nat.eq_zero_or_pos p.2 with h | h
    · simp [h]
    · exact (Nat.pow_log_le_self 2 h.ne').trans (Nat.le_succ _)
  have hb_le : ∀ p : List Bool × ℕ, blockLength M (Nat.log 2 p.2) ≤ Nat.log 2 p.2 :=
    fun p => Nat.div_le_self _ _
  have hMb_le : ∀ p : List Bool × ℕ, M * blockLength M (Nat.log 2 p.2) ≤ Nat.log 2 p.2 := by
    intro p
    have := Nat.div_mul_le_self (Nat.log 2 p.2) (4 * (M + 1))
    unfold blockLength; nlinarith
  have h4b_le : ∀ p : List Bool × ℕ, 4 * blockLength M (Nat.log 2 p.2) ≤ Nat.log 2 p.2 := by
    intro p
    have := Nat.div_mul_le_self (Nat.log 2 p.2) (4 * (M + 1))
    unfold blockLength; nlinarith
  have h2kPoly : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encUnary p).length)
      fun p => 2 ^ Nat.log 2 p.2 := by
    have hsn : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encUnary p).length)
        fun p => p.2 + 1 := by
      have := (ComputableInPolyTime.snd encBits encUnary).polyBounded
      exact this.add (.const 1)
    exact hsn.mono h2k_le
  have h2kUnary : ComputableInPolyTime (fun p : List Bool × ℕ => 2 ^ Nat.log 2 p.2)
      (encPair encBits encUnary) encUnary :=
    computableInPolyTime_two_pow_unary hk h2kPoly
  have hMb : ComputableInPolyTime (fun p : List Bool × ℕ => M * blockLength M (Nat.log 2 p.2))
      (encPair encBits encUnary) encUnary := by fun_prop
  have h4b : ComputableInPolyTime (fun p : List Bool × ℕ => 4 * blockLength M (Nat.log 2 p.2))
      (encPair encBits encUnary) encUnary := by fun_prop
  have h2MbUnary : ComputableInPolyTime
      (fun p : List Bool × ℕ => 2 ^ (M * blockLength M (Nat.log 2 p.2)))
      (encPair encBits encUnary) encUnary :=
    computableInPolyTime_two_pow_unary hMb
      (h2kPoly.mono fun p => Nat.pow_le_pow_right two_pos (hMb_le p))
  have h2bBudget : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encUnary p).length)
      fun p => 2 ^ blockLength M (Nat.log 2 p.2) :=
    h2kPoly.mono fun p => Nat.pow_le_pow_right two_pos (hb_le p)
  have h2MbBudget : PolyBounded (fun p : List Bool × ℕ => (encPair encBits encUnary p).length)
      fun p => 2 ^ (M * blockLength M (Nat.log 2 p.2)) :=
    h2kPoly.mono fun p => Nat.pow_le_pow_right two_pos (hMb_le p)
  have hE : ComputableInPolyTime
      (fun p : List Bool × ℕ => BitString.enumList (blockLength M (Nat.log 2 p.2)))
      (encPair encBits encUnary) (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hb h2bBudget
  have hEn : ComputableInPolyTime
      (fun p : List Bool × ℕ => BitString.enumList (M * blockLength M (Nat.log 2 p.2)))
      (encPair encBits encUnary) (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hMb h2MbBudget
  have hT : ComputableInPolyTime
      (fun p : List Bool × ℕ => B (p.1, 2 ^ (M * blockLength M (Nat.log 2 p.2))))
      (encPair encBits encUnary) encBits :=
    hB.comp ((ComputableInPolyTime.fst encBits encUnary).prod h2MbUnary)
  have htest : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool =>
        (B (q.1.1, 2 ^ (M * blockLength M (Nat.log 2 q.1.2)))).getD
          (BitString.boundedBinaryValue (2 ^ (M * blockLength M (Nat.log 2 q.1.2)))
            (q.2.take (M * blockLength M (Nat.log 2 q.1.2))).reverse) false)
      (encPair (encPair encBits encUnary) encBits) encBool :=
    ComputableInPolyTime.bitsGetDWithInput (hT.comp (.fst _ _))
      (ComputableInPolyTime.bitsBoundedBinaryValueWithInput (h2MbUnary.comp (.fst _ _))
        (ComputableInPolyTime.bitsReverse.comp
          (ComputableInPolyTime.bitsTakeWithInput (.snd _ _) (hMb.comp (.fst _ _))))) false
  have hpts : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (BitString.enumList (M * blockLength M (Nat.log 2 p.2))).filter fun z =>
          (B (p.1, 2 ^ (M * blockLength M (Nat.log 2 p.2)))).getD
            (BitString.boundedBinaryValue (2 ^ (M * blockLength M (Nat.log 2 p.2)))
              (z.take (M * blockLength M (Nat.log 2 p.2))).reverse) false)
      (encPair encBits encUnary) (encList encBits) :=
    ComputableInPolyTime.filterWithInput hEn htest
  have hpow4 : ComputableInPolyTime
      (fun p : List Bool × ℕ => 2 ^ (4 * blockLength M (Nat.log 2 p.2) + 1))
      (encPair encBits encUnary) encUnary :=
    computableInPolyTime_two_pow_unary (by fun_prop)
      ((h2kPoly.mul (.const 2)).mono fun p => by
        rw [pow_succ]
        exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right two_pos (h4b_le p)))
  have hmod : ComputableInPolyTime
      (fun p : List Bool × ℕ => modulusBits (4 * blockLength M (Nat.log 2 p.2)))
      (encPair encBits encUnary) encBits := by
    simpa only [modulusBits, Function.comp_def] using
      computableInPolyTime_bits_unary.comp
        (computableInPolyTime_leastIrreducibleCode.comp (hpow4.prod h4b))
  have htab : ComputableInPolyTime
      (fun p : List Bool × ℕ => fieldTable (4 * blockLength M (Nat.log 2 p.2)))
      (encPair encBits encUnary) encTable := by
    unfold fieldTable
    exact computableInPolyTime_powerMulTable.comp hmod
  have hEnumK : ComputableInPolyTime (fun p : List Bool × ℕ => BitString.enumList (Nat.log 2 p.2))
      (encPair encBits encUnary) (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hk h2kPoly
  have hbody : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool =>
        traceBit ((q.2.drop (M * (4 * blockLength M (Nat.log 2 q.1.2)))).take
            (4 * blockLength M (Nat.log 2 q.1.2)))
          (ldeVal (fieldTable (4 * blockLength M (Nat.log 2 q.1.2)))
            (4 * blockLength M (Nat.log 2 q.1.2)) (blockLength M (Nat.log 2 q.1.2)) M
            (BitString.enumList (blockLength M (Nat.log 2 q.1.2)))
            ((BitString.enumList (M * blockLength M (Nat.log 2 q.1.2))).filter fun z =>
              (B (q.1.1, 2 ^ (M * blockLength M (Nat.log 2 q.1.2)))).getD
                (BitString.boundedBinaryValue (2 ^ (M * blockLength M (Nat.log 2 q.1.2)))
                  (z.take (M * blockLength M (Nat.log 2 q.1.2))).reverse) false)
            ((List.range M).map fun i =>
              (q.2.drop (i * (4 * blockLength M (Nat.log 2 q.1.2)))).take
                (4 * blockLength M (Nat.log 2 q.1.2)))))
      (encPair (encPair encBits encUnary) encBits) encBool := by
    have h4bq := h4b.comp (ComputableInPolyTime.fst (encPair encBits encUnary) encBits)
    have hbq := hb.comp (ComputableInPolyTime.fst (encPair encBits encUnary) encBits)
    have htabq := htab.comp (ComputableInPolyTime.fst (encPair encBits encUnary) encBits)
    have hEq := hE.comp (ComputableInPolyTime.fst (encPair encBits encUnary) encBits)
    have hptsq := hpts.comp (ComputableInPolyTime.fst (encPair encBits encUnary) encBits)
    have h4bqi : ComputableInPolyTime
        (fun r : ((List Bool × ℕ) × List Bool) × ℕ => 4 * blockLength M (Nat.log 2 r.1.1.2))
        (encPair (encPair (encPair encBits encUnary) encBits) encUnary) encUnary :=
      h4bq.comp (.fst _ _)
    refine computableInPolyTime_traceBit'
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput (.snd _ _)
          (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const M).prod h4bq))) h4bq)
      (computableInPolyTime_ldeVal' htabq h4bq hbq (.const M) hEq hptsq ?_)
    exact ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.unary_range' (.const M))
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
          (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.snd _ _).prod h4bqi))) h4bqi)
  unfold encodedBatch
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hb (.const 0))
    ((ComputableInPolyTime.bitsReplicate false).comp h2kUnary)
    (ComputableInPolyTime.mapToBitsWithInput hEnumK hbody)

private theorem encodedSlice_ofList_eq (L : Language Bool) (M k : ℕ) (l : List Bool)
    (hl : l.length = k) :
    encodedSlice L M l.length (fun i => l[i]) =
      encodedSlice L M k (fun i => l[i.val]'(hl ▸ i.isLt)) := by
  subst hl
  rfl

/-- Evaluating `batchFn (encodedBatch M B) w k` coincides with the concatenated Reed–Muller and
Hadamard encoded slice `HardnessEncoding.encodedSlice` of the instance-dependent language
`Language.ofSlices (batchFn B w)`. -/
theorem batchFn_encodedBatch_eq (M : ℕ) (B : List Bool × ℕ → List Bool) (w : List Bool) (k : ℕ) :
    batchFn (encodedBatch M B) w k =
      encodedSlice (Language.ofSlices (batchFn B w)) M k := by
  funext y
  rw [batchFn_apply, encodedBatch, Nat.log_pow one_lt_two]
  set b := blockLength M k with hb_def
  by_cases hb0 : b = 0
  · simp only [hb0, ↓reduceIte, encodedSlice, dite_eq_left (hb_def ▸ hb0)]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_replicate]
  · simp only [hb0, ↓reduceIte]
    have hidx : (BitString.equivFin k y : ℕ) < (BitString.enumList k).length := by
      simp
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    have henum : (BitString.enumList k)[(BitString.equivFin k y : ℕ)] = List.ofFn y := by
      simp only [BitString.enumList, BitString.enum_eq_ofFn, List.map_ofFn, List.getElem_ofFn,
        Function.comp_apply]
      rw [Fin.eta, Equiv.symm_apply_apply]
    rw [henum]
    let gL : List Bool → Bool := fun z => batchBit B w z.length z
    have hgL : ∀ z, z ∈ Language.ofSlices (batchFn B w) ↔ gL z = true := fun z => by
      have hof : List.ofFn (fun i : Fin z.length => z[i]) = z := List.ofFn_get z
      have hmem : z ∈ Language.ofSlices (batchFn B w) ↔
          (Language.ofSlices (batchFn B w)).slice z.length (fun i => z[i]) = true := by
        rw [Language.slice_eq_true_iff, hof]
      rw [hmem, Language.slice_ofSlices, batchFn, hof]
    have hprog := encodedProgram_eq (L := Language.ofSlices (batchFn B w)) hgL M (List.ofFn y)
    have heqSlice : encodedSlice (Language.ofSlices (batchFn B w)) M (List.ofFn y).length
        (fun i => (List.ofFn y)[i]) =
        encodedSlice (Language.ofSlices (batchFn B w)) M k y := by
      rw [encodedSlice_ofList_eq (Language.ofSlices (batchFn B w)) M k (List.ofFn y)
        List.length_ofFn]
      congr 1
      funext i
      simp
    rw [← heqSlice, ← hprog, encodedProgram, encodedProgramAt, List.length_ofFn,
      ite_eq_right (show blockLength M k ≠ 0 from hb0)]
    congr 2
    refine List.filter_congr fun z hz => ?_
    have hzlen : z.length = M * b := BitString.length_of_mem_enumList hz
    have htake : z.take (M * b) = z := List.take_of_length_le hzlen.le
    rw [← hb_def, htake]
    simp only [gL, batchBit, hzlen, htake]

/-- **Instance-dependent worst-case exponential hardness of a fast batch-computable sequence
implies `PromiseBPP = PromiseP`**: amplifying worst-case hardness on each instance via
`encodedBatch` and applying `PromiseBPP_eq_PromiseP_of_batchAverageCaseHard`. -/
theorem PromiseBPP_eq_PromiseP_of_batchWorstCaseHard {B : List Bool × ℕ → List Bool}
    (hB : ComputableInPolyTime B (encPair encBits encUnary) encBits)
    {γ : ℝ} (hγ : 0 < γ)
    (hard : ∀ᶠ n : ℕ in atTop, ∀ w : List Bool, w.length ≤ 2 ^ n →
      (2 : ℝ) ^ (γ * n) ≤ complexity interpretation (single (batchFn B w n)))
    (enc : α ↪ List Bool) : PromiseBPP enc = PromiseP enc := by
  set M := blockFactor γ with hM_def
  have hM : 1 ≤ M := Nat.le_add_left 1 _
  have hγM : 40 ≤ γ * M := by
    have h : 40 / γ ≤ M := by
      simpa only [hM_def, blockFactor, Nat.cast_add, Nat.cast_one] using
        (Nat.le_ceil (40 / γ)).trans (le_add_of_nonneg_right zero_le_one)
    rwa [div_le_iff₀ hγ, mul_comm] at h
  have hblock : Tendsto (blockLength M) atTop atTop :=
    Nat.tendsto_div_const_atTop (by positivity)
  have hMb : Tendsto (fun b : ℕ => M * b) atTop atTop :=
    tendsto_id.const_mul_atTop' (by omega)
  have hhardMb : ∀ᶠ b : ℕ in atTop, ∀ w : List Bool, w.length ≤ 2 ^ (M * b) →
      2 ^ (40 * b) ≤ complexity interpretation (single (batchFn B w (M * b))) := by
    filter_upwards [hMb.eventually hard] with b hb w hw
    have h1 : (2 : ℝ) ^ ((40 * b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (γ * ((M * b : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; nlinarith)
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1.trans (hb w hw)
  have hev := Nat.eventually_mul_pow_le_pow_div (2 ^ 27 * M ^ 3 + 4608 * M + 128) 6 4
    one_lt_two (by positivity)
  refine PromiseBPP_eq_PromiseP_of_batchAverageCaseHard
    (B := encodedBatch M B) (computableInPolyTime_encodedBatch M hB)
    (c := hardnessDivisor γ) (d := 4 * (M + 1))
    (by unfold hardnessDivisor; positivity) (by positivity) ?_ enc
  filter_upwards [hblock.eventually (hhardMb.and (hev.and (eventually_ge_atTop 1)))] with N hN w hw
  rw [batchFn_encodedBatch_eq]
  have hMb_ge : N / (4 * (M + 1)) ≤ M * blockLength M N :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hwMb : w.length ≤ 2 ^ (M * blockLength M N) :=
    hw.trans (Nat.pow_le_pow_right two_pos hMb_ge)
  refine isAverageCaseHard_encodedSlice_of hM hN.2.2 hN.2.1 ?_ ?_
  · have h1 := Nat.div_mul_le_self N (hardnessDivisor γ)
    have h2 := Nat.lt_div_mul_add (a := N) (b := 4 * (M + 1)) (by positivity)
    simp only [hardnessDivisor, ← hM_def, blockLength] at h1 h2 ⊢
    nlinarith
  · simpa only [Language.slice_ofSlices] using hN.1 w hwMb

/-- **Instance-dependent worst-case exponential hardness of a fast batch-computable sequence
collapses `PromiseMA` to `PromiseNP`.** -/
theorem PromiseMA_eq_PromiseNP_of_batchWorstCaseHard {B : List Bool × ℕ → List Bool}
    (hB : ComputableInPolyTime B (encPair encBits encUnary) encBits)
    {γ : ℝ} (hγ : 0 < γ)
    (hard : ∀ᶠ n : ℕ in atTop, ∀ w : List Bool, w.length ≤ 2 ^ n →
      (2 : ℝ) ^ (γ * n) ≤ complexity interpretation (single (batchFn B w n)))
    (enc : α ↪ List Bool) : PromiseMA enc = PromiseNP enc :=
  PromiseMA_eq_PromiseNP_of_PromiseBPP_subset_PromiseP
    (PromiseBPP_eq_PromiseP_of_batchWorstCaseHard hB hγ hard (encPair enc encBits)).subset

end BatchComputableNW

/-! ## Purely uniform non-adaptive reconstruction and almost-all-inputs derandomization -/

section UniformNonBlackBoxReconstruction

open Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson

variable {α : Type} {enc : α ↪ List Bool}

/-! ### Executable mask extension and overlap correspondence -/

/-- Overwrite the bits of `seed` at the `true` positions of `mask` with successive bits of `y`,
keeping `seed` at every `false` position of `mask`. -/
def extendMask (mask y seed : List Bool) : List Bool :=
  (List.range mask.length).map fun j =>
    if mask.getD j false then y.getD ((mask.take j).count true) false
    else seed.getD j false

/-- `extendMask` preserves the length of the mask. -/
@[simp]
theorem length_extendMask (mask y seed : List Bool) :
    (extendMask mask y seed).length = mask.length := by
  simp [extendMask]

/-- `extendMask` is computable in polynomial time. -/
theorem computableInPolyTime_extendMask :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => extendMask p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encBits) encBits) encBits := by
  unfold extendMask
  have hmask : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.1)
      (encPair (encPair encBits encBits) encBits) encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp (.fst _ _)
  have hlen : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.1.length)
      (encPair (encPair encBits encBits) encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp hmask
  refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.unary_range' hlen) ?_
  have hmaskQ : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × ℕ => q.1.1.1)
      (encPair (encPair (encPair encBits encBits) encBits) encUnary) encBits :=
    hmask.comp (.fst _ _)
  have hyQ : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × ℕ => q.1.1.2)
      (encPair (encPair (encPair encBits encBits) encBits) encUnary) encBits :=
    ((ComputableInPolyTime.snd encBits encBits).comp (.fst _ _)).comp (.fst _ _)
  have hseedQ : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × ℕ => q.1.2)
      (encPair (encPair (encPair encBits encBits) encBits) encUnary) encBits :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hjQ : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × ℕ => q.2)
      (encPair (encPair (encPair encBits encBits) encBits) encUnary) encUnary :=
    .snd _ _
  have hcond : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × ℕ => q.1.1.1.getD q.2 false)
      (encPair (encPair (encPair encBits encBits) encBits) encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput hmaskQ hjQ false
  have hrank : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × ℕ => (q.1.1.1.take q.2).count true)
      (encPair (encPair (encPair encBits encBits) encBits) encUnary) encUnary :=
    ComputableInPolyTime.bitsCountWithInput
      (ComputableInPolyTime.bitsTakeWithInput hmaskQ hjQ) (.const true)
  exact ComputableInPolyTime.ite hcond
    (ComputableInPolyTime.bitsGetDWithInput hyQ hrank false)
    (ComputableInPolyTime.bitsGetDWithInput hseedQ hjQ false)

/-- In a finite set `s ⊆ Fin ℓ` of cardinality `n`, the rank of an element `p ∈ s` under
`orderIsoOfFin` equals the number of elements of `s` strictly less than `p`. -/
private theorem val_orderIsoOfFin_symm_eq_card_filter_lt {ℓ n : ℕ} {s : Finset (Fin ℓ)}
    (hs : #s = n) (p : s) :
    ((s.orderIsoOfFin hs).symm p : ℕ) = #(s.filter fun j => j < p.1) := by
  set r : Fin n := (s.orderIsoOfFin hs).symm p
  have hp : (s.orderIsoOfFin hs) r = p := (s.orderIsoOfFin hs).apply_symm_apply p
  have hcard1 : #(univ.filter fun j : Fin n => j < r) = (r : ℕ) := by
    have hset : (univ.filter fun j : Fin n => j < r) = Finset.Iio r := by
      ext j; simp
    rw [hset, Fin.card_Iio]
  rw [← hcard1]
  refine Finset.card_nbij' (fun j => ((s.orderIsoOfFin hs) j).1)
    (fun j => if hj : j ∈ s then (s.orderIsoOfFin hs).symm ⟨j, hj⟩ else r) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
    refine ⟨((s.orderIsoOfFin hs) j).2, ?_⟩
    have hlt : (s.orderIsoOfFin hs) j < (s.orderIsoOfFin hs) r :=
      (s.orderIsoOfFin hs).strictMono hj
    rwa [hp] at hlt
  · intro j hj
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
    simp only [hj.1, ↓reduceDIte]
    have hlt : (⟨j, hj.1⟩ : s) < p := hj.2
    exact (s.orderIsoOfFin hs).symm.strictMono hlt
  · intro j _
    simp only [((s.orderIsoOfFin hs) j).2, ↓reduceDIte, Subtype.coe_eta,
      OrderIso.symm_apply_apply]
  · intro j hj
    simp only [mem_coe, mem_filter] at hj
    simp only [hj.1, ↓reduceDIte, OrderIso.apply_symm_apply]

/-- Counting `true` entries in `w.take k` equals the number of positions strictly below `k` in
`maskBlock ℓ w`. -/
private theorem count_true_take_eq_card_filter_maskBlock {ℓ : ℕ} {w : List Bool}
    (hw : w.length = ℓ) (k : Fin ℓ) :
    (w.take k.val).count true = #((maskBlock ℓ w).filter fun j : Fin ℓ => j < k) := by
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hemp : ((maskBlock ℓ w).filter fun j : Fin ℓ => j < k) = ∅ := by
      ext j
      simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro _ hlt
      exact Nat.not_lt_zero j.val (hk0 ▸ hlt)
    rw [hk0, hemp]
    simp
  have htakeLen : (w.take k.val).length = k.val := by
    rw [List.length_take, Nat.min_eq_left (hw ▸ k.isLt.le)]
  rw [count_true_eq_card_maskBlock_of_length htakeLen]
  refine Finset.card_nbij'
    (fun j : Fin k.val => Fin.castLT j (j.isLt.trans k.isLt))
    (fun j : Fin ℓ => if hj : j.val < k.val then ⟨j.val, hj⟩ else ⟨0, hkpos⟩) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_coe, mem_filter, mem_maskBlock] at hj ⊢
    refine ⟨?_, j.isLt⟩
    have hlt : j.val < (w.take k.val).length := by rw [htakeLen]; exact j.isLt
    have hltW : j.val < w.length := by rw [hw]; exact j.isLt.trans k.isLt
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_take] at hj
    rw [Fin.val_castLT, List.getD_eq_getElem _ _ hltW]
    exact hj
  · intro j hj
    simp only [mem_coe, mem_filter, mem_maskBlock] at hj ⊢
    have hlt : j.val < k.val := hj.2
    simp only [hlt, ↓reduceDIte]
    have hlt' : j.val < (w.take k.val).length := by rw [htakeLen]; exact hlt
    have hltW : j.val < w.length := by rw [hw]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hlt', List.getElem_take]
    rw [List.getD_eq_getElem _ _ hltW] at hj
    exact hj.1
  · intro j _
    simp [j.isLt]
  · intro j hj
    simp only [mem_coe, mem_filter] at hj
    have hlt : j.val < k.val := hj.2
    simp [hlt]

/-- **Mask extension matches `Design.extend`** for every design built from masks. -/
theorem ofFn_extend_ofMasks {ℓ n a m : ℕ} (masks : Fin m → List Bool)
    (length_masks : ∀ i, (masks i).length = ℓ) (count_masks : ∀ i, (masks i).count true = n)
    (overlapCount_masks : ∀ i j, i ≠ j → overlapCount (masks i) (masks j) ≤ a) (i : Fin m)
    (y : BitString n) (z : BitString ℓ) :
    List.ofFn ((Design.ofMasks masks length_masks count_masks overlapCount_masks).extend i y z) =
      extendMask (masks i) (List.ofFn y) (List.ofFn z) := by
  set D := Design.ofMasks masks length_masks count_masks overlapCount_masks
  refine List.ext_getElem (by simp [length_masks i]) fun k hk1 hk2 => ?_
  have hkℓ : k < ℓ := by simpa using hk1
  simp only [extendMask, List.getElem_ofFn, List.getElem_map, List.getElem_range, Design.extend]
  by_cases hmem : (⟨k, hkℓ⟩ : Fin ℓ) ∈ D.block i
  · have htrue : (masks i).getD k false = true := (mem_maskBlock (ℓ := ℓ)).1 hmem
    simp only [hmem, ↓reduceDIte, htrue, ↓reduceIte]
    have hrank :
        (((D.block i).orderIsoOfFin (D.card_block i)).symm ⟨⟨k, hkℓ⟩, hmem⟩ : ℕ) =
          ((masks i).take k).count true := by
      rw [val_orderIsoOfFin_symm_eq_card_filter_lt]
      exact (count_true_take_eq_card_filter_maskBlock (length_masks i) ⟨k, hkℓ⟩).symm
    have hlt : ((masks i).take k).count true < n := hrank ▸
      (((D.block i).orderIsoOfFin (D.card_block i)).symm ⟨⟨k, hkℓ⟩, hmem⟩).isLt
    rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
    congr 1
    exact Fin.ext hrank
  · have hfalse : (masks i).getD k false = false :=
      Bool.eq_false_iff.2 fun ht => hmem ((mem_maskBlock (ℓ := ℓ)).2 ht)
    simp only [hmem, ↓reduceDIte, hfalse, Bool.false_eq_true, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp [hkℓ]), List.getElem_ofFn]

/-- Reading `restrictMask (masks i) (masks j)` yields the indicator word of `D.overlap i j`. -/
private theorem restrictMask_masks_eq_overlap {ℓ n a m : ℕ} (masks : Fin m → List Bool)
    (length_masks : ∀ i, (masks i).length = ℓ) (count_masks : ∀ i, (masks i).count true = n)
    (overlapCount_masks : ∀ i j, i ≠ j → overlapCount (masks i) (masks j) ≤ a) (i j : Fin m) :
    let D := Design.ofMasks masks length_masks count_masks overlapCount_masks
    (restrictMask (masks i) (masks j)).length = n ∧
      ∀ r : Fin n, (restrictMask (masks i) (masks j)).getD r.val false =
        decide (r ∈ D.overlap i j) := by
  intro D
  have hof : restrictMask (masks i) (masks j) =
      List.ofFn (D.restrict i fun k : Fin ℓ => (masks j).getD k.val false) := by
    have hmj : List.ofFn (fun k : Fin ℓ => (masks j).getD k.val false) = masks j :=
      List.ext_getElem (by simp [length_masks j]) fun k hk1 hk2 => by
        rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hk2]
    rw [ofFn_restrict_ofMasks masks length_masks count_masks overlapCount_masks i, hmj]
  refine ⟨by rw [hof, List.length_ofFn], fun r => ?_⟩
  rw [hof, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp only [Design.restrict_apply, Design.overlap, mem_filter, mem_univ, true_and, D,
    Design.ofMasks, mem_maskBlock]
  cases (masks j).getD ((maskBlock ℓ (masks i)).orderEmbOfFin _ r).val false <;> rfl

/-! ### Uniform non-adaptive query table generator and predictor -/

/-- The non-adaptive query list for a single earlier coordinate `j < pos`: enumerates all
assignments to the overlap bits of `masks[pos]` and `masks[j]` (capped at `a` bits) and forms the
corresponding `k`-bit queries. -/
def nwQueryTableAt (masks : List (List Bool)) (k a pos : ℕ) (seed : List Bool) (j : ℕ) :
    List (List Bool) :=
  let wPos := masks.getD pos []
  let wJ := masks.getD j []
  let ovMask := restrictMask wPos wJ
  (BitString.enumList (min (ovMask.count true) a)).map fun u =>
    restrictMask wJ (extendMask wPos (extendMask ovMask u (List.replicate k false)) seed)

/-- **Uniform non-adaptive query table generator**: for a given trial `(pos, seed)`, outputs the
list of query tables for all earlier positions `j < pos`, without inspecting the hard function. -/
def nwUniformQueryTables (masks : List (List Bool)) (k a pos : ℕ) (seed : List Bool) :
    List (List (List Bool)) :=
  (List.range pos).map (nwQueryTableAt masks k a pos seed)

/-- Total number of queries produced by `nwUniformQueryTables` is at most `pos * 2 ^ a`. -/
theorem length_flatten_nwUniformQueryTables_le (masks : List (List Bool)) (k a pos : ℕ)
    (seed : List Bool) :
    (nwUniformQueryTables masks k a pos seed).flatten.length ≤ pos * 2 ^ a := by
  rw [nwUniformQueryTables, List.length_flatten, List.map_map]
  calc ((List.range pos).map (List.length ∘ nwQueryTableAt masks k a pos seed)).sum
      ≤ ((List.range pos).map fun _ => 2 ^ a).sum := by
        refine List.sum_le_sum fun j _ => ?_
        simp only [Function.comp_apply, nwQueryTableAt, List.length_map, BitString.length_enumList]
        exact Nat.pow_le_pow_right two_pos (min_le_right _ _)
    _ = pos * 2 ^ a := by simp

/-- Evaluate an oracle `f : List Bool → Bool` on every query in a query table list. -/
def answerQueryTables (f : List Bool → Bool) (qTables : List (List (List Bool))) :
    List (List Bool) :=
  qTables.map fun row => row.map f

/-- **Uniform non-adaptive predictor**: given an instance `x`, design masks, overlap bound `a`,
output length `m`, trial `(pos, bit, pad)`, answered query tables `tabs`, and input `y`, runs `V`
once on the reconstructed `m`-bit string and predicts the next bit without calling the hard
function. -/
def nwUniformPredictor (V : α × List Bool → Bool) (x : α) (masks : List (List Bool))
    (a m pos : ℕ) (bit : Bool) (pad : List Bool) (tabs : List (List Bool)) (y : List Bool) :
    Bool :=
  let wPos := masks.getD pos []
  let inputToV : List Bool := (List.range m).map fun j =>
    if j < pos then
      let ovMask := restrictMask wPos (masks.getD j [])
      (tabs.getD j []).getD
        (BitString.boundedBinaryValue (2 ^ a) (restrictMask ovMask y).reverse) false
    else if j = pos then bit
    else pad.getD j false
  if V (x, inputToV) then bit else !bit

/-- **Polynomial-time computability of the uniform non-adaptive query table generator** when the
design parameters are unary polynomial-time and `2 ^ seed x`, `2 ^ overlap x` are polynomially
bounded. -/
theorem computableInPolyTime_nwUniformQueryTables {seed block overlap out : α → ℕ}
    (hseed : ComputableInPolyTime seed enc encUnary)
    (hblock : ComputableInPolyTime block enc encUnary)
    (hoverlap : ComputableInPolyTime overlap enc encUnary)
    (hout : ComputableInPolyTime out enc encUnary)
    (hseedBudget : PolyBounded (fun x => (enc x).length) fun x => 2 ^ seed x)
    (hoverlapBudget : PolyBounded (fun x => (enc x).length) fun x => 2 ^ overlap x) :
    ComputableInPolyTime
      (fun q : (α × ℕ) × List Bool =>
        nwUniformQueryTables
          ((greedyMasks (seed q.1.1) (block q.1.1) (overlap q.1.1)).take (out q.1.1))
          (block q.1.1) (overlap q.1.1) q.1.2 q.2)
      (encPair (encPair enc encUnary) encBits) (encList (encList encBits)) := by
  set encQ := encPair (encPair enc encUnary) encBits
  have hxQ : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => q.1.1) encQ enc :=
    (ComputableInPolyTime.fst enc encUnary).comp (.fst _ _)
  have hposQ : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => q.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd enc encUnary).comp (.fst _ _)
  have hseedQ : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => q.2) encQ encBits :=
    .snd _ _
  have hfstB : ∀ {u : α → ℕ}, PolyBounded (fun x => (enc x).length) u →
      PolyBounded (fun q : (α × ℕ) × List Bool => (encQ q).length) fun q => u q.1.1 :=
    fun hu => hu.comp (PolyBounded.self.mono fun q => by
      simp only [encQ, encPair_apply, List.length_append, length_frame]; omega)
  have hmasksQ : ComputableInPolyTime
      (fun q : (α × ℕ) × List Bool =>
        (greedyMasks (seed q.1.1) (block q.1.1) (overlap q.1.1)).take (out q.1.1))
      encQ (encList encBits) :=
    ComputableInPolyTime.listTakeWithInput
      (computableInPolyTime_greedyMasks (hseed.comp hxQ) (hblock.comp hxQ) (hoverlap.comp hxQ)
        (hfstB hseedBudget))
      (hout.comp hxQ)
  unfold nwUniformQueryTables
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hposQ) ?_
  unfold nwQueryTableAt
  set encQJ := encPair encQ encUnary
  have hq : ComputableInPolyTime (fun r : ((α × ℕ) × List Bool) × ℕ => r.1) encQJ encQ :=
    .fst _ _
  have hj : ComputableInPolyTime (fun r : ((α × ℕ) × List Bool) × ℕ => r.2) encQJ encUnary :=
    .snd _ _
  have hwPos : ComputableInPolyTime
      (fun r : ((α × ℕ) × List Bool) × ℕ =>
        ((greedyMasks (seed r.1.1.1) (block r.1.1.1) (overlap r.1.1.1)).take (out r.1.1.1)).getD
          r.1.1.2 [])
      encQJ encBits :=
    ComputableInPolyTime.listGetDWithInput (hmasksQ.comp hq) (hposQ.comp hq) []
  have hwJ : ComputableInPolyTime
      (fun r : ((α × ℕ) × List Bool) × ℕ =>
        ((greedyMasks (seed r.1.1.1) (block r.1.1.1) (overlap r.1.1.1)).take (out r.1.1.1)).getD
          r.2 [])
      encQJ encBits :=
    ComputableInPolyTime.listGetDWithInput (hmasksQ.comp hq) hj []
  have hov : ComputableInPolyTime
      (fun r : ((α × ℕ) × List Bool) × ℕ =>
        restrictMask
          (((greedyMasks (seed r.1.1.1) (block r.1.1.1) (overlap r.1.1.1)).take (out r.1.1.1)).getD
            r.1.1.2 [])
          (((greedyMasks (seed r.1.1.1) (block r.1.1.1) (overlap r.1.1.1)).take (out r.1.1.1)).getD
            r.2 []))
      encQJ encBits :=
    computableInPolyTime_restrictMask_local.comp (hwPos.prod hwJ)
  have hcnt : ComputableInPolyTime
      (fun r : ((α × ℕ) × List Bool) × ℕ =>
        min ((restrictMask
          (((greedyMasks (seed r.1.1.1) (block r.1.1.1) (overlap r.1.1.1)).take (out r.1.1.1)).getD
            r.1.1.2 [])
          (((greedyMasks (seed r.1.1.1) (block r.1.1.1) (overlap r.1.1.1)).take (out r.1.1.1)).getD
            r.2 [])).count true)
          (overlap r.1.1.1))
      encQJ encUnary :=
    ComputableInPolyTime.unary_min'
      (ComputableInPolyTime.bitsCountWithInput hov (.const true))
      ((hoverlap.comp hxQ).comp hq)
  have hcntBudget : PolyBounded (fun r : ((α × ℕ) × List Bool) × ℕ => (encQJ r).length)
      fun r => 2 ^ min ((restrictMask
          (((greedyMasks (seed r.1.1.1) (block r.1.1.1) (overlap r.1.1.1)).take (out r.1.1.1)).getD
            r.1.1.2 [])
          (((greedyMasks (seed r.1.1.1) (block r.1.1.1) (overlap r.1.1.1)).take (out r.1.1.1)).getD
            r.2 [])).count true)
          (overlap r.1.1.1) := by
    have hbQ : PolyBounded (fun r : ((α × ℕ) × List Bool) × ℕ => (encQJ r).length)
        fun r => 2 ^ overlap r.1.1.1 :=
      (hfstB hoverlapBudget).comp (PolyBounded.self.mono fun r => by
        simp only [encQJ, encPair_apply, List.length_append, length_frame]; omega)
    exact hbQ.mono fun r => Nat.pow_le_pow_right two_pos (min_le_right _ _)
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.bitsEnumList_of_polyBounded hcnt hcntBudget) ?_
  have hrep : ComputableInPolyTime
      (fun s : (((α × ℕ) × List Bool) × ℕ) × List Bool => List.replicate (block s.1.1.1.1) false)
      (encPair encQJ encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp (((hblock.comp hxQ).comp hq).comp (.fst _ _))
  have hext1 : ComputableInPolyTime
      (fun s : (((α × ℕ) × List Bool) × ℕ) × List Bool =>
        extendMask
          (restrictMask
            (((greedyMasks (seed s.1.1.1.1) (block s.1.1.1.1) (overlap s.1.1.1.1)).take
              (out s.1.1.1.1)).getD s.1.1.1.2 [])
            (((greedyMasks (seed s.1.1.1.1) (block s.1.1.1.1) (overlap s.1.1.1.1)).take
              (out s.1.1.1.1)).getD s.1.2 []))
          s.2 (List.replicate (block s.1.1.1.1) false))
      (encPair encQJ encBits) encBits :=
    computableInPolyTime_extendMask.comp (((hov.comp (.fst _ _)).prod (.snd _ _)).prod hrep)
  have hext2 : ComputableInPolyTime
      (fun s : (((α × ℕ) × List Bool) × ℕ) × List Bool =>
        extendMask
          (((greedyMasks (seed s.1.1.1.1) (block s.1.1.1.1) (overlap s.1.1.1.1)).take
            (out s.1.1.1.1)).getD s.1.1.1.2 [])
          (extendMask
            (restrictMask
              (((greedyMasks (seed s.1.1.1.1) (block s.1.1.1.1) (overlap s.1.1.1.1)).take
                (out s.1.1.1.1)).getD s.1.1.1.2 [])
              (((greedyMasks (seed s.1.1.1.1) (block s.1.1.1.1) (overlap s.1.1.1.1)).take
                (out s.1.1.1.1)).getD s.1.2 []))
            s.2 (List.replicate (block s.1.1.1.1) false))
          s.1.1.2)
      (encPair encQJ encBits) encBits :=
    computableInPolyTime_extendMask.comp
      (((hwPos.comp (.fst _ _)).prod hext1).prod ((hseedQ.comp hq).comp (.fst _ _)))
  exact computableInPolyTime_restrictMask_local.comp ((hwJ.comp (.fst _ _)).prod hext2)

/-- **Polynomial-time computability of the uniform non-adaptive predictor** when `V` is
polynomial-time, the design parameters are unary polynomial-time, and `2 ^ seed x`, `2 ^ overlap x`
are polynomially bounded. -/
theorem computableInPolyTime_nwUniformPredictor {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    {seed block overlap out : α → ℕ}
    (hseed : ComputableInPolyTime seed enc encUnary)
    (hblock : ComputableInPolyTime block enc encUnary)
    (hoverlap : ComputableInPolyTime overlap enc encUnary)
    (hout : ComputableInPolyTime out enc encUnary)
    (hseedBudget : PolyBounded (fun x => (enc x).length) fun x => 2 ^ seed x)
    (hoverlapBudget : PolyBounded (fun x => (enc x).length) fun x => 2 ^ overlap x) :
    ComputableInPolyTime
      (fun q : ((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool =>
        nwUniformPredictor V q.1.1.1
          ((greedyMasks (seed q.1.1.1) (block q.1.1.1) (overlap q.1.1.1)).take (out q.1.1.1))
          (overlap q.1.1.1) (out q.1.1.1) q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 q.2)
      (encPair (encPair (encPair enc (encPair encUnary (encPair encBool encBits)))
        (encList encBits)) encBits)
      encBool := by
  set encTrial := encPair encUnary (encPair encBool encBits)
  set encP := encPair (encPair (encPair enc encTrial) (encList encBits)) encBits
  have hx : ComputableInPolyTime
      (fun q : ((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool => q.1.1.1)
      encP enc :=
    (ComputableInPolyTime.fst enc encTrial).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have htr : ComputableInPolyTime
      (fun q : ((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool => q.1.1.2)
      encP encTrial :=
    (ComputableInPolyTime.snd enc encTrial).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hpos : ComputableInPolyTime
      (fun q : ((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool => q.1.1.2.1)
      encP encUnary :=
    (ComputableInPolyTime.fst encUnary (encPair encBool encBits)).comp htr
  have hbit : ComputableInPolyTime
      (fun q : ((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool => q.1.1.2.2.1)
      encP encBool :=
    (ComputableInPolyTime.fst encBool encBits).comp
      ((ComputableInPolyTime.snd encUnary (encPair encBool encBits)).comp htr)
  have hpad : ComputableInPolyTime
      (fun q : ((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool => q.1.1.2.2.2)
      encP encBits :=
    (ComputableInPolyTime.snd encBool encBits).comp
      ((ComputableInPolyTime.snd encUnary (encPair encBool encBits)).comp htr)
  have htabs : ComputableInPolyTime
      (fun q : ((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool => q.1.2)
      encP (encList encBits) :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hy : ComputableInPolyTime
      (fun q : ((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool => q.2)
      encP encBits :=
    .snd _ _
  have hxLenLe : ∀ q : ((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool,
      (enc q.1.1.1).length ≤ (encP q).length := fun q => by
    simp only [encP, encPair_apply, List.length_append, length_frame]; omega
  have hmasks : ComputableInPolyTime
      (fun q : ((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool =>
        (greedyMasks (seed q.1.1.1) (block q.1.1.1) (overlap q.1.1.1)).take (out q.1.1.1))
      encP (encList encBits) :=
    ComputableInPolyTime.listTakeWithInput
      (computableInPolyTime_greedyMasks (hseed.comp hx) (hblock.comp hx) (hoverlap.comp hx)
        (hseedBudget.comp (PolyBounded.self.mono hxLenLe)))
      (hout.comp hx)
  have h2a : ComputableInPolyTime
      (fun q : ((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool =>
        2 ^ overlap q.1.1.1)
      encP encUnary :=
    computableInPolyTime_two_pow_unary (hoverlap.comp hx)
      (hoverlapBudget.comp (PolyBounded.self.mono hxLenLe))
  have hinput : ComputableInPolyTime
      (fun q : ((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool =>
        (List.range (out q.1.1.1)).map fun j =>
          if j < q.1.1.2.1 then
            ((q.1.2.getD j []).getD
              (BitString.boundedBinaryValue (2 ^ overlap q.1.1.1)
                (restrictMask
                  (restrictMask
                    (((greedyMasks (seed q.1.1.1) (block q.1.1.1) (overlap q.1.1.1)).take
                      (out q.1.1.1)).getD q.1.1.2.1 [])
                    (((greedyMasks (seed q.1.1.1) (block q.1.1.1) (overlap q.1.1.1)).take
                      (out q.1.1.1)).getD j []))
                  q.2).reverse) false)
          else if j = q.1.1.2.1 then q.1.1.2.2.1
          else q.1.1.2.2.2.getD j false)
      encP encBits := by
    refine ComputableInPolyTime.mapToBitsWithInput
      (ComputableInPolyTime.unary_range' (hout.comp hx)) ?_
    have hq : ComputableInPolyTime
        (fun r : (((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool) × ℕ => r.1)
        (encPair encP encUnary) encP := .fst _ _
    have hj : ComputableInPolyTime
        (fun r : (((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool) × ℕ => r.2)
        (encPair encP encUnary) encUnary := .snd _ _
    have hlt := ComputableInPolyTime.unary_lt' hj (hpos.comp hq)
    have heq := ComputableInPolyTime.decide_eq' hj (hpos.comp hq)
    have hwPos := ComputableInPolyTime.listGetDWithInput (hmasks.comp hq) (hpos.comp hq) []
    have hwJ := ComputableInPolyTime.listGetDWithInput (hmasks.comp hq) hj []
    have hov := computableInPolyTime_restrictMask_local.comp (hwPos.prod hwJ)
    have hres := computableInPolyTime_restrictMask_local.comp (hov.prod (hy.comp hq))
    have hidx := ComputableInPolyTime.bitsBoundedBinaryValueWithInput (h2a.comp hq)
      (ComputableInPolyTime.bitsReverse.comp hres)
    have htabJ := ComputableInPolyTime.listGetDWithInput (htabs.comp hq) hj []
    have hbranch1 := ComputableInPolyTime.bitsGetDWithInput htabJ hidx false
    have hbranch2 := ComputableInPolyTime.ite_decide heq (hbit.comp hq)
      (ComputableInPolyTime.bitsGetDWithInput (hpad.comp hq) hj false)
    exact ComputableInPolyTime.ite_decide hlt hbranch1 hbranch2
  have hVrun : ComputableInPolyTime
      (fun q : ((α × (ℕ × Bool × List Bool)) × List (List Bool)) × List Bool =>
        V (q.1.1.1,
          (List.range (out q.1.1.1)).map fun j =>
            if j < q.1.1.2.1 then
              ((q.1.2.getD j []).getD
                (BitString.boundedBinaryValue (2 ^ overlap q.1.1.1)
                  (restrictMask
                    (restrictMask
                      (((greedyMasks (seed q.1.1.1) (block q.1.1.1) (overlap q.1.1.1)).take
                        (out q.1.1.1)).getD q.1.1.2.1 [])
                      (((greedyMasks (seed q.1.1.1) (block q.1.1.1) (overlap q.1.1.1)).take
                        (out q.1.1.1)).getD j []))
                    q.2).reverse) false)
            else if j = q.1.1.2.1 then q.1.1.2.2.1
            else q.1.1.2.2.2.getD j false))
      encP encBool :=
    hV.comp (hx.prod hinput)
  unfold nwUniformPredictor
  exact ComputableInPolyTime.ite hVrun hbit (ComputableInPolyTime.bool_not.comp hbit)

private theorem length_filter_range_getD (w : List Bool) :
    ((List.range w.length).filter fun idx => w.getD idx false).length = w.count true := by
  induction w with
  | nil => simp
  | cons b ws ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.count_cons]
    have h0 : (b :: ws).getD 0 false = b := rfl
    have hcomp : ((fun idx => (b :: ws).getD idx false) ∘ Nat.succ) =
        fun x => ws.getD x false := by funext x; rfl
    rw [h0, hcomp]
    cases b
    · rw [ite_eq_right Bool.false_ne_true, List.length_map, ih]; rfl
    · rw [ite_eq_left rfl, List.length_cons, List.length_map, ih]; rfl

/-- **Bit-for-bit agreement between `nwUniformPredictor` and `NisanWigderson.trialGuess`**:
for every design given by masks, every hard function `f`, every verifier `V`, every trial `t`, and
every input `y`, the uniform non-adaptive predictor given only `answerQueryTables` agrees
pointwise with `trialGuess`. -/
theorem nwUniformPredictor_eq_trialGuess {ℓ k a m : ℕ} (masks : Fin m → List Bool)
    (length_masks : ∀ i, (masks i).length = ℓ) (count_masks : ∀ i, (masks i).count true = k)
    (overlapCount_masks : ∀ i j, i ≠ j → overlapCount (masks i) (masks j) ≤ a)
    (V : α × List Bool → Bool) (x : α) (f : BooleanFunction k) (test : BooleanFunction m)
    (hVtest : ∀ w : BitString m, V (x, List.ofFn w) = test w)
    (t : Trial ℓ m) (y : BitString k) :
    let D := Design.ofMasks masks length_masks count_masks overlapCount_masks
    let masksList := List.ofFn masks
    let tabs := answerQueryTables (fun q => f (BitString.ofList k q))
      (nwUniformQueryTables masksList k a t.pos (List.ofFn t.seed))
    nwUniformPredictor V x masksList a m t.pos t.bit (List.ofFn t.pad) tabs (List.ofFn y) =
      trialGuess D f test t y := by
  intro D masksList tabs
  have hmaskGet (j : Fin m) : masksList.getD j.val [] = masks j := by
    rw [List.getD_eq_getElem _ _ (by simp [masksList]), List.getElem_ofFn]
  -- Show the `m`-bit string passed to `V` equals the hybrid input of `nextBitGuess`.
  let hyb : BitString m := fun j =>
    if hj : (j : ℕ) < t.pos then
      generator D f (D.extend t.pos y t.seed) j
    else if j = t.pos then t.bit else t.pad j
  have hinput :
      ((List.range m).map fun j : ℕ =>
        if j < (t.pos : ℕ) then
          let ovMask := restrictMask (masksList.getD t.pos []) (masksList.getD j [])
          (tabs.getD j []).getD
            (BitString.boundedBinaryValue (2 ^ a)
              (restrictMask ovMask (List.ofFn y)).reverse) false
        else if j = (t.pos : ℕ) then t.bit
        else (List.ofFn t.pad).getD j false) = List.ofFn hyb := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    have hjm : j < m := by simpa using hj1
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    dsimp only [hyb]
    by_cases hlt : j < (t.pos : ℕ)
    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
      set jFin : Fin m := ⟨j, hjm⟩
      rw [hmaskGet t.pos, hmaskGet jFin]
      set ovMask := restrictMask (masks t.pos) (masks jFin)
      obtain ⟨hovLen, hovGet⟩ :=
        restrictMask_masks_eq_overlap masks length_masks count_masks overlapCount_masks t.pos jFin
      have hovCount : ovMask.count true = #(D.overlap t.pos jFin) := by
        rw [count_true_eq_card_maskBlock_of_length hovLen]
        refine congrArg Finset.card (Finset.ext fun r => ?_)
        simp only [mem_maskBlock, hovGet, decide_eq_true_iff]
        rfl
      have hovLeA : ovMask.count true ≤ a := by
        rw [hovCount]
        exact D.card_overlap_le (Fin.ne_of_gt hlt)
      set d := ovMask.count true
      have hmin : min d a = d := Nat.min_eq_left hovLeA
      -- Build the restricted overlap bits `u` as a `BitString d`.
      have huLen : (restrictMask ovMask (List.ofFn y)).length = d := by
        simp only [restrictMask, List.length_map, length_filter_range_getD, d]
      set u : BitString d := BitString.ofList d (restrictMask ovMask (List.ofFn y))
      have huOfFn : List.ofFn u = restrictMask ovMask (List.ofFn y) :=
        BitString.ofFn_ofList huLen
      have hidxVal : BitString.boundedBinaryValue (2 ^ a)
          (restrictMask ovMask (List.ofFn y)).reverse = (BitString.equivFin d u : ℕ) := by
        rw [← huOfFn, BitString.boundedBinaryValue_eq, BitString.binaryValue_reverse_ofFn,
          Nat.min_eq_right ((BitString.equivFin d u).isLt.le.trans
            (Nat.pow_le_pow_right two_pos hovLeA))]
      have htabsJ : tabs.getD j [] =
          (nwQueryTableAt masksList k a t.pos (List.ofFn t.seed) j).map
            (fun q => f (BitString.ofList k q)) := by
        rw [List.getD_eq_getElem _ _ (by simp [tabs, answerQueryTables, nwUniformQueryTables, hlt])]
        simp [tabs, answerQueryTables, nwUniformQueryTables, List.getElem_map, List.getElem_range]
      rw [hidxVal, htabsJ, nwQueryTableAt, hmaskGet t.pos, hmaskGet jFin]
      have hlenTab : (BitString.equivFin d u : ℕ) <
          (((BitString.enumList (min d a)).map fun u' =>
            restrictMask (masks jFin)
              (extendMask (masks t.pos) (extendMask ovMask u' (List.replicate k false))
                (List.ofFn t.seed))).map (fun q => f (BitString.ofList k q))).length := by
        simp [hmin]
      rw [List.getD_eq_getElem _ _ hlenTab, List.getElem_map, List.getElem_map]
      have henumU : (BitString.enumList (min d a))[(BitString.equivFin d u : ℕ)]'(by simp [hmin]) =
          List.ofFn u := by
        have hcast : ∀ (n : ℕ) (hn : n = d),
            (BitString.enumList n)[(BitString.equivFin d u : ℕ)]'(by simp [hn]) = List.ofFn u := by
          rintro _ rfl
          simp only [BitString.enumList, BitString.enum_eq_ofFn, List.map_ofFn,
            List.getElem_ofFn, Function.comp_apply]
          rw [Fin.eta, Equiv.symm_apply_apply]
        exact hcast (min d a) hmin
      rw [henumU]
      -- Now show `extendMask ovMask (List.ofFn u) (List.replicate k false)` agrees with `y` on
      -- every coordinate in `D.overlap t.pos jFin`.
      set y' : BitString k :=
        BitString.ofList k (extendMask ovMask (List.ofFn u) (List.replicate k false))
      have hy'OfFn : List.ofFn y' = extendMask ovMask (List.ofFn u) (List.replicate k false) :=
        BitString.ofFn_ofList (by rw [length_extendMask, hovLen])
      have hy'Agree : ∀ r ∈ D.overlap t.pos jFin, y' r = y r := by
        intro r hr
        let hD1 := Design.ofMasks (ℓ := k) (n := d) (a := d) (m := 1)
          (fun _ => ovMask) (fun _ => hovLen) (fun _ => rfl)
          (fun _ _ h => absurd (Subsingleton.elim _ _) h)
        have hresEq := ofFn_restrict_ofMasks (ℓ := k) (n := d) (a := d) (m := 1)
          (fun _ => ovMask) (fun _ => hovLen) (fun _ => rfl)
          (fun _ _ h => absurd (Subsingleton.elim _ _) h) 0 y
        have hextEq := ofFn_extend_ofMasks (ℓ := k) (n := d) (a := d) (m := 1)
          (fun _ => ovMask) (fun _ => hovLen) (fun _ => rfl)
          (fun _ _ h => absurd (Subsingleton.elim _ _) h) 0 u
          (fun _ => false)
        have hrepZero : List.ofFn (fun _ : Fin k => false) = List.replicate k false := by
          simp
        rw [hrepZero] at hextEq
        have hy'Eq : y' = hD1.extend 0 u (fun _ => false) :=
          List.ofFn_injective (hy'OfFn.trans hextEq.symm)
        have huEq : u = hD1.restrict 0 y :=
          List.ofFn_injective (huOfFn.trans hresEq.symm)
        have hrMem : r ∈ hD1.block 0 := by
          simp only [hD1, Design.ofMasks, mem_maskBlock, ovMask, hovGet]
          exact decide_eq_true hr
        rw [hy'Eq, huEq]
        simp only [Design.extend, dite_eq_left hrMem, Design.restrict_apply]
        have hcoe : (hD1.block 0).orderEmbOfFin (hD1.card_block 0)
            (((hD1.block 0).orderIsoOfFin (hD1.card_block 0)).symm ⟨r, hrMem⟩) = r := by
          change (((hD1.block 0).orderIsoOfFin (hD1.card_block 0))
            (((hD1.block 0).orderIsoOfFin (hD1.card_block 0)).symm ⟨r, hrMem⟩)).1 = r
          rw [OrderIso.apply_symm_apply]
        rw [hcoe]
      rw [← hy'OfFn,
        ← ofFn_extend_ofMasks masks length_masks count_masks overlapCount_masks t.pos y' t.seed,
        ← ofFn_restrict_ofMasks masks length_masks count_masks overlapCount_masks jFin,
        BitString.ofList_ofFn]
      exact dependsOn_generator_extend D f t.pos jFin t.seed hy'Agree
    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
      by_cases heq : j = (t.pos : ℕ)
      · simp only [heq, ↓reduceIte]
      · have hfin : (⟨j, hjm⟩ : Fin m) ≠ t.pos := fun h => heq (congrArg Fin.val h)
        simp only [heq, hfin, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by simp [hjm]), List.getElem_ofFn]
  rw [nwUniformPredictor, hinput, hVtest hyb, trialGuess, nextBitGuess]
  congr 1

/-! ### Uniform reconstruction dichotomy and almost-all-inputs derandomization -/

/-- The uniform randomized agreement density of `nwUniformPredictor` over uniformly random trials
`t : Trial ℓ m`, for a given verifier `V`, batch sequence `B`, and sign bit `flip`. -/
noncomputable def nwUniformSuccessDens (enc : α ↪ List Bool) (B : List Bool × ℕ → List Bool)
    (seed block overlap out : α → ℕ) (p : Polynomial ℕ) (V : α × List Bool → Bool) (flip : Bool)
    (x : α) (θ : ℝ) : ℝ :=
  let masksList := (greedyMasks (seed x) (block x) (overlap x)).take (out x)
  let Vflip : α × List Bool → Bool := fun z => V (z.1, z.2.take (p.eval (enc z.1).length)) ^^ flip
  (Finset.dens {t : Trial (seed x) (out x) |
    θ ≤ (Finset.dens {y : BitString (block x) |
      nwUniformPredictor Vflip x masksList (overlap x) (out x) t.pos t.bit (List.ofFn t.pad)
        (answerQueryTables (batchBit B (enc x) (block x))
          (nwUniformQueryTables masksList (block x) (overlap x) t.pos (List.ofFn t.seed)))
        (List.ofFn y) = batchFn B (enc x) (block x) y} : ℝ)} : ℝ)

/-- **Uniform non-adaptive reconstruction at one instance**: if `targetedNWGen` fails to `ε`-fool
`V` at instance `x` (with `0 < out x` and `p(|enc x|) ≤ out x ≤ |greedyMasks|`), then for some
sign `flip : Bool`, a uniformly random trial `t : Trial (seed x) (out x)` makes the explicit
polynomial-time uniform non-adaptive predictor `nwUniformPredictor` (using at most
`out x * 2 ^ overlap x` queries from `nwUniformQueryTables`) agree with `batchFn B (enc x)` at
block length `block x` on at least `1 / 2 + ε / (2 * out x)` of inputs with probability at least
`ε / (2 * out x)`. -/
theorem nwUniform_reconstruction_at_instance {B : List Bool × ℕ → List Bool}
    {seed block overlap out : α → ℕ} {p : Polynomial ℕ} {V : α × List Bool → Bool} {ε : ℝ}
    (hε₀ : 0 ≤ ε) {x : α} (houtPos : 0 < out x) (hpOut : p.eval (enc x).length ≤ out x)
    (hlen : out x ≤ (greedyMasks (seed x) (block x) (overlap x)).length)
    (hfail : ¬ TargetedFoolsAt enc (targetedNWGen enc B seed block overlap out) seed p V ε x) :
    ∃ flip : Bool,
      ε / (2 * (out x : ℝ)) ≤
        nwUniformSuccessDens enc B seed block overlap out p V flip x
          (1 / 2 + ε / (2 * (out x : ℝ))) := by
  classical
  set ℓ := seed x
  set k := block x
  set a := overlap x
  set m := out x
  set D := Design.greedy ℓ k a m hlen
  set f := batchFn B (enc x) k
  set test : BooleanFunction m := fun w => V (x, (List.ofFn w).take (p.eval (enc x).length))
  have hnot : ε ≤ |(#{z : BitString ℓ |
        V (x, (targetedNWGen enc B seed block overlap out x (List.ofFn z)).take
          (p.eval (enc x).length)) = true} : ℝ) / 2 ^ ℓ -
      (acceptCount V x (p.eval (enc x).length) : ℝ) / 2 ^ p.eval (enc x).length| :=
    not_lt.1 hfail
  -- Express both probabilities as `realExperiment` and `idealExperiment` of `test`.
  have hreal : ((generator D f).realExperiment (fun y => PMF.pure (test y)) true).toReal =
      (#{z : BitString ℓ | V (x, (targetedNWGen enc B seed block overlap out x (List.ofFn z)).take
        (p.eval (enc x).length)) = true} : ℝ) / 2 ^ ℓ := by
    rw [Generator.toReal_realExperiment_pure, nnratCast_dens]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    exact_mod_cast congrArg Finset.card (filter_congr fun z _ => by
      simp only [test, targetedNWGen_eq_generator hlen z, D, f]; rfl)
  have hideal : (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal =
      (acceptCount V x (p.eval (enc x).length) : ℝ) / 2 ^ p.eval (enc x).length := by
    rw [Generator.toReal_idealExperiment_pure, nnratCast_dens]
    simp only [test, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [BitString.card_filter_take hpOut fun w => V (x, w) = true, acceptCount,
      ← pow_sub_mul_pow 2 hpOut]
    push_cast
    field_simp
  rw [← hreal, ← hideal] at hnot
  -- Choose `flip = false` if `real - ideal ≥ ε`, or `flip = true` if `ideal - real ≥ ε`.
  have hsign : ∃ flip : Bool,
      ε ≤ ((generator D f).realExperiment (fun y => PMF.pure (test y ^^ flip)) true).toReal -
        (Generator.idealExperiment (fun y => PMF.pure (test y ^^ flip)) true).toReal := by
    rcases le_abs.1 hnot with hpos | hneg
    · exact ⟨false, by simpa using hpos⟩
    · refine ⟨true, ?_⟩
      have hnotEq (y : BitString m) : (test y ^^ true) = !test y := by cases test y <;> rfl
      simp only [hnotEq]
      have hr : ((generator D f).realExperiment (fun y => PMF.pure (!test y)) true).toReal =
          1 - ((generator D f).realExperiment (fun y => PMF.pure (test y)) true).toReal := by
        rw [Generator.toReal_realExperiment_pure, Generator.toReal_realExperiment_pure]
        have hsplit : (dens {z : BitString ℓ | test (generator D f z) = true} : ℝ) +
            dens {z : BitString ℓ | (!test (generator D f z)) = true} = 1 := by
          norm_cast
          have h := dens_filter_add_dens_filter_not_eq_dens (s := (univ : Finset (BitString ℓ)))
            fun z => test (generator D f z) = true
          rw [dens_univ] at h
          convert h using 3
          ext z
          simp
        linarith
      have hi : (Generator.idealExperiment (fun y => PMF.pure (!test y)) true).toReal =
          1 - (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal := by
        rw [Generator.toReal_idealExperiment_pure, Generator.toReal_idealExperiment_pure]
        have hsplit : (dens {y : BitString m | test y = true} : ℝ) +
            dens {y : BitString m | (!test y) = true} = 1 := by
          norm_cast
          have h := dens_filter_add_dens_filter_not_eq_dens (s := (univ : Finset (BitString m)))
            fun y => test y = true
          rw [dens_univ] at h
          convert h using 3
          ext y
          simp
        linarith
      linarith
  obtain ⟨flip, hflip⟩ := hsign
  refine ⟨flip, ?_⟩
  have hgood := div_two_mul_le_dens_goodTrials D f (fun y => test y ^^ flip) houtPos hε₀ hflip
  refine hgood.trans_eq ?_
  -- Identify `goodTrials` with `nwUniformSuccessDens` via `nwUniformPredictor_eq_trialGuess`.
  unfold nwUniformSuccessDens
  congr 1
  congr 1
  ext t
  simp only [mem_goodTrials, mem_filter, mem_univ, true_and, trialAgreement]
  -- Unfold `Design.greedy` as `Design.ofMasks` on `(greedyMasks ℓ k a).take m`.
  let masksFun : Fin m → List Bool := fun i => (greedyMasks ℓ k a)[i.val]'(i.isLt.trans_le hlen)
  have hmasksList : List.ofFn masksFun = (greedyMasks ℓ k a).take m := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    simp [masksFun]
  have hlenM : ∀ i, (masksFun i).length = ℓ := fun i =>
    length_of_mem_greedyMasks (List.getElem_mem _)
  have hcntM : ∀ i, (masksFun i).count true = k := fun i =>
    count_of_mem_greedyMasks (List.getElem_mem _)
  have hovM : ∀ i j, i ≠ j → overlapCount (masksFun i) (masksFun j) ≤ a := fun i j hij => by
    have hp := List.pairwise_iff_getElem.1 (pairwise_greedyMasks (ℓ := ℓ) (n := k) (a := a))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · rw [overlapCount_comm]
      exact hp i.val j.val (i.isLt.trans_le hlen) (j.isLt.trans_le hlen) hlt
    · exact hp j.val i.val (j.isLt.trans_le hlen) (i.isLt.trans_le hlen) hgt
  have hDeq : D = Design.ofMasks masksFun hlenM hcntM hovM := rfl
  have hpredEq (y : BitString k) :
      nwUniformPredictor (fun z => V (z.1, z.2.take (p.eval (enc z.1).length)) ^^ flip) x
        ((greedyMasks ℓ k a).take m) a m t.pos t.bit (List.ofFn t.pad)
        (answerQueryTables (batchBit B (enc x) k)
          (nwUniformQueryTables ((greedyMasks ℓ k a).take m) k a t.pos (List.ofFn t.seed)))
        (List.ofFn y) =
      trialGuess D f (fun w => test w ^^ flip) t y := by
    rw [← hmasksList, hDeq]
    have hbatch : answerQueryTables (batchBit B (enc x) k)
        (nwUniformQueryTables (List.ofFn masksFun) k a t.pos (List.ofFn t.seed)) =
        answerQueryTables (fun q => f (BitString.ofList k q))
          (nwUniformQueryTables (List.ofFn masksFun) k a t.pos (List.ofFn t.seed)) := by
      unfold answerQueryTables nwUniformQueryTables
      refine List.map_congr_left fun row hrow => List.map_congr_left fun q hq => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hrow
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
      have hjm : j < m := (List.mem_range.1 hj).trans t.pos.isLt
      have hqLen : (restrictMask ((List.ofFn masksFun).getD j [])
          (extendMask ((List.ofFn masksFun).getD t.pos [])
            (extendMask (restrictMask ((List.ofFn masksFun).getD t.pos [])
              ((List.ofFn masksFun).getD j [])) u (List.replicate k false))
            (List.ofFn t.seed))).length = k := by
        rw [List.getD_eq_getElem _ _ (by simp [hjm]), List.getElem_ofFn]
        simp only [restrictMask, List.length_map, length_filter_range_getD, hcntM]
      simp only [f, batchFn]
      rw [BitString.ofFn_ofList hqLen]
    rw [hbatch]
    exact nwUniformPredictor_eq_trialGuess masksFun hlenM hcntM hovM
      (fun z => V (z.1, z.2.take (p.eval (enc z.1).length)) ^^ flip) x f
      (fun w => test w ^^ flip) (fun _ => rfl) t y
  refine Iff.of_eq (congrArg (fun S : Finset (BitString k) =>
    1 / 2 + ε / (2 * (m : ℝ)) ≤ (Finset.dens S : ℝ)) ?_)
  ext y
  simp only [mem_filter, mem_univ, true_and]
  exact eq_iff_iff.1 (congrArg (· = f y) (hpredEq y)).symm

/-- **Uniform non-black-box reconstruction dichotomy**: for any `Q ∈ PromiseBPP enc` (verified by
`(p, V)`), any polynomial-time batch sequence `B`, and any constant `c > 0`, choosing logarithmic
block length `block x = c * (4 * t |enc x|)` gives an explicit polynomial-time targeted generator
`targetedNWGen` and polynomial-time uniform non-adaptive reconstructor
`(nwUniformQueryTables, nwUniformPredictor)` such that **either**:
1. `Q ∈ PromiseP enc` (via `targetedNWGen` fooling `V` on all sufficiently long inputs), **or**
2. on infinitely many input lengths `N`, some instance `x` of length `N` and sign `flip : Bool`
   enable the uniform polynomial-time non-adaptive reconstructor (making at most
   `out x * 2 ^ overlap x ≤ 2 ^ (block x / (2 * c))` queries) to predict `batchFn B (enc x)` at
   block length `block x` to agreement `≥ 1 / 2 + 1 / (12 * out x)` with probability
   `≥ 1 / (12 * out x)` over a single random trial. -/
theorem nwUniform_reconstruction_dichotomy {Q : PromiseProblem α} {p : Polynomial ℕ}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    (hQ : Q.SolvesWithBoundedError enc p V)
    {B : List Bool × ℕ → List Bool}
    (hB : ComputableInPolyTime B (encPair encBits encUnary) encBits)
    {c : ℕ} (hc : 0 < c) :
    Q ∈ PromiseP enc ∨
    ∃ (seed block overlap out : α → ℕ),
      ComputableInPolyTime seed enc encUnary ∧
      ComputableInPolyTime block enc encUnary ∧
      ComputableInPolyTime overlap enc encUnary ∧
      ComputableInPolyTime out enc encUnary ∧
      PolyBounded (fun x => (enc x).length) (fun x => 2 ^ seed x) ∧
      PolyBounded (fun x => (enc x).length) (fun x => 2 ^ block x) ∧
      PolyBounded (fun x => (enc x).length) (fun x => 2 ^ overlap x) ∧
      (∀ x, 0 < out x ∧ out x * 2 ^ overlap x ≤ 2 ^ (block x / (2 * c))) ∧
      ∃ᶠ N in atTop, ∃ x : α, (enc x).length = N ∧
        ∃ flip : Bool,
          1 / (12 * (out x : ℝ)) ≤
            nwUniformSuccessDens enc B seed block overlap out p V flip x
              (1 / 2 + 1 / (12 * (out x : ℝ))) := by
  set Bound : ℕ → ℕ := fun N => max 1 (p.eval N) + 5 with hBound
  have hBpoly : PolynomiallyBounded Bound := by
    have hmax : PolynomiallyBounded fun N => max 1 (p.eval N) :=
      PolynomiallyBounded.mono (g := fun N => 1 + p.eval N) (by fun_prop)
        (Filter.Eventually.of_forall fun N => by dsimp only; omega)
    simp only [hBound]
    exact hmax.add (.const 5)
  obtain ⟨e, he⟩ := hBpoly.exists_clog_le_mul_log
  set t : ℕ → ℕ := fun N => 3 + (e + 1) * (Nat.log 2 N + 1) with ht
  set b := 2 ^ (8 * c + 1) with hb
  let seed : α → ℕ := fun x => (b + 1) * t (enc x).length
  let block : α → ℕ := fun x => c * (4 * t (enc x).length)
  let overlap : α → ℕ := fun x => t (enc x).length - 1
  let out : α → ℕ := fun x => max 1 (p.eval (enc x).length)
  have hlog2 : ComputableInPolyTime (fun x : α => Nat.log 2 (enc x).length) enc encUnary :=
    ComputableInPolyTime.binary_log_two.comp
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.encoding_length enc))
  have htPoly : ComputableInPolyTime (fun x : α => t (enc x).length) enc encUnary := by
    dsimp only [t]; fun_prop
  have hseedPoly : ComputableInPolyTime seed enc encUnary := by dsimp only [seed]; fun_prop
  have hblockPoly : ComputableInPolyTime block enc encUnary := by dsimp only [block]; fun_prop
  have hoverlapPoly : ComputableInPolyTime overlap enc encUnary := by dsimp only [overlap]; fun_prop
  have houtPoly : ComputableInPolyTime out enc encUnary :=
    ComputableInPolyTime.unary_max' (.const 1)
      ((ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc))
  have hseedBudget : PolyBounded (fun x => (enc x).length) fun x => 2 ^ seed x := by
    dsimp only [seed, t]; growth_poly
  have hblockBudget : PolyBounded (fun x => (enc x).length) fun x => 2 ^ block x := by
    dsimp only [block, t]; growth_poly
  have hoverlapBudget : PolyBounded (fun x => (enc x).length) fun x => 2 ^ overlap x :=
    hseedBudget.mono fun x => Nat.pow_le_pow_right two_pos <| by
      have h1 : 1 ≤ b + 1 := Nat.le_add_left 1 b
      dsimp only [overlap, seed]
      nlinarith [Nat.sub_le (t (enc x).length) 1]
  by_cases hfools : ∀ᶠ N in atTop, ∀ x : α, (enc x).length = N →
      TargetedFoolsAt enc (targetedNWGen enc B seed block overlap out) seed p V (1 / 6) x
  · left
    exact mem_PromiseP_of_isPolyTimeTargetedPRG hV hQ
      ⟨computableInPolyTime_targetedNWGen hB hseedPoly hblockPoly hoverlapPoly houtPoly
        hseedBudget hblockBudget, hseedPoly, hseedBudget, hfools⟩
  · right
    rw [Filter.not_eventually] at hfools
    have hBounds (x : α) :
        out x ≤ (greedyMasks (seed x) (block x) (overlap x)).length ∧
        0 < out x ∧ out x * 2 ^ overlap x ≤ 2 ^ (block x / (2 * c)) := by
      set N := (enc x).length
      set τ := t N with hτ
      have hτ3 : 3 ≤ τ := by simp only [hτ, ht]; omega
      have hBτ : 8 * (out x + 0 + 5) ≤ 2 ^ τ := by
        have h1 : 8 * Bound N ≤ 2 ^ τ := by
          have he1 : e * (Nat.log 2 N + 1) ≤ (e + 1) * (Nat.log 2 N + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_succ e)
          rw [hτ, ht, pow_add]
          exact Nat.mul_le_mul (by norm_num)
            ((Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos ((he N).trans he1)))
        simpa [hBound, out] using h1
      obtain ⟨hlen, -, -⟩ := targetedNW_design_and_size_bounds (Tc := 0) hc hτ3 hBτ
      refine ⟨hlen, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _), ?_⟩
      have hdiv : block x / (2 * c) = 2 * τ := by
        have : block x = (2 * c) * (2 * τ) := by
          dsimp only [block]; rw [← hτ]; ring
        rw [this, Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv]
      have houtLe : out x ≤ 2 ^ τ := by omega
      have hovLe : 2 ^ overlap x ≤ 2 ^ τ :=
        Nat.pow_le_pow_right two_pos (by dsimp only [overlap]; rw [← hτ]; omega)
      calc out x * 2 ^ overlap x ≤ 2 ^ τ * 2 ^ τ := Nat.mul_le_mul houtLe hovLe
        _ = 2 ^ (2 * τ) := by rw [← pow_add, two_mul]
    refine ⟨seed, block, overlap, out, hseedPoly, hblockPoly, hoverlapPoly, houtPoly,
      hseedBudget, hblockBudget, hoverlapBudget, fun x => (hBounds x).2, ?_⟩
    refine hfools.mono fun N hN => ?_
    push Not at hN
    obtain ⟨x, hx, hfail⟩ := hN
    obtain ⟨hlen, houtPos, -⟩ := hBounds x
    have hpOut : p.eval (enc x).length ≤ out x := le_max_right 1 _
    obtain ⟨flip, hdens⟩ := nwUniform_reconstruction_at_instance (ε := 1 / 6) (by norm_num)
      houtPos hpOut hlen hfail
    refine ⟨x, hx, flip, ?_⟩
    have h12 : (1 / 6 : ℝ) / (2 * (out x : ℝ)) = 1 / (12 * (out x : ℝ)) := by ring
    rwa [h12] at hdens

/-- **Purely uniform hardness on almost all inputs collapses `PromiseBPP` to `PromiseP`** (with
zero nonuniform circuits or advice): let `B : List Bool × ℕ → List Bool` be a polynomial-time batch
sequence and `c > 0`. Suppose that for every polynomial-time verifier `V` (coin length `p`) and
every unary polynomial-time parameter schedule `(seed, block, overlap, out)` with polynomially
bounded `2 ^ seed`, `2 ^ block`, `2 ^ overlap` and subexponential query budget
`out x * 2 ^ overlap x ≤ 2 ^ (block x / (2 * c))`, on all sufficiently long instances `x` and
every sign `flip : Bool`, the uniform non-adaptive predictor `nwUniformPredictor` succeeds with
probability strictly below `1 / (12 * out x)`. Then **`PromiseBPP enc = PromiseP enc`**. -/
theorem PromiseBPP_eq_PromiseP_of_uniformAlmostAllHard {B : List Bool × ℕ → List Bool}
    (hB : ComputableInPolyTime B (encPair encBits encUnary) encBits)
    {c : ℕ} (hc : 0 < c)
    (hHard : ∀ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime V (encPair enc encBits) encBool →
      ∀ (seed block overlap out : α → ℕ),
        ComputableInPolyTime seed enc encUnary →
        ComputableInPolyTime block enc encUnary →
        ComputableInPolyTime overlap enc encUnary →
        ComputableInPolyTime out enc encUnary →
        PolyBounded (fun x => (enc x).length) (fun x => 2 ^ seed x) →
        PolyBounded (fun x => (enc x).length) (fun x => 2 ^ block x) →
        PolyBounded (fun x => (enc x).length) (fun x => 2 ^ overlap x) →
        (∀ x, 0 < out x ∧ out x * 2 ^ overlap x ≤ 2 ^ (block x / (2 * c))) →
        ∀ᶠ N in atTop, ∀ x : α, (enc x).length = N → ∀ flip : Bool,
          nwUniformSuccessDens enc B seed block overlap out p V flip x
            (1 / 2 + 1 / (12 * (out x : ℝ))) < 1 / (12 * (out x : ℝ))) :
    PromiseBPP enc = PromiseP enc := by
  refine Set.Subset.antisymm ?_ PromiseP_subset_PromiseBPP
  rintro Q ⟨p, V, hV, hQ⟩
  rcases nwUniform_reconstruction_dichotomy hV hQ hB hc with hP |
    ⟨seed, block, overlap, out, hseed, hblock, hoverlap, hout, hsb, hbb, hob, hq, hfreq⟩
  · exact hP
  · exfalso
    have hev := hHard p V hV seed block overlap out hseed hblock hoverlap hout hsb hbb hob hq
    obtain ⟨N, ⟨x, hx, flip, hge⟩, hlt⟩ := (hfreq.and_eventually hev).exists
    exact (hlt x hx flip).not_ge hge

/-- **Purely uniform hardness on almost all inputs collapses `PromiseMA` to `PromiseNP`**: if
`B` satisfies uniform non-adaptive prediction hardness on instance–witness pairs
`encPair enc encBits`, then `PromiseMA enc = PromiseNP enc`. -/
theorem PromiseMA_eq_PromiseNP_of_uniformAlmostAllHard {B : List Bool × ℕ → List Bool}
    (hB : ComputableInPolyTime B (encPair encBits encUnary) encBits)
    {c : ℕ} (hc : 0 < c)
    (hHard : ∀ (p : Polynomial ℕ) (V : (α × List Bool) × List Bool → Bool),
      ComputableInPolyTime V (encPair (encPair enc encBits) encBits) encBool →
      ∀ (seed block overlap out : α × List Bool → ℕ),
        ComputableInPolyTime seed (encPair enc encBits) encUnary →
        ComputableInPolyTime block (encPair enc encBits) encUnary →
        ComputableInPolyTime overlap (encPair enc encBits) encUnary →
        ComputableInPolyTime out (encPair enc encBits) encUnary →
        PolyBounded (fun x => (encPair enc encBits x).length) (fun x => 2 ^ seed x) →
        PolyBounded (fun x => (encPair enc encBits x).length) (fun x => 2 ^ block x) →
        PolyBounded (fun x => (encPair enc encBits x).length) (fun x => 2 ^ overlap x) →
        (∀ x, 0 < out x ∧ out x * 2 ^ overlap x ≤ 2 ^ (block x / (2 * c))) →
        ∀ᶠ N in atTop, ∀ x : α × List Bool, (encPair enc encBits x).length = N → ∀ flip : Bool,
          nwUniformSuccessDens (encPair enc encBits) B seed block overlap out p V flip x
            (1 / 2 + 1 / (12 * (out x : ℝ))) < 1 / (12 * (out x : ℝ))) :
    PromiseMA enc = PromiseNP enc :=
  PromiseMA_eq_PromiseNP_of_PromiseBPP_subset_PromiseP
    (PromiseBPP_eq_PromiseP_of_uniformAlmostAllHard hB hc hHard).subset

/-- **List-decoding recovery from a failing targeted NW instance**: if `batchFn B (enc x) (block x)`
is the codeword `C.encode msg` of a message `msg` in a list code `C` decoding up to radius
`1 / 2 - ε / (2 * out x)`, and `V` accepts generated outputs with probability at least `ε` more
than uniform strings, then `r` independent uniformly random trials recover `msg` among at most
`r * L` candidates with probability at least `1 - (1 - ε / (2 * out x)) ^ r`. -/
theorem nwUniform_listDecoding_recovery {M : Type*} [DecidableEq M] {L : ℕ}
    {B : List Bool × ℕ → List Bool} {seed block overlap out : α → ℕ}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {ε : ℝ} (hε₀ : 0 ≤ ε)
    {x : α} (houtPos : 0 < out x) (hpOut : p.eval (enc x).length ≤ out x)
    (hlen : out x ≤ (greedyMasks (seed x) (block x) (overlap x)).length)
    (C : ListCode M (Fin (block x) → Bool) Bool L) {msg : M}
    (hcode : C.encode msg = batchFn B (enc x) (block x))
    (hC : C.ListDecodes (1 / 2 - ε / (2 * (out x : ℝ))))
    (hadv : ε ≤ (#{z : BitString (seed x) |
        V (x, (targetedNWGen enc B seed block overlap out x (List.ofFn z)).take
          (p.eval (enc x).length)) = true} : ℝ) / 2 ^ seed x -
      (acceptCount V x (p.eval (enc x).length) : ℝ) / 2 ^ p.eval (enc x).length)
    (r : ℕ) :
    1 - (1 - ε / (2 * (out x : ℝ))) ^ r ≤
      (Finset.dens {ts : Fin r → Trial (seed x) (out x) |
        msg ∈ trialCandidates C (Design.greedy (seed x) (block x) (overlap x) (out x) hlen)
          (C.encode msg) (fun w => V (x, (List.ofFn w).take (p.eval (enc x).length))) ts} : ℝ) := by
  set D := Design.greedy (seed x) (block x) (overlap x) (out x) hlen
  set test : BooleanFunction (out x) := fun w => V (x, (List.ofFn w).take (p.eval (enc x).length))
  have hreal :
      ((generator D (C.encode msg)).realExperiment (fun y => PMF.pure (test y)) true).toReal =
      (#{z : BitString (seed x) |
        V (x, (targetedNWGen enc B seed block overlap out x (List.ofFn z)).take
          (p.eval (enc x).length)) = true} : ℝ) / 2 ^ seed x := by
    rw [Generator.toReal_realExperiment_pure, nnratCast_dens, hcode]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    exact_mod_cast congrArg Finset.card (filter_congr fun z _ => by
      simp only [test, targetedNWGen_eq_generator hlen z, D])
  have hideal : (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal =
      (acceptCount V x (p.eval (enc x).length) : ℝ) / 2 ^ p.eval (enc x).length := by
    rw [Generator.toReal_idealExperiment_pure, nnratCast_dens]
    simp only [test, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [BitString.card_filter_take hpOut fun w => V (x, w) = true, acceptCount,
      ← pow_sub_mul_pow 2 hpOut]
    push_cast
    field_simp
  rw [← hreal, ← hideal] at hadv
  exact one_sub_pow_le_dens_mem_trialCandidates C D test houtPos hε₀ hC hadv r

end UniformNonBlackBoxReconstruction

/-! ## Concrete non-vacuity witnesses and boundary checks -/

section NonVacuityWitnesses

/-- A concrete promise problem on bit strings with a nontrivial off-promise region: yes-instances
are even-length words beginning with `true`, no-instances are even-length words beginning with
`false`, and odd-length words lie strictly outside the promise. -/
def headEvenGapPromise : PromiseProblem (List Bool) where
  yes := {w | w.length % 2 = 0 ∧ w.headD false = true}
  no := {w | w.length % 2 = 0 ∧ w.headD false = false}
  disjoint := Set.disjoint_left.2 fun _ hy hn => Bool.noConfusion (hy.2.symm.trans hn.2)

/-- Boundary witness: odd-length words lie strictly outside the promise of `headEvenGapPromise`. -/
theorem singleton_true_notMem_promise_headEvenGapPromise :
    [true] ∉ headEvenGapPromise.promise := by
  simp [PromiseProblem.promise, headEvenGapPromise]

/-- The deterministic verifier returning the first bit of the instance, ignoring its coins. -/
def headBitVerifier (x : List Bool × List Bool) : Bool :=
  x.1.headD false

private theorem headBitVerifier_eq (x : List Bool × List Bool) :
    headBitVerifier x = x.1.getD 0 false := by
  rcases x with ⟨xs, rs⟩
  cases xs <;> rfl

/-- `headBitVerifier` is computable in polynomial time. -/
theorem computableInPolyTime_headBitVerifier :
    ComputableInPolyTime headBitVerifier (encPair encBits encBits) encBool := by
  have heq : headBitVerifier = fun x : List Bool × List Bool => x.1.getD 0 false :=
    funext headBitVerifier_eq
  rw [heq]
  exact ComputableInPolyTime.bitsGetDWithInput (.fst encBits encBits) (.const 0) false

/-- `headEvenGapPromise` is solved by `headBitVerifier` with bounded error (using 1 random bit)
and therefore belongs to `PromiseBPP`, `PromiseMA`, `PromiseMAOne`, `PromiseAM`, and
`PromiseAMOne`. -/
theorem headEvenGapPromise_mem_promiseClasses :
    headEvenGapPromise ∈ PromiseBPP encBits ∧
    headEvenGapPromise ∈ PromiseMA encBits ∧
    headEvenGapPromise ∈ PromiseMAOne encBits ∧
    headEvenGapPromise ∈ PromiseAM encBits ∧
    headEvenGapPromise ∈ PromiseAMOne encBits := by
  have hBPP : headEvenGapPromise ∈ PromiseBPP encBits := by
    refine ⟨1, headBitVerifier, computableInPolyTime_headBitVerifier, fun w => ?_⟩
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · have hb : w.headD false = true := hw.2
      simp only [BoundedErrorAt, headBitVerifier, Polynomial.eval_one, hb, filter_true, card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
    · have hb : w.headD false = false := hw.2
      simp only [BoundedErrorAt, headBitVerifier, Polynomial.eval_one, hb, filter_true, card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
  have hMA : headEvenGapPromise ∈ PromiseMA encBits := PromiseBPP_subset_PromiseMA hBPP
  have hMAOne : headEvenGapPromise ∈ PromiseMAOne encBits := PromiseMA_eq_PromiseMAOne ▸ hMA
  have hAM : headEvenGapPromise ∈ PromiseAM encBits := PromiseMA_subset_PromiseAM hMA
  have hAMOne : headEvenGapPromise ∈ PromiseAMOne encBits := PromiseAM_eq_PromiseAMOne ▸ hAM
  exact ⟨hBPP, hMA, hMAOne, hAM, hAMOne⟩

/-- Concrete non-vacuity witness for `IsPolyTimeTargetedPRG` and `IsPolyTimeTargetedHSG`: the
constant zero generator on 0-bit seeds fools `headBitVerifier` with error `< 1 / 6` on every
instance, yields a `(1 / 2)`-targeted HSG, and derandomizes `headEvenGapPromise` into `PromiseP`. -/
theorem headBitVerifier_targetedPRG_and_HSG_witness :
    IsPolyTimeTargetedPRG encBits (fun _ _ => [false]) (fun _ => 0) 1 headBitVerifier (1 / 6) ∧
    IsPolyTimeTargetedHSG encBits
      (targetedHSGOfPRG encBits (fun _ _ => [false]) (fun _ => 0) 1)
      (fun _ => 1) headBitVerifier (1 / 2) ∧
    headEvenGapPromise ∈ PromiseP encBits := by
  have hPRG : IsPolyTimeTargetedPRG encBits (fun _ _ => [false]) (fun _ => 0) 1
      headBitVerifier (1 / 6) := by
    refine ⟨.const [false], .const 0, PolyBounded.const 1,
      eventually_atTop.2 ⟨0, fun _ _ w _ => ?_⟩⟩
    rw [TargetedFoolsAt]
    simp only [Polynomial.eval_one, pow_zero, pow_one, acceptCount, headBitVerifier]
    cases w with
    | nil => simp [BitString]
    | cons b bs =>
      cases b
      · simp [BitString]
      · simp only [List.headD_cons, filter_true, card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
        norm_num
  have hHSG : IsPolyTimeTargetedHSG encBits
      (targetedHSGOfPRG encBits (fun _ _ => [false]) (fun _ => 0) 1)
      (fun _ => 1) headBitVerifier (1 / 2) := by
    simpa only [Polynomial.eval_one] using
      hPRG.toTargetedHSG (by norm_num) (fun _ _ _ => by simp)
  have hP : headEvenGapPromise ∈ PromiseP encBits :=
    mem_PromiseP_of_isPolyTimeTargetedPRG computableInPolyTime_headBitVerifier
      (fun w => ⟨fun hw => by
          have hb : w.headD false = true := hw.2
          simp only [BoundedErrorAt, headBitVerifier, Polynomial.eval_one, hb, filter_true,
            card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          norm_num,
        fun hw => by
          have hb : w.headD false = false := hw.2
          simp only [BoundedErrorAt, headBitVerifier, Polynomial.eval_one, hb, filter_true,
            card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          norm_num⟩)
      hPRG
  exact ⟨hPRG, hHSG, hP⟩

/-- Negative boundary witness: the empty candidate list fails `TargetedHitsAt` for the
constant-`true` test on 1-bit strings, confirming `TargetedHitsAt` is non-trivial. -/
theorem not_targetedHitsAt_empty :
    ¬ TargetedHitsAt (fun _ : List Bool => []) (fun _ => 1) (fun _ => true) (1 / 2) [] := by
  rintro ⟨-, hhit⟩
  have hdens : (1 / 2 : ℝ) ≤ (acceptCount (fun _ : List Bool × List Bool => true) [] 1 : ℝ) /
      2 ^ 1 := by
    simp [acceptCount]
    norm_num
  obtain ⟨_, hmem, _⟩ := hhit hdens
  simp at hmem

/-- Concrete polynomial-time batch sequence replicating the first bit of the instance `N` times,
witnessing non-vacuity of `batchFn`, `targetedNWGen`, and `encodedBatch`. -/
def constHeadBatch (p : List Bool × ℕ) : List Bool :=
  List.replicate p.2 (p.1.headD false)

/-- `constHeadBatch` is computable in polynomial time, and its `batchFn` evaluates to the instance's
first bit on every input. -/
theorem constHeadBatch_polyTime_and_batchFn :
    ComputableInPolyTime constHeadBatch (encPair encBits encUnary) encBits ∧
    ∀ (w : List Bool) (k : ℕ) (y : BitString k), batchFn constHeadBatch w k y = w.headD false := by
  refine ⟨?_, fun w k y => ?_⟩
  · have heq : constHeadBatch = fun p : List Bool × ℕ =>
        if p.1.getD 0 false then List.replicate p.2 true else List.replicate p.2 false := by
      funext ⟨xs, n⟩
      cases xs with
      | nil => rfl
      | cons b bs => cases b <;> rfl
    rw [heq]
    exact ComputableInPolyTime.ite
      (ComputableInPolyTime.bitsGetDWithInput (.fst encBits encUnary) (.const 0) false)
      ((ComputableInPolyTime.bitsReplicate true).comp (.snd encBits encUnary))
      ((ComputableInPolyTime.bitsReplicate false).comp (.snd encBits encUnary))
  · rw [batchFn_apply, constHeadBatch,
      List.getD_eq_getElem _ _ (by simp), List.getElem_replicate]

end NonVacuityWitnesses

end Cslib.Complexity
