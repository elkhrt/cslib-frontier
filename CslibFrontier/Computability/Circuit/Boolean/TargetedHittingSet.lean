/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CountingBound
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Derandomization
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Computability.Circuit.Boolean.AtLeast
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.CircuitPRG
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.SeedEnumeration
import CslibFrontier.Computability.Complexity.Classes.BPP.WorstCaseHardness
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Targeted Hitting-Set Generators, Quantified Derandomization, and Uniform Bootstrapping

A *targeted hitting-set generator* (`Cslib.Circuits.Boolean.TargetedHSG`) is parameterized by an
explicit target instance `x : α`: on input `x`, it produces a list of candidate bit strings of
length `outLen x`. Similarly, a *targeted pseudorandom generator*
(`Cslib.Circuits.Boolean.TargetedPRG`) maps seeds of length `seedLen x` to strings of length
`outLen x`, depending explicitly on `x`. Unlike oblivious generators, targeted generators only need
to fool or hit circuits associated with the given instance `x`.

In *quantified derandomization*, a hitting set is asked only to hit circuits whose acceptance set
is very dense—equivalently, circuits having at most `B` rejecting (exceptional) inputs
(`Cslib.Circuits.Boolean.TargetedHSG.IsQuantifiedHittingAt`). When `B` is smaller than the number
of distinct samples, hitting holds trivially by pigeonhole; when the sample count is at most `B`,
a complementary range-avoidance circuit places a sharp lower bound on circuit complexity relative
to the hitting-set size (`Cslib.Circuits.Boolean.exists_circuit_miss_of_finset`). Non-explicitly,
a counting argument over circuits of size at most `s` shows that hitting sets of size
`O(s log (m + s) / d)` exist for circuits with at most `2 ^ (m - d)` exceptional inputs
(`Cslib.Circuits.Boolean.exists_finset_isQuantifiedHittingSet_two_pow_sub`).

Independent-block repetition converts quantified hitting sets tolerating up to
`2 ^ (M - ⌈M ^ (a / (a + 1))⌉)` exceptional inputs into standard `1 / 2`-dense hitting sets with
polynomial blowup (`Cslib.Circuits.Boolean.TargetedHSG.isHittingAt_half_splitBlocks`), and a
two-level shifted-conjunction evaluation converts one-sided or quantified targeted hitting sets
into deterministic deciders for two-sided bounded-error problems
(`Cslib.Circuits.Boolean.PromiseBPP_subset_PromiseP_of_quantifiedTargetedHSG`,
`Cslib.Circuits.Boolean.P_eq_BPP_of_targetedHSG`).

Finally, *uniform hardness-vs-randomness bootstrapping* extracts an explicit avoidance language
`Cslib.Circuits.Boolean.targetedAvoidanceLanguage` from any targeted hitting-set generator `H` on
bit words. Even a mildly nontrivial exponential-time (`2 ^ O(n)`-time) targeted quantified hitting
set succeeding on at least one instance per sufficiently large length forces exponential worst-case
circuit lower bounds in `E` and bootstraps through worst-case-to-average-case hardness encoding
and the Nisan–Wigderson generator to full uniform derandomization `PromiseBPP ⊆ PromiseP` and
`P = BPP` (`Cslib.Circuits.Boolean.P_eq_BPP_of_expTime_targetedHSG`). For polynomial-time targeted
hitting sets, the same avoidance language yields fixed-polynomial lower bounds in `P` and an
unconditional impossibility barrier against hitting superpolynomial-size circuits
(`Cslib.Circuits.Boolean.not_polyTime_targetedHSG_superpoly`). Instance-wise targeted
Nisan–Wigderson generators provide the corresponding per-instance win-win tradeoff between
derandomization and circuit reconstruction (`Cslib.Circuits.Boolean.targetedNWPRG_win_win`).

## Main definitions

* `Cslib.Circuits.Boolean.acceptCard`, `Cslib.Circuits.Boolean.rejectCard`: accepting and
  exceptional (rejecting) input counts of a Boolean function.
* `Cslib.Circuits.Boolean.orRepeat`, `Cslib.Circuits.Boolean.shiftAll`,
  `Cslib.Circuits.Boolean.twoLevelEval`: circuit combinators for independent-block disjunction and
  two-level shifted-conjunction derandomization.
* `Cslib.Circuits.Boolean.TargetedHSG`, `Cslib.Circuits.Boolean.TargetedPRG`: targeted hitting-set
  and pseudorandom generators parameterized by an explicit instance `x`.
* `Cslib.Circuits.Boolean.TargetedHSG.HitsAt`, `Cslib.Circuits.Boolean.TargetedHSG.IsHittingAt`,
  `Cslib.Circuits.Boolean.TargetedHSG.IsQuantifiedHittingAt`,
  `Cslib.Circuits.Boolean.TargetedPRG.FoolsAt`: standard hitting, quantified hitting, and fooling
  predicates at an explicit target instance.
* `Cslib.Circuits.Boolean.hsgDecider`, `Cslib.Circuits.Boolean.twoLevelHsgDecider`: deterministic
  one-sided and two-sided deciders from targeted hitting-set generators.
* `Cslib.Circuits.Boolean.targetedAvoidanceLanguage`: the explicit uniform avoidance language of a
  targeted hitting-set generator on bit words.
* `Cslib.Circuits.Boolean.targetedNWPRG`: the instance-wise targeted Nisan–Wigderson generator.

## Main results

* `Cslib.Circuits.Boolean.TargetedPRG.isHittingAt_toTargetedHSG`,
  `Cslib.Circuits.Boolean.TargetedPRG.isQuantifiedHittingAt_toTargetedHSG`: targeted pseudorandom
  generators induce standard and quantified targeted hitting sets.
* `Cslib.Circuits.Boolean.exists_circuit_miss_of_finset`,
  `Cslib.Circuits.Boolean.TargetedHSG.lt_card_or_lt_size_of_isQuantifiedHittingAt`: range-avoidance
  circuit lower bound and tight size-vs-complexity tradeoff.
* `Cslib.Circuits.Boolean.exists_finset_isQuantifiedHittingSet`,
  `Cslib.Circuits.Boolean.exists_finset_isHittingSet_half`: non-explicit existence of small
  quantified and `1 / 2`-dense hitting sets for size-bounded circuits.
* `Cslib.Circuits.Boolean.TargetedHSG.isHittingAt_half_splitBlocks`: amplification from quantified
  hitting sets to `1 / 2`-dense hitting sets.
* `Cslib.Circuits.Boolean.PromiseRP_subset_PromiseP_of_targetedHSG`,
  `Cslib.Circuits.Boolean.PromiseBPP_subset_PromiseP_of_quantifiedTargetedHSG`,
  `Cslib.Circuits.Boolean.P_eq_BPP_of_targetedHSG`,
  `Cslib.Circuits.Boolean.P_eq_BPP_of_targetedPRG`: uniform polynomial-time derandomization of
  `PromiseRP`, `RP`, `PromiseBPP`, and `BPP` from targeted generators.
* `Cslib.Circuits.Boolean.exists_mem_E_two_pow_le_complexity_of_targetedHSG`,
  `Cslib.Circuits.Boolean.PromiseBPP_subset_PromiseP_of_expTime_targetedHSG`,
  `Cslib.Circuits.Boolean.P_eq_BPP_of_expTime_targetedHSG`,
  `Cslib.Circuits.Boolean.P_eq_BPP_of_expTime_targetedHSG_half`: uniform bootstrapping from mildly
  nontrivial exponential-time targeted hitting sets to exponential circuit lower bounds in `E` and
  full derandomization `P = BPP`.
* `Cslib.Circuits.Boolean.exists_mem_E_not_mem_PPoly_of_targetedHSG`,
  `Cslib.Circuits.Boolean.exists_mem_P_not_mem_SIZE_of_polyTime_targetedHSG`,
  `Cslib.Circuits.Boolean.not_polyTime_targetedHSG_superpoly`: uniform circuit lower bounds in `E`
  and `P` and impossibility of polynomial-time targeted hitting sets for superpolynomial circuits.
* `Cslib.Circuits.Boolean.targetedNWPRG_win_win`: instance-wise targeted hardness-vs-randomness
  win-win theorem.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Finset Filter Cslib.Circuits Cslib.Complexity Cslib.Crypto.PRG
  Cslib.Crypto.PRG.NisanWigderson Turing.MultiTapeTM

/-! ### : Acceptance and rejection counts, shifting, and circuit combinators -/

section CountsAndCombinators

variable {m : ℕ}

/-- The number of accepting inputs (`f y = true`) of a Boolean function on `m` bits. -/
def acceptCard (f : BooleanFunction m) : ℕ :=
  #{y : BitString m | f y = true}

/-- The number of exceptional (rejecting) inputs (`f y = false`) of a Boolean function on
`m` bits. -/
def rejectCard (f : BooleanFunction m) : ℕ :=
  #{y : BitString m | f y = false}

/-- Accepting and rejecting inputs partition the Boolean hypercube `{0, 1} ^ m`. -/
theorem acceptCard_add_rejectCard (f : BooleanFunction m) :
    acceptCard f + rejectCard f = 2 ^ m := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (BitString m)))
    fun y => f y = true
  simpa only [acceptCard, rejectCard, Bool.not_eq_true, card_univ, BitString.card] using h

/-- The accepting count of a negated Boolean function equals the rejecting count of the original. -/
@[simp]
theorem acceptCard_not (f : BooleanFunction m) :
    acceptCard (fun y => !f y) = rejectCard f := by
  simp only [acceptCard, rejectCard, Bool.not_eq_true']

/-- The rejecting count of a negated Boolean function equals the accepting count of the original. -/
@[simp]
theorem rejectCard_not (f : BooleanFunction m) :
    rejectCard (fun y => !f y) = acceptCard f := by
  simp only [acceptCard, rejectCard, Bool.not_eq_false']

/-- Shifting inputs by XOR with a fixed mask `u` preserves the accepting count. -/
theorem acceptCard_shift (f : BooleanFunction m) (u : BitString m) :
    acceptCard (fun y => f (y + u)) = acceptCard f := by
  let e : BitString m ≃ BitString m :=
    { toFun := fun y => y + u
      invFun := fun y => y + u
      left_inv := fun y => by funext i; simp only [Pi.add_apply]; cases y i <;> cases u i <;> rfl
      right_inv := fun y => by funext i; simp only [Pi.add_apply]; cases y i <;> cases u i <;> rfl }
  exact card_equiv e fun y => by simp only [mem_filter, mem_univ, true_and, e, Equiv.coe_fn_mk]

/-- Shifting inputs by XOR with a fixed mask `u` preserves the rejecting count. -/
theorem rejectCard_shift (f : BooleanFunction m) (u : BitString m) :
    rejectCard (fun y => f (y + u)) = rejectCard f := by
  have h1 := acceptCard_add_rejectCard (fun y => f (y + u))
  have h2 := acceptCard_add_rejectCard f
  rw [acceptCard_shift] at h1
  omega

/-- Adding a fixed bit-string mask `u` to the inputs of a Boolean function costs at most `m`
negation gates. -/
theorem complexity_shift_le (f : BooleanFunction m) (u : BitString m) :
    complexity interpretation (single fun y => f (y + u)) ≤
      complexity interpretation (single f) + m := by
  have hcoord (i : Fin m) :
      complexity interpretation (single fun y : BitString m => (y + u) i) ≤ 1 := by
    cases hui : u i
    · have heq : (fun y : BitString m => (y + u) i) = fun y => y i := by
        funext y; simp only [Pi.add_apply, hui]; cases y i <;> rfl
      rw [heq, complexity_single_proj]
      exact Nat.zero_le 1
    · have heq : (fun y : BitString m => (y + u) i) = fun y => !y i := by
        funext y; simp only [Pi.add_apply, hui]; cases y i <;> rfl
      rw [heq]
      exact (complexity_not_le _).trans (by rw [complexity_single_proj])
  have hmask : complexity interpretation (fun y : BitString m => y + u) ≤ m := by
    refine (complexity_pi_le (I := interpretation)
      (fun (i : Fin m) (y : BitString m) => (y + u) i)).trans ?_
    calc ∑ i : Fin m, complexity interpretation (single fun y : BitString m => (y + u) i)
        ≤ ∑ _i : Fin m, 1 := sum_le_sum fun i _ => hcoord i
      _ = m := by simp
  have hcomp := complexity_comp_le (I := interpretation) (fun y : BitString m => y + u) (single f)
  change complexity interpretation (single fun y => f (y + u)) ≤ _ at hcomp
  omega

/-- Bounded disjunction over a finite index set costs at most `#S * (c + 1) + 1` gates. -/
private theorem complexity_exists_finset_le {ι : Type*} {N c : ℕ}
    (S : Finset ι) (F : ι → BooleanFunction N)
    (hF : ∀ i ∈ S, complexity interpretation (single (F i)) ≤ c) :
    complexity interpretation (single fun x => decide (∃ i ∈ S, F i x = true)) ≤
      #S * (c + 1) + 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, false_and, exists_false, decide_false, card_empty, zero_mul, zero_add]
    rw [complexity_const]
  | @insert a S ha ih =>
    have heq : (fun x => decide (∃ i ∈ insert a S, F i x = true)) =
        fun x => F a x || decide (∃ i ∈ S, F i x = true) := by
      funext x
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, mem_insert, exists_eq_or_imp, Bool.or_eq_true]
    rw [heq, card_insert_of_notMem ha]
    have ha' := hF a (mem_insert_self a S)
    have hS' := ih fun i hi => hF i (mem_insert_of_mem hi)
    have hor := complexity_or_le (F a) (fun x => decide (∃ i ∈ S, F i x = true))
    calc complexity interpretation (single fun x => F a x || decide (∃ i ∈ S, F i x = true))
        ≤ complexity interpretation (single (F a)) +
            complexity interpretation (single fun x => decide (∃ i ∈ S, F i x = true)) + 1 := hor
      _ ≤ c + (#S * (c + 1) + 1) + 1 := by omega
      _ = (#S + 1) * (c + 1) + 1 := by ring

/-- The `k`-fold independent-block disjunction of `f : BooleanFunction m` on `k * m` bits: accepts
if and only if at least one of the `k` disjoint `m`-bit blocks is accepted by `f`. -/
def orRepeat (f : BooleanFunction m) (k : ℕ) : BooleanFunction (k * m) :=
  fun y => decide (∃ i : Fin k, f (BitString.block y i) = true)

/-- `orRepeat f k` accepts `y` if and only if `f` accepts some block of `y`. -/
@[simp]
theorem orRepeat_eq_true_iff (f : BooleanFunction m) (k : ℕ) (y : BitString (k * m)) :
    orRepeat f k y = true ↔ ∃ i : Fin k, f (BitString.block y i) = true := by
  simp only [orRepeat, decide_eq_true_eq]

/-- The exceptional inputs of `orRepeat f k` are those whose blocks are all rejected by `f`, so
their count is `(rejectCard f) ^ k`. -/
theorem rejectCard_orRepeat (f : BooleanFunction m) (k : ℕ) :
    rejectCard (orRepeat f k) = rejectCard f ^ k := by
  rw [rejectCard, rejectCard, ← BitString.card_filter_forall_block k m fun s => f s = false]
  refine congrArg Finset.card (Finset.filter_congr fun y _ => ?_)
  simp only [orRepeat, decide_eq_false_iff_not, not_exists, Bool.not_eq_true]

/-- The `k`-fold independent-block disjunction of `f` costs at most `k * (C(f) + 1) + 1` gates. -/
theorem complexity_orRepeat_le (f : BooleanFunction m) (k : ℕ) :
    complexity interpretation (single (orRepeat f k)) ≤
      k * (complexity interpretation (single f) + 1) + 1 := by
  have hle := complexity_exists_finset_le (c := complexity interpretation (single f))
    (univ : Finset (Fin k)) (fun i y => f (BitString.block y i)) fun i _ => by
      have hblock : (single fun y : BitString (k * m) => f (BitString.block y i)) =
          single f ∘ fun y => y ∘ fun j : Fin m => finProdFinEquiv (i, j) := rfl
      rw [hblock]
      exact (complexity_comp_le _ _).trans (by rw [complexity_wiring, zero_add])
  rw [card_univ, Fintype.card_fin] at hle
  refine (le_of_eq (congrArg (fun g => complexity interpretation (single g)) ?_)).trans hle
  funext y
  rw [Bool.eq_iff_iff]
  simp only [orRepeat_eq_true_iff, decide_eq_true_eq, mem_univ, true_and]

/-- The shifted conjunction over a list `H` of masks: accepts a shift `u` if and only if
`f (y + u) = true` for every `y ∈ H`. -/
def shiftAll (f : BooleanFunction m) (H : List (BitString m)) : BooleanFunction m :=
  fun u => H.all fun y => f (y + u)

/-- `shiftAll f H` accepts `u` if and only if `f (y + u) = true` for every `y ∈ H`. -/
@[simp]
theorem shiftAll_eq_true_iff (f : BooleanFunction m) (H : List (BitString m)) (u : BitString m) :
    shiftAll f H u = true ↔ ∀ y ∈ H, f (y + u) = true := by
  simp only [shiftAll, List.all_eq_true]

/-- By the union bound and shift invariance, `shiftAll f H` has at most `H.length * rejectCard f`
exceptional inputs. -/
theorem rejectCard_shiftAll_le (f : BooleanFunction m) (H : List (BitString m)) :
    rejectCard (shiftAll f H) ≤ H.length * rejectCard f := by
  classical
  have hsub : (univ.filter fun u : BitString m => shiftAll f H u = false) ⊆
      H.toFinset.biUnion fun y => univ.filter fun u : BitString m => f (y + u) = false := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and, shiftAll, List.all_eq_false] at hu
    obtain ⟨y, hy, hfy⟩ := hu
    exact mem_biUnion.2 ⟨y, List.mem_toFinset.2 hy,
      mem_filter.2 ⟨mem_univ u, Bool.eq_false_iff.2 hfy⟩⟩
  calc rejectCard (shiftAll f H)
      ≤ #(H.toFinset.biUnion fun y => univ.filter fun u : BitString m => f (y + u) = false) :=
        card_le_card hsub
    _ ≤ ∑ y ∈ H.toFinset, #{u : BitString m | f (y + u) = false} := card_biUnion_le
    _ = ∑ _y ∈ H.toFinset, rejectCard f := by
        refine sum_congr rfl fun y _ => ?_
        rw [← rejectCard_shift f y, rejectCard]
        exact congrArg Finset.card (Finset.filter_congr fun u _ => by rw [add_comm])
    _ = #H.toFinset * rejectCard f := by rw [sum_const, smul_eq_mul]
    _ ≤ H.length * rejectCard f := Nat.mul_le_mul_right _ (List.toFinset_card_le H)

/-- The shifted conjunction `shiftAll f H` has circuit complexity at most
`H.length * (C(f) + m + 1) + 1`. -/
theorem complexity_shiftAll_le (f : BooleanFunction m) (H : List (BitString m)) :
    complexity interpretation (single (shiftAll f H)) ≤
      H.length * (complexity interpretation (single f) + m + 1) + 1 := by
  induction H with
  | nil =>
    have hconst : shiftAll f [] = fun _ => true := rfl
    rw [hconst, complexity_const]
    omega
  | cons y ys ih =>
    have hcons : shiftAll f (y :: ys) = fun u => f (y + u) && shiftAll f ys u := rfl
    have hcomm : (fun u : BitString m => f (y + u)) = fun u => f (u + y) := by
      funext u; rw [add_comm]
    have hy : complexity interpretation (single fun u : BitString m => f (y + u)) ≤
        complexity interpretation (single f) + m := hcomm ▸ complexity_shift_le f y
    have hand := complexity_and_le (fun u : BitString m => f (y + u)) (shiftAll f ys)
    rw [hcons, List.length_cons]
    calc complexity interpretation (single fun u => f (y + u) && shiftAll f ys u)
        ≤ complexity interpretation (single fun u => f (y + u)) +
            complexity interpretation (single (shiftAll f ys)) + 1 := hand
      _ ≤ (complexity interpretation (single f) + m) +
            (ys.length * (complexity interpretation (single f) + m + 1) + 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add hy ih) 1
      _ = (ys.length + 1) * (complexity interpretation (single f) + m + 1) + 1 := by ring

/-- Two-level shifted-conjunction evaluation of `f` over sample lists `H₁` and `H₂`: returns `true`
if and only if some shift `u ∈ H₂` makes `f (y + u) = true` for all `y ∈ H₁`. -/
def twoLevelEval (f : BooleanFunction m) (H₁ H₂ : List (BitString m)) : Bool :=
  H₂.any fun u => H₁.all fun y => f (y + u)

/-- Unfolding characterization of `twoLevelEval`. -/
theorem twoLevelEval_eq_true_iff (f : BooleanFunction m) (H₁ H₂ : List (BitString m)) :
    twoLevelEval f H₁ H₂ = true ↔ ∃ u ∈ H₂, ∀ y ∈ H₁, f (y + u) = true := by
  simp only [twoLevelEval, List.any_eq_true, List.all_eq_true]

end CountsAndCombinators

/-! ### : Targeted hitting-set generators and targeted pseudorandom generators -/

/-- A *targeted hitting-set generator* parameterized by an explicit instance `x : α`. For each
instance `x`, it chooses an output length `outLen x` and emits a list `samples x` of candidate bit
strings of length `outLen x`. -/
structure TargetedHSG (α : Type*) where
  /-- Output bit length at target instance `x`. -/
  outLen : α → ℕ
  /-- Candidate bit strings produced for target instance `x`. -/
  samples : ∀ x : α, List (BitString (outLen x))

/-- A *targeted pseudorandom generator* parameterized by an explicit instance `x : α`. For each
instance `x`, it maps seeds of length `seedLen x` to strings of length `outLen x`. -/
structure TargetedPRG (α : Type*) where
  /-- Seed bit length at target instance `x`. -/
  seedLen : α → ℕ
  /-- Output bit length at target instance `x`. -/
  outLen : α → ℕ
  /-- Seed evaluation map at target instance `x`. -/
  eval : ∀ x : α, BitString (seedLen x) → BitString (outLen x)

namespace TargetedHSG

variable {α : Type*}

/-- The finite set of distinct candidate strings emitted by `H` at target `x`. -/
noncomputable def image (H : TargetedHSG α) (x : α) : Finset (BitString (H.outLen x)) := by
  classical exact (H.samples x).toFinset

/-- Membership in `H.image x` agrees with membership in `H.samples x`. -/
@[simp]
theorem mem_image {H : TargetedHSG α} {x : α} {y : BitString (H.outLen x)} :
    y ∈ H.image x ↔ y ∈ H.samples x := by
  classical simp only [image, List.mem_toFinset]

/-- The number of distinct candidates is at most the list length. -/
theorem card_image_le_length (H : TargetedHSG α) (x : α) :
    (H.image x).card ≤ (H.samples x).length := by
  classical exact List.toFinset_card_le (H.samples x)

/-- Serializing the candidate strings at target `x` as a list of bit lists. -/
def toWordLists (H : TargetedHSG α) (x : α) : List (List Bool) :=
  (H.samples x).map List.ofFn

/-- Every serialized candidate word at target `x` has length `H.outLen x`. -/
theorem length_of_mem_toWordLists {H : TargetedHSG α} {x : α} {w : List Bool}
    (hw : w ∈ H.toWordLists x) : w.length = H.outLen x := by
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hw
  exact List.length_ofFn

/-- The number of serialized candidate words equals the number of samples. -/
@[simp]
theorem length_toWordLists (H : TargetedHSG α) (x : α) :
    (H.toWordLists x).length = (H.samples x).length :=
  List.length_map _

/-- Lifting an oblivious hitting-set family indexed by a length parameter `len : α → ℕ` to a
targeted hitting-set generator. -/
def ofOblivious (len : α → ℕ) (m : ℕ → ℕ) (S : ∀ n, List (BitString (m n))) : TargetedHSG α where
  outLen x := m (len x)
  samples x := S (len x)

/-- Prefix truncation of a targeted hitting-set generator to shorter lengths `m' x ≤ H.outLen x`. -/
def take (H : TargetedHSG α) (m' : α → ℕ) (hm : ∀ x, m' x ≤ H.outLen x) : TargetedHSG α where
  outLen := m'
  samples x := (H.samples x).map fun y i => y (Fin.castLE (hm x) i)

/-- The exhaustive targeted hitting-set generator enumerating all `2 ^ m x` strings of length
`m x`. -/
def full (m : α → ℕ) : TargetedHSG α where
  outLen := m
  samples x := BitString.enum (m x)

/-- `H` *hits* the Boolean function `f` at target instance `x` if some sample of `H` on `x` is
accepted by `f`. -/
def HitsAt (H : TargetedHSG α) (x : α) (f : BooleanFunction (H.outLen x)) : Prop :=
  ∃ y ∈ H.samples x, f y = true

/-- `H` is a `(s, δ)`-hitting-set generator at target `x` if it hits every Boolean function on
`H.outLen x` bits of De Morgan circuit complexity at most `s` whose acceptance density is at least
`δ`. -/
def IsHittingAt (H : TargetedHSG α) (x : α) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ f : BooleanFunction (H.outLen x),
    complexity interpretation (single f) ≤ s →
    δ ≤ (acceptCard f : ℝ) / 2 ^ H.outLen x →
    H.HitsAt x f

/-- `H` is a *quantified* `(s, B)`-hitting-set generator at target `x` if it hits every Boolean
function on `H.outLen x` bits of De Morgan circuit complexity at most `s` having at most `B`
exceptional (rejecting) inputs. -/
def IsQuantifiedHittingAt (H : TargetedHSG α) (x : α) (s B : ℕ) : Prop :=
  ∀ f : BooleanFunction (H.outLen x),
    complexity interpretation (single f) ≤ s →
    rejectCard f ≤ B →
    H.HitsAt x f

/-- Monotonicity of `IsHittingAt`: smaller circuit size or larger density threshold is easier to
hit. -/
theorem IsHittingAt.mono {H : TargetedHSG α} {x : α} {s s' : ℕ} {δ δ' : ℝ}
    (h : H.IsHittingAt x s δ) (hs : s' ≤ s) (hδ : δ ≤ δ') : H.IsHittingAt x s' δ' :=
  fun f hf hd => h f (hf.trans hs) (hδ.trans hd)

/-- Monotonicity of `IsQuantifiedHittingAt`: smaller circuit size or fewer exceptional inputs is
easier to hit. -/
theorem IsQuantifiedHittingAt.mono {H : TargetedHSG α} {x : α} {s s' B B' : ℕ}
    (h : H.IsQuantifiedHittingAt x s B) (hs : s' ≤ s) (hB : B' ≤ B) :
    H.IsQuantifiedHittingAt x s' B' :=
  fun f hf hrej => h f (hf.trans hs) (hrej.trans hB)

/-- Exact threshold bridge: a standard `δ`-hitting set at target `x` is a quantified hitting set
for every exception bound `B` satisfying `δ ≤ 1 - B / 2 ^ m`. -/
theorem isQuantifiedHittingAt_of_isHittingAt {H : TargetedHSG α} {x : α} {s B : ℕ} {δ : ℝ}
    (h : H.IsHittingAt x s δ) (hB : δ + (B : ℝ) / 2 ^ H.outLen x ≤ 1) :
    H.IsQuantifiedHittingAt x s B := by
  intro f hf hrej
  refine h f hf ?_
  have hsum : (acceptCard f : ℝ) + (rejectCard f : ℝ) = 2 ^ H.outLen x := by
    exact_mod_cast acceptCard_add_rejectCard f
  have hpos : (0 : ℝ) < 2 ^ H.outLen x := by positivity
  have hrejR : (rejectCard f : ℝ) ≤ B := by exact_mod_cast hrej
  have hdiv : (rejectCard f : ℝ) / 2 ^ H.outLen x ≤ (B : ℝ) / 2 ^ H.outLen x :=
    div_le_div_of_nonneg_right hrejR hpos.le
  have hsplit : (acceptCard f : ℝ) / 2 ^ H.outLen x + (rejectCard f : ℝ) / 2 ^ H.outLen x = 1 := by
    rw [← add_div, hsum, div_self hpos.ne']
  linarith

/-- Exact converse threshold bridge: a quantified hitting set with exception bound `B` is a
`δ`-hitting set whenever `(1 - δ) * 2 ^ m ≤ B`. -/
theorem isHittingAt_of_isQuantifiedHittingAt {H : TargetedHSG α} {x : α} {s B : ℕ} {δ : ℝ}
    (h : H.IsQuantifiedHittingAt x s B) (hB : (1 - δ) * 2 ^ H.outLen x ≤ B) :
    H.IsHittingAt x s δ := by
  intro f hf hd
  refine h f hf ?_
  have hsum : (acceptCard f : ℝ) + (rejectCard f : ℝ) = 2 ^ H.outLen x := by
    exact_mod_cast acceptCard_add_rejectCard f
  have hpos : (0 : ℝ) < 2 ^ H.outLen x := by positivity
  have hacc : δ * 2 ^ H.outLen x ≤ acceptCard f := (le_div_iff₀ hpos).1 hd
  have hrej : (rejectCard f : ℝ) ≤ B := by linarith
  exact_mod_cast hrej

/-- Prefix truncation preserves quantified hitting with zero gate overhead and scaled exception
bound `B * 2 ^ (H.outLen x - m' x)`. -/
theorem isQuantifiedHittingAt_take {H : TargetedHSG α} {m' : α → ℕ}
    (hm : ∀ x, m' x ≤ H.outLen x) {x : α} {s B : ℕ}
    (h : H.IsQuantifiedHittingAt x s (B * 2 ^ (H.outLen x - m' x))) :
    (H.take m' hm).IsQuantifiedHittingAt x s B := by
  intro g hg hrej
  let f : BooleanFunction (H.outLen x) := fun y => g fun i => y (Fin.castLE (hm x) i)
  have hf_comp : complexity interpretation (single f) ≤ s := by
    have hcomp := complexity_comp_le (I := interpretation)
      (fun y : BitString (H.outLen x) => y ∘ Fin.castLE (hm x)) (single g)
    rw [complexity_wiring, zero_add] at hcomp
    exact hcomp.trans hg
  have hf_rej : rejectCard f = rejectCard g * 2 ^ (H.outLen x - m' x) := by
    let g' : BooleanFunction (m' x) := g
    have htake := BitString.card_filter_take (hm x) fun w =>
      g' (BitString.ofList (m' x) w) = false
    have hcongr1 : #{y : BitString (H.outLen x) | f y = false} =
        #{y : Fin (H.outLen x) → Bool | g' (BitString.ofList (m' x) ((List.ofFn y).take (m' x))) =
          false} := by
      refine congrArg Finset.card (Finset.filter_congr fun y _ => ?_)
      have harg : BitString.ofList (m' x) ((List.ofFn y).take (m' x)) =
          fun i => y (Fin.castLE (hm x) i) := by
        rw [BitString.ofList_take]
        funext i
        have hi : i.val < H.outLen x := lt_of_lt_of_le i.isLt (hm x)
        simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi,
          dite_true, Option.getD_some, Fin.castLE]
      rw [harg]
      rfl
    have hcongr2 : #{r : Fin (m' x) → Bool | g' (BitString.ofList (m' x) (List.ofFn r)) = false} =
        rejectCard g := by
      change _ = rejectCard g'
      rw [rejectCard]
      exact congrArg Finset.card (Finset.filter_congr fun r _ => by
        rw [BitString.ofList_ofFn (bits := r)])
    rw [rejectCard, hcongr1, htake, hcongr2, Nat.mul_comm]
  obtain ⟨y, hy, hfy⟩ := h f hf_comp (hf_rej ▸ Nat.mul_le_mul_right _ hrej)
  exact ⟨fun i => y (Fin.castLE (hm x) i), List.mem_map.2 ⟨y, hy, rfl⟩, hfy⟩

/-- Prefix truncation preserves standard `δ`-hitting with zero gate overhead. -/
theorem isHittingAt_take {H : TargetedHSG α} {m' : α → ℕ} (hm : ∀ x, m' x ≤ H.outLen x)
    {x : α} {s : ℕ} {δ : ℝ} (h : H.IsHittingAt x s δ) :
    (H.take m' hm).IsHittingAt x s δ := by
  intro g hg hd
  let f : BooleanFunction (H.outLen x) := fun y => g fun i => y (Fin.castLE (hm x) i)
  have hf_comp : complexity interpretation (single f) ≤ s := by
    have hcomp := complexity_comp_le (I := interpretation)
      (fun y : BitString (H.outLen x) => y ∘ Fin.castLE (hm x)) (single g)
    rw [complexity_wiring, zero_add] at hcomp
    exact hcomp.trans hg
  have hf_acc : acceptCard f = 2 ^ (H.outLen x - m' x) * acceptCard g := by
    let g' : BooleanFunction (m' x) := g
    have htake := BitString.card_filter_take (hm x) fun w =>
      g' (BitString.ofList (m' x) w) = true
    have hcongr1 : #{y : BitString (H.outLen x) | f y = true} =
        #{y : Fin (H.outLen x) → Bool | g' (BitString.ofList (m' x) ((List.ofFn y).take (m' x))) =
          true} := by
      refine congrArg Finset.card (Finset.filter_congr fun y _ => ?_)
      have harg : BitString.ofList (m' x) ((List.ofFn y).take (m' x)) =
          fun i => y (Fin.castLE (hm x) i) := by
        rw [BitString.ofList_take]
        funext i
        have hi : i.val < H.outLen x := lt_of_lt_of_le i.isLt (hm x)
        simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi,
          dite_true, Option.getD_some, Fin.castLE]
      rw [harg]
      rfl
    have hcongr2 : #{r : Fin (m' x) → Bool | g' (BitString.ofList (m' x) (List.ofFn r)) = true} =
        acceptCard g := by
      change _ = acceptCard g'
      rw [acceptCard]
      exact congrArg Finset.card (Finset.filter_congr fun r _ => by
        rw [BitString.ofList_ofFn (bits := r)])
    rw [acceptCard, hcongr1, htake, hcongr2]
  have hdens : (acceptCard f : ℝ) / 2 ^ H.outLen x = (acceptCard g : ℝ) / 2 ^ m' x := by
    rw [hf_acc, ← pow_sub_mul_pow 2 (hm x)]
    push_cast
    field_simp
  obtain ⟨y, hy, hfy⟩ := h f hf_comp (hdens ▸ hd)
  exact ⟨fun i => y (Fin.castLE (hm x) i), List.mem_map.2 ⟨y, hy, rfl⟩, hfy⟩

/-- The exhaustive generator hits every non-identically-false Boolean function (i.e., every
function with fewer than `2 ^ m x` exceptional inputs). -/
theorem isQuantifiedHittingAt_full (m : α → ℕ) (x : α) (s B : ℕ) (hB : B < 2 ^ m x) :
    (TargetedHSG.full m).IsQuantifiedHittingAt x s B := by
  intro f _ hrej
  have hacc : 0 < acceptCard f := by
    have hsum : acceptCard f + rejectCard f = 2 ^ m x := acceptCard_add_rejectCard f
    omega
  obtain ⟨y, hy⟩ := card_pos.1 hacc
  exact ⟨y, BitString.mem_enum (m x) y, (mem_filter.1 hy).2⟩

/-- Parametrizing a family of targeted hitting-set generators `H : ℕ → ℕ → TargetedHSG α` along
instance-dependent output-length and size schedules `M, s : α → ℕ`. -/
def param (H : ℕ → ℕ → TargetedHSG α) (hLen : ∀ M s x, (H M s).outLen x = M)
    (M s : α → ℕ) : TargetedHSG α where
  outLen := M
  samples x := (H (M x) (s x)).samples x |>.map fun y => y ∘ Fin.cast (hLen (M x) (s x) x).symm

/-- Serializing a parametrized family evaluates the underlying family at `(M x, s x)`. -/
theorem toWordLists_param (H : ℕ → ℕ → TargetedHSG α) (hLen : ∀ M s x, (H M s).outLen x = M)
    (M s : α → ℕ) (x : α) :
    (param H hLen M s).toWordLists x = (H (M x) (s x)).toWordLists x := by
  simp only [toWordLists, param, List.map_map]
  refine List.map_congr_left fun y _ => ?_
  refine List.ext_getElem (by simp [hLen]) fun i hi _ => ?_
  simp only [Function.comp_apply, List.getElem_ofFn, Fin.cast_mk]

/-- Quantified hitting transfers directly from `H (M x) (s x)` to `param H hLen M s`. -/
theorem isQuantifiedHittingAt_param (H : ℕ → ℕ → TargetedHSG α)
    (hLen : ∀ M s x, (H M s).outLen x = M) (M s : α → ℕ) {x : α} {t B : ℕ}
    (h : (H (M x) (s x)).IsQuantifiedHittingAt x t B) :
    (param H hLen M s).IsQuantifiedHittingAt x t B := by
  intro f hf hrej
  have hL : (H (M x) (s x)).outLen x = M x := hLen (M x) (s x) x
  let f' : BooleanFunction ((H (M x) (s x)).outLen x) := fun y => f (y ∘ Fin.cast hL.symm)
  have hf' : complexity interpretation (single f') ≤ t := by
    have hcomp := complexity_comp_le (I := interpretation)
      (fun y : BitString ((H (M x) (s x)).outLen x) => y ∘ Fin.cast hL.symm) (single f)
    rw [complexity_wiring, zero_add] at hcomp
    exact hcomp.trans hf
  have hrej' : rejectCard f' = rejectCard f := by
    let e : BitString ((H (M x) (s x)).outLen x) ≃ BitString (M x) :=
      { toFun := fun y => y ∘ Fin.cast hL.symm
        invFun := fun y => y ∘ Fin.cast hL
        left_inv := fun y => by
          funext i; simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
        right_inv := fun y => by
          funext i; simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] }
    exact card_equiv e fun y => by simp only [mem_filter, mem_univ, true_and]; rfl
  obtain ⟨y, hy, hfy⟩ := h f' hf' (hrej' ▸ hrej)
  exact ⟨y ∘ Fin.cast hL.symm, List.mem_map.2 ⟨y, hy, rfl⟩, hfy⟩

end TargetedHSG

namespace TargetedPRG

variable {α : Type*}

/-- At a fixed target instance `x`, a targeted PRG is a standard finite generator
`Cslib.Crypto.PRG.Generator`. -/
def toGenerator (G : TargetedPRG α) (x : α) :
    Generator (BitString (G.seedLen x)) (BitString (G.outLen x)) :=
  ⟨G.eval x⟩

/-- Enumerating all `2 ^ seedLen x` seeds converts a targeted PRG into a targeted HSG. -/
def toTargetedHSG (G : TargetedPRG α) : TargetedHSG α where
  outLen := G.outLen
  samples x := (BitString.enum (G.seedLen x)).map (G.eval x)

/-- Serialized seed-evaluation map on bit lists, matching `Cslib.Complexity.seedDecider`. -/
def toWordMap (G : TargetedPRG α) (x : α) (z : List Bool) : List Bool :=
  List.ofFn (G.eval x (BitString.ofList (G.seedLen x) z))

/-- The serialized word output of `G.toWordMap` has length `G.outLen x`. -/
@[simp]
theorem length_toWordMap (G : TargetedPRG α) (x : α) (z : List Bool) :
    (G.toWordMap x z).length = G.outLen x :=
  List.length_ofFn

/-- The identity targeted PRG (seed equals output), which has zero distinguishing advantage
against every circuit. -/
def identity (m : α → ℕ) : TargetedPRG α where
  seedLen := m
  outLen := m
  eval _ z := z

/-- Lifting an oblivious generator family to a targeted PRG. -/
def ofOblivious (len : α → ℕ) (k m : ℕ → ℕ) (g : ∀ n, BitString (k n) → BitString (m n)) :
    TargetedPRG α where
  seedLen x := k (len x)
  outLen x := m (len x)
  eval x := g (len x)

/-- `G` *fools* circuits of size at most `s` within error `ε` at target `x` if every Boolean
function on `G.outLen x` bits with De Morgan circuit complexity at most `s` has distinguishing
advantage at most `ε` against `G.toGenerator x`. -/
def FoolsAt (G : TargetedPRG α) (x : α) (s : ℕ) (ε : ℝ) : Prop :=
  ∀ f : BooleanFunction (G.outLen x),
    complexity interpretation (single f) ≤ s →
    (G.toGenerator x).advantage (fun y => PMF.pure (f y)) ≤ ε

/-- `FoolsAt` agrees with `Cslib.Crypto.PRG.Generator.Secure` against `IsCircuitTest s`. -/
theorem foolsAt_iff_secure (G : TargetedPRG α) (x : α) (s : ℕ) (ε : NNReal) :
    G.FoolsAt x s (ε : ℝ) ↔ (G.toGenerator x).Secure (IsCircuitTest s) ε := by
  constructor
  · rintro h _ ⟨f, hf, rfl⟩
    exact h f hf
  · intro h f hf
    exact h (fun y => PMF.pure (f y)) ⟨f, hf, rfl⟩

/-- Monotonicity of `FoolsAt`: smaller circuit size or larger error tolerance is easier to fool. -/
theorem FoolsAt.mono {G : TargetedPRG α} {x : α} {s s' : ℕ} {ε ε' : ℝ}
    (h : G.FoolsAt x s ε) (hs : s' ≤ s) (hε : ε ≤ ε') : G.FoolsAt x s' ε' :=
  fun f hf => (h f (hf.trans hs)).trans hε

/-- The identity targeted PRG fools every circuit of every size with advantage `0`. -/
theorem foolsAt_identity (m : α → ℕ) (x : α) (s : ℕ) :
    (TargetedPRG.identity m).FoolsAt x s 0 := by
  intro f _
  let f' : BooleanFunction (m x) := f
  change ((TargetedPRG.identity m).toGenerator x).advantage (fun y => PMF.pure (f' y)) ≤ 0
  rw [Generator.advantage_pure_eq (Gk := (TargetedPRG.identity m).toGenerator x) (test := f')]
  change |(#{z : BitString (m x) | f' z = true} : ℝ) / 2 ^ m x -
    (#{y : BitString (m x) | f' y = true} : ℝ) / 2 ^ m x| ≤ 0
  rw [sub_self, abs_zero]

/-- Any targeted PRG fooling size-`s` circuits within `ε < δ` induces a `(s, δ)`-targeted
hitting-set generator at target `x`. -/
theorem isHittingAt_toTargetedHSG {G : TargetedPRG α} {x : α} {s : ℕ} {ε δ : ℝ}
    (hG : G.FoolsAt x s ε) (hεδ : ε < δ) :
    G.toTargetedHSG.IsHittingAt x s δ := by
  intro f hf hdens
  let f' : BooleanFunction (G.outLen x) := f
  have hadv : (G.toGenerator x).advantage (fun y => PMF.pure (f' y)) ≤ ε := hG f' hf
  rw [Generator.advantage_pure_eq (Gk := G.toGenerator x) (test := f')] at hadv
  have hsub := (abs_sub_le_iff.1 hadv).2
  have hdens' : δ ≤ (#{y : BitString (G.outLen x) | f' y = true} : ℝ) / 2 ^ G.outLen x := hdens
  have hpos : (0 : ℝ) < (#{z : BitString (G.seedLen x) | f' (G.eval x z) = true} : ℝ) /
      2 ^ G.seedLen x := by
    change (#{y : BitString (G.outLen x) | f' y = true} : ℝ) / 2 ^ G.outLen x -
      (#{z : BitString (G.seedLen x) | f' (G.eval x z) = true} : ℝ) / 2 ^ G.seedLen x ≤ ε at hsub
    linarith
  have hcard : 0 < #{z : BitString (G.seedLen x) | f' (G.eval x z) = true} := by
    by_contra h0
    have hzero : #{z : BitString (G.seedLen x) | f' (G.eval x z) = true} = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨z, hz⟩ := card_pos.1 hcard
  exact ⟨G.eval x z, List.mem_map.2 ⟨z, BitString.mem_enum _ z, rfl⟩, (mem_filter.1 hz).2⟩

/-- Any targeted PRG fooling size-`s` circuits within `ε` induces a quantified `(s, B)`-targeted
hitting-set generator whenever `ε + B / 2 ^ m < 1`. -/
theorem isQuantifiedHittingAt_toTargetedHSG {G : TargetedPRG α} {x : α} {s B : ℕ} {ε : ℝ}
    (hG : G.FoolsAt x s ε) (hB : ε + (B : ℝ) / 2 ^ G.outLen x < 1) :
    G.toTargetedHSG.IsQuantifiedHittingAt x s B :=
  TargetedHSG.isQuantifiedHittingAt_of_isHittingAt
    (isHittingAt_toTargetedHSG hG (by linarith : ε < 1 - (B : ℝ) / 2 ^ G.outLen x))
    (by change (1 - (B : ℝ) / 2 ^ G.outLen x) + (B : ℝ) / 2 ^ G.outLen x ≤ 1; linarith)

end TargetedPRG

/-! ### : Quantified derandomization — thresholds, existence, and amplification -/

section QuantifiedDerandomization

variable {α : Type*}

/-- **Trivial pigeonhole regime.** Any targeted hitting set with strictly more than `B` distinct
samples automatically hits every Boolean function having at most `B` exceptional inputs, regardless
of its circuit complexity. -/
theorem TargetedHSG.isQuantifiedHittingAt_of_lt_card {H : TargetedHSG α} {x : α} {s B : ℕ}
    (hB : B < (H.image x).card) : H.IsQuantifiedHittingAt x s B := by
  intro f _ hrej
  have hlt : #{y : BitString (H.outLen x) | f y = false} < (H.image x).card := hrej.trans_lt hB
  obtain ⟨y, hyH, hyNot⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hfy : f y = true := by
    cases h : f y
    · exact absurd (mem_filter.2 ⟨mem_univ y, h⟩) hyNot
    · rfl
  exact ⟨y, TargetedHSG.mem_image.1 hyH, hfy⟩

/-- **Range-avoidance obstruction.** For any finite set `S` of `m`-bit strings, the indicator of
the complement `Sᶜ` has circuit complexity at most `#S * (2 * m + 3) + 1`, has exactly `#S`
exceptional inputs, and rejects every string in `S`. -/
theorem exists_circuit_miss_of_finset {m : ℕ} (S : Finset (BitString m)) :
    ∃ f : BooleanFunction m,
      complexity interpretation (single f) ≤ #S * (2 * m + 3) + 1 ∧
      rejectCard f = #S ∧
      ∀ y ∈ S, f y = false := by
  classical
  let f : BooleanFunction m := fun y => if y ∈ S then false else true
  refine ⟨f, complexity_ite_mem_le (fun _ => false) S true, ?_, fun y hy => by simp [f, hy]⟩
  rw [rejectCard]
  have hfilt : (univ.filter fun y : BitString m => f y = false) = S := by
    ext y
    simp only [mem_filter, mem_univ, true_and, f]
    split_ifs with hy <;> simp [hy]
  rw [hfilt]

/-- **Tight size-vs-complexity tradeoff for quantified hitting sets.** Any quantified `(s, B)`
hitting set at target `x` either lies in the trivial pigeonhole regime `B < #(H.image x)` or
satisfies `s < #(H.image x) * (2 * H.outLen x + 3) + 1`. -/
theorem TargetedHSG.lt_card_or_lt_size_of_isQuantifiedHittingAt {H : TargetedHSG α} {x : α}
    {s B : ℕ} (h : H.IsQuantifiedHittingAt x s B) :
    B < (H.image x).card ∨ s < (H.image x).card * (2 * H.outLen x + 3) + 1 := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨hcardB, hcards⟩ := hcontra
  obtain ⟨f, hfc, hfrej, hfmiss⟩ := exists_circuit_miss_of_finset (H.image x)
  obtain ⟨y, hy, hfy⟩ := h f (hfc.trans hcards) (hfrej ▸ hcardB)
  have hfalse := hfmiss y (TargetedHSG.mem_image.2 hy)
  exact Bool.false_ne_true (hfalse.symm.trans hfy)

/-- **Probabilistic existence of small quantified hitting sets.** Whenever
`2 ^ computableFunctionsLogBound m s * B ^ t < (2 ^ m) ^ t`, there exists a finite set of at most
`t` strings of length `m` that hits every Boolean function of De Morgan circuit complexity at most
`s` having at most `B` exceptional inputs. -/
theorem exists_finset_isQuantifiedHittingSet {m s B t : ℕ}
    (hcount : 2 ^ computableFunctionsLogBound m s * B ^ t < (2 ^ m) ^ t) :
    ∃ H : Finset (BitString m), #H ≤ t ∧
      ∀ f : BooleanFunction m, complexity interpretation (single f) ≤ s →
        rejectCard f ≤ B → ∃ y ∈ H, f y = true := by
  classical
  have hfin := (computableFunctions m s).toFinite
  let C : Finset (BooleanFunction m) := hfin.toFinset.filter fun f => rejectCard f ≤ B
  let bad : Finset (Fin t → BitString m) :=
    C.biUnion fun f => univ.filter fun ω : Fin t → BitString m => ∀ i, f (ω i) = false
  have hCcard : #C ≤ 2 ^ computableFunctionsLogBound m s := by
    calc #C ≤ #hfin.toFinset := card_filter_le _ _
      _ = (computableFunctions m s).ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
      _ ≤ 2 ^ computableFunctionsLogBound m s := card_computableFunctions_le_two_pow m s
  have hbad_one (f : BooleanFunction m) (hf : f ∈ C) :
      #{ω : Fin t → BitString m | ∀ i, f (ω i) = false} ≤ B ^ t := by
    have hpi : (univ.filter fun ω : Fin t → BitString m => ∀ i, f (ω i) = false) =
        Fintype.piFinset fun _ : Fin t => univ.filter fun y : BitString m => f y = false := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left (mem_filter.1 hf).2 t
  have hbad_lt : #bad < #(univ : Finset (Fin t → BitString m)) := by
    calc #bad ≤ ∑ f ∈ C, #{ω : Fin t → BitString m | ∀ i, f (ω i) = false} := card_biUnion_le
      _ ≤ ∑ _f ∈ C, B ^ t := sum_le_sum hbad_one
      _ = #C * B ^ t := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 ^ computableFunctionsLogBound m s * B ^ t := Nat.mul_le_mul_right _ hCcard
      _ < (2 ^ m) ^ t := hcount
      _ = #(univ : Finset (Fin t → BitString m)) := by
          rw [card_univ, Fintype.card_fun, BitString.card, Fintype.card_fin]
  obtain ⟨ω, -, hω⟩ := exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨univ.image ω, (card_image_le.trans (by simp)), fun f hf hrej => ?_⟩
  have hfC : f ∈ C := mem_filter.2 ⟨hfin.mem_toFinset.2
    (mem_computableFunctions_iff_complexity_le.2 hf), hrej⟩
  have hnotall : ¬ ∀ i, f (ω i) = false := fun hall =>
    hω (mem_biUnion.2 ⟨f, hfC, mem_filter.2 ⟨mem_univ ω, hall⟩⟩)
  push Not at hnotall
  obtain ⟨i, hi⟩ := hnotall
  exact ⟨ω i, mem_image_of_mem ω (mem_univ i), Bool.eq_true_of_not_eq_false hi⟩

/-- **Quantified hitting sets of size `O(s log (m + s) / d)` for `2 ^ (m - d)` exceptions.**
For `1 ≤ d ≤ m`, there exists a hitting set of at most `computableFunctionsLogBound m s / d + 1`
strings hitting every circuit of size at most `s` with at most `2 ^ (m - d)` exceptional inputs. -/
theorem exists_finset_isQuantifiedHittingSet_two_pow_sub {m s d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    ∃ H : Finset (BitString m), #H ≤ computableFunctionsLogBound m s / d + 1 ∧
      ∀ f : BooleanFunction m, complexity interpretation (single f) ≤ s →
        rejectCard f ≤ 2 ^ (m - d) → ∃ y ∈ H, f y = true := by
  set L := computableFunctionsLogBound m s
  set t := L / d + 1
  refine exists_finset_isQuantifiedHittingSet ?_
  have hLt : L < d * t := by
    have h := Nat.lt_div_mul_add (a := L) (by omega : 0 < d)
    have hmul : d * t = L / d * d + d := by
      simp only [t, Nat.mul_add, mul_one, mul_comm]
    omega
  have hexp : L + (m - d) * t < m * t := by
    have hm : (m - d) * t + d * t = m * t := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hdm]
    omega
  calc 2 ^ L * (2 ^ (m - d)) ^ t = 2 ^ (L + (m - d) * t) := by rw [← pow_mul, ← pow_add]
    _ < 2 ^ (m * t) := Nat.pow_lt_pow_right one_lt_two hexp
    _ = (2 ^ m) ^ t := by rw [pow_mul]

/-- **Existence of small `1 / 2`-dense hitting sets.** For every `m ≥ 1` and circuit size `s`,
there exists a hitting set of size at most `computableFunctionsLogBound m s + 1` hitting every
`1 / 2`-dense Boolean function of circuit complexity at most `s`. -/
theorem exists_finset_isHittingSet_half {m s : ℕ} (hm : 1 ≤ m) :
    ∃ H : Finset (BitString m), #H ≤ computableFunctionsLogBound m s + 1 ∧
      ∀ f : BooleanFunction m, complexity interpretation (single f) ≤ s →
        (1 / 2 : ℝ) ≤ (acceptCard f : ℝ) / 2 ^ m → ∃ y ∈ H, f y = true := by
  obtain ⟨H, hHcard, hH⟩ := exists_finset_isQuantifiedHittingSet_two_pow_sub (m := m) (s := s)
    (d := 1) le_rfl hm
  refine ⟨H, by simpa only [Nat.div_one] using hHcard, fun f hf hdens => hH f hf ?_⟩
  have hsum : (acceptCard f : ℝ) + (rejectCard f : ℝ) = 2 ^ m := by
    exact_mod_cast acceptCard_add_rejectCard f
  have hpow : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hacc : (2 : ℝ) ^ (m - 1) ≤ acceptCard f := by
    have hpos : (0 : ℝ) < 2 ^ m := by positivity
    have hmul := (le_div_iff₀ hpos).1 hdens
    linarith
  have hrej : (rejectCard f : ℝ) ≤ 2 ^ (m - 1) := by linarith
  exact_mod_cast hrej

/-- Splitting every sample of a targeted hitting set on `k x * m x` bits into its `k x` disjoint
blocks of length `m x`. -/
def TargetedHSG.splitBlocks (H : TargetedHSG α) (k m : α → ℕ)
    (hLen : ∀ x, H.outLen x = k x * m x) : TargetedHSG α where
  outLen := m
  samples x :=
    (H.samples x).flatMap fun y =>
      (List.finRange (k x)).map fun i => BitString.block (y ∘ Fin.cast (hLen x).symm) i

/-- Splitting into `k x` blocks multiplies the sample count by `k x`. -/
theorem TargetedHSG.length_splitBlocks (H : TargetedHSG α) (k m : α → ℕ)
    (hLen : ∀ x, H.outLen x = k x * m x) (x : α) :
    ((H.splitBlocks k m hLen).samples x).length = (H.samples x).length * k x := by
  simp only [splitBlocks, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]

/-- **Quantified-to-standard hitting-set amplification.** If `H` is a quantified hitting set on
`k x * m x` bits for circuits of size `k x * (s + 1) + 1` tolerating `B` exceptions with
`2 ^ (k x * m x) ≤ 2 ^ (k x) * B`, then splitting each sample into its `k x` blocks yields a
standard `1 / 2`-dense hitting set on `m x` bits for circuits of size `s`. -/
theorem TargetedHSG.isHittingAt_half_splitBlocks {H : TargetedHSG α} {k m : α → ℕ}
    (hLen : ∀ x, H.outLen x = k x * m x) {x : α} {s B : ℕ}
    (hH : H.IsQuantifiedHittingAt x (k x * (s + 1) + 1) B)
    (hB : 2 ^ (k x * m x) ≤ 2 ^ (k x) * B) :
    (H.splitBlocks k m hLen).IsHittingAt x s (1 / 2) := by
  intro f hf hdens
  let f' : BooleanFunction (m x) := f
  have hsum := acceptCard_add_rejectCard f'
  have hhalf : 2 * rejectCard f' ≤ 2 ^ m x := by
    have hpos : (0 : ℝ) < 2 ^ m x := by positivity
    have hmul : (1 / 2 : ℝ) * 2 ^ m x ≤ acceptCard f' := (le_div_iff₀ hpos).1 hdens
    have hsumR : (acceptCard f' : ℝ) + (rejectCard f' : ℝ) = 2 ^ m x := by exact_mod_cast hsum
    have hrejR : 2 * (rejectCard f' : ℝ) ≤ 2 ^ m x := by linarith
    exact_mod_cast hrejR
  let g : BooleanFunction (k x * m x) := orRepeat f' (k x)
  let g' : BooleanFunction (H.outLen x) := fun y => g (y ∘ Fin.cast (hLen x).symm)
  have hg'_comp : complexity interpretation (single g') ≤ k x * (s + 1) + 1 := by
    have hcomp := complexity_comp_le (I := interpretation)
      (fun y : BitString (H.outLen x) => y ∘ Fin.cast (hLen x).symm) (single g)
    rw [complexity_wiring, zero_add] at hcomp
    exact hcomp.trans ((complexity_orRepeat_le f' (k x)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hf 1)) 1))
  have hg'_rej : rejectCard g' = rejectCard g := by
    let e : BitString (H.outLen x) ≃ BitString (k x * m x) :=
      { toFun := fun y => y ∘ Fin.cast (hLen x).symm
        invFun := fun y => y ∘ Fin.cast (hLen x)
        left_inv := fun y => by
          funext i; simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
        right_inv := fun y => by
          funext i; simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] }
    exact card_equiv e fun y => by
      simp only [mem_filter, mem_univ, true_and, e, Equiv.coe_fn_mk, g']
  have hgrejB : rejectCard g ≤ B := by
    have hpow : 2 ^ k x * rejectCard g ≤ 2 ^ (k x * m x) := by
      dsimp only [g]
      rw [rejectCard_orRepeat, ← mul_pow]
      exact (Nat.pow_le_pow_left hhalf (k x)).trans_eq (by rw [← pow_mul, mul_comm])
    exact Nat.le_of_mul_le_mul_left (hpow.trans hB) (Nat.two_pow_pos (k x))
  obtain ⟨y, hy, hgy⟩ := hH g' hg'_comp (hg'_rej ▸ hgrejB)
  obtain ⟨i, hi⟩ := (orRepeat_eq_true_iff f' (k x) _).1 hgy
  refine ⟨BitString.block (y ∘ Fin.cast (hLen x).symm) i, ?_, hi⟩
  exact List.mem_flatMap.2 ⟨y, hy, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩⟩

/-- **Polynomial-blowup quantified-to-standard amplification for `2 ^ (M - M ^ (a / (a + 1)))`
exceptions.** Taking `k = m ^ a` blocks (so `M = m ^ (a + 1)`), a quantified hitting set on `M`
bits tolerating `2 ^ (M - r)` exceptions whenever `M ^ a ≤ r ^ (a + 1)` produces a standard
`1 / 2`-dense hitting set on `m` bits with polynomial overhead `m ^ a`. -/
theorem TargetedHSG.isHittingAt_half_of_subexpExceptions {H : TargetedHSG α} {a : ℕ}
    {m : α → ℕ} (hm : ∀ x, 1 ≤ m x)
    (hLen : ∀ x, H.outLen x = m x ^ a * m x) {x : α} {s B : ℕ}
    (hH : H.IsQuantifiedHittingAt x (m x ^ a * (s + 1) + 1) B)
    (hB : ∀ r, (m x ^ a * m x) ^ a ≤ r ^ (a + 1) → 2 ^ (m x ^ a * m x - r) ≤ B) :
    (H.splitBlocks (fun y => m y ^ a) m hLen).IsHittingAt x s (1 / 2) := by
  refine TargetedHSG.isHittingAt_half_splitBlocks hLen hH ?_
  have hr : (m x ^ a * m x) ^ a ≤ (m x ^ a) ^ (a + 1) := by
    rw [← pow_succ, ← pow_mul, ← pow_mul, mul_comm]
  have hle : m x ^ a ≤ m x ^ a * m x := Nat.le_mul_of_pos_right _ (hm x)
  have hsub := hB (m x ^ a) hr
  calc 2 ^ (m x ^ a * m x)
      = 2 ^ (m x ^ a) * 2 ^ (m x ^ a * m x - m x ^ a) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
    _ ≤ 2 ^ (m x ^ a) * B := Nat.mul_le_mul_left _ hsub

/-- **Two-level shifted-conjunction soundness on yes-instances.** If `H₂` is a quantified
`(H₁.length * (s + M + 1) + 1, B₂)`-hitting set at target `x` and `f` has complexity at most `s`
with `H₁.length * rejectCard f ≤ B₂`, then `twoLevelEval f H₁ H₂ = true`. -/
theorem twoLevelEval_eq_true_of_quantified {H₁ H₂ : TargetedHSG α} {x : α} {M s B₂ : ℕ}
    (hL₁ : H₁.outLen x = M) (hL₂ : H₂.outLen x = M)
    (hH₂ : H₂.IsQuantifiedHittingAt x ((H₁.samples x).length * (s + M + 1) + 1) B₂)
    {f : BooleanFunction M} (hf : complexity interpretation (single f) ≤ s)
    (hrej : (H₁.samples x).length * rejectCard f ≤ B₂) :
    twoLevelEval f
      ((H₁.samples x).map fun y => y ∘ Fin.cast hL₁.symm)
      ((H₂.samples x).map fun u => u ∘ Fin.cast hL₂.symm) = true := by
  let L₁ : List (BitString M) := (H₁.samples x).map fun y => y ∘ Fin.cast hL₁.symm
  let F : BooleanFunction M := shiftAll f L₁
  let F' : BooleanFunction (H₂.outLen x) := fun u => F (u ∘ Fin.cast hL₂.symm)
  have hF'_comp : complexity interpretation (single F') ≤
      (H₁.samples x).length * (s + M + 1) + 1 := by
    have hcomp := complexity_comp_le (I := interpretation)
      (fun u : BitString (H₂.outLen x) => u ∘ Fin.cast hL₂.symm) (single F)
    rw [complexity_wiring, zero_add] at hcomp
    refine hcomp.trans ((complexity_shiftAll_le f L₁).trans ?_)
    simp only [L₁, List.length_map]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
  have hF'_rej : rejectCard F' ≤ B₂ := by
    let e : BitString (H₂.outLen x) ≃ BitString M :=
      { toFun := fun u => u ∘ Fin.cast hL₂.symm
        invFun := fun u => u ∘ Fin.cast hL₂
        left_inv := fun u => by
          funext i; simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
        right_inv := fun u => by
          funext i; simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] }
    have heq : rejectCard F' = rejectCard F :=
      card_equiv e fun u => by simp only [mem_filter, mem_univ, true_and]; rfl
    rw [heq]
    exact (rejectCard_shiftAll_le f L₁).trans (by simpa only [L₁, List.length_map] using hrej)
  obtain ⟨u, hu, hFu⟩ := hH₂ F' hF'_comp hF'_rej
  rw [twoLevelEval_eq_true_iff]
  exact ⟨u ∘ Fin.cast hL₂.symm, List.mem_map.2 ⟨u, hu, rfl⟩, (shiftAll_eq_true_iff f L₁ _).1 hFu⟩

/-- **Two-level shifted-conjunction soundness on no-instances.** If `H₁` is a quantified
`(s + M + 1, B₁)`-hitting set at target `x` and `f` has complexity at most `s` with
`acceptCard f ≤ B₁`, then `twoLevelEval f H₁ H₂ = false`. -/
theorem twoLevelEval_eq_false_of_quantified {H₁ H₂ : TargetedHSG α} {x : α} {M s B₁ : ℕ}
    (hL₁ : H₁.outLen x = M) (hL₂ : H₂.outLen x = M)
    (hH₁ : H₁.IsQuantifiedHittingAt x (s + M + 1) B₁)
    {f : BooleanFunction M} (hf : complexity interpretation (single f) ≤ s)
    (hacc : acceptCard f ≤ B₁) :
    twoLevelEval f
      ((H₁.samples x).map fun y => y ∘ Fin.cast hL₁.symm)
      ((H₂.samples x).map fun u => u ∘ Fin.cast hL₂.symm) = false := by
  rw [Bool.eq_false_iff, Ne, twoLevelEval_eq_true_iff]
  rintro ⟨u, -, hu⟩
  let g : BooleanFunction M := fun y => !f (y + u)
  let g' : BooleanFunction (H₁.outLen x) := fun y => g (y ∘ Fin.cast hL₁.symm)
  have hg'_comp : complexity interpretation (single g') ≤ s + M + 1 := by
    have hcomp : complexity interpretation (single g') ≤ complexity interpretation (single g) := by
      have h := complexity_comp_le (I := interpretation)
        (fun y : BitString (H₁.outLen x) => y ∘ Fin.cast hL₁.symm) (single g)
      rw [complexity_wiring, zero_add] at h
      exact h
    calc complexity interpretation (single g')
        ≤ complexity interpretation (single g) := hcomp
      _ ≤ complexity interpretation (single fun y : BitString M => f (y + u)) + 1 :=
          complexity_not_le (fun y : BitString M => f (y + u))
      _ ≤ (complexity interpretation (single f) + M) + 1 :=
          Nat.add_le_add_right (complexity_shift_le f u) 1
      _ ≤ s + M + 1 := by omega
  have hg'_rej : rejectCard g' ≤ B₁ := by
    let e : BitString (H₁.outLen x) ≃ BitString M :=
      { toFun := fun y => y ∘ Fin.cast hL₁.symm
        invFun := fun y => y ∘ Fin.cast hL₁
        left_inv := fun y => by
          funext i; simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
        right_inv := fun y => by
          funext i; simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] }
    have heq : rejectCard g' = rejectCard g :=
      card_equiv e fun y => by simp only [mem_filter, mem_univ, true_and]; rfl
    rw [heq, rejectCard_not, acceptCard_shift]
    exact hacc
  obtain ⟨y, hy, hgy⟩ := hH₁ g' hg'_comp hg'_rej
  have htrue := hu (y ∘ Fin.cast hL₁.symm) (List.mem_map.2 ⟨y, hy, rfl⟩)
  simp only [g', g, htrue, Bool.not_true, Bool.false_eq_true] at hgy

end QuantifiedDerandomization

/-! ### : Uniform derandomization from targeted hitting sets and PRGs -/

section UniformDerandomization

variable {α : Type} {enc : α ↪ List Bool}

/-- Deterministic one-sided decider from a targeted hitting-set generator: run the verifier `V` on
the first `m x` bits of each candidate string in `H.toWordLists x` and accept if any accepts. -/
def hsgDecider (V : α × List Bool → Bool) (H : TargetedHSG α) (m : α → ℕ) (x : α) : Bool :=
  (H.toWordLists x).any fun r => V (x, r.take (m x))

/-- **Polynomial-time one-sided targeted HSG decider.** When `V`, `H.toWordLists`, and the coin
length `m` are polynomial-time computable, `hsgDecider V H m` is polynomial-time computable. -/
theorem computableInPolyTime_hsgDecider {V : α × List Bool → Bool} {H : TargetedHSG α}
    {m : α → ℕ}
    (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    (hH : ComputableInPolyTime H.toWordLists enc (encList encBits))
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (hsgDecider V H m) enc encBool := by
  unfold hsgDecider
  refine ComputableInPolyTime.anyWithInput hH ?_
  have htake : ComputableInPolyTime (fun p : α × List Bool => p.2.take (m p.1))
      (encPair enc encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits)
      (hm.comp (ComputableInPolyTime.fst enc encBits))
  exact hV.comp ((ComputableInPolyTime.fst enc encBits).prod htake)

/-- Correctness of `hsgDecider` at a target instance `x` where `V` has one-sided error on `m x`
random bits and `H` hits `V(x, ·)` at density `1 / 2`. -/
theorem hsgDecider_eq_true_iff_of_oneSidedError {V : α × List Bool → Bool} {H : TargetedHSG α}
    {m : α → ℕ} {x : α} {P : Prop} {s : ℕ}
    (hyes : P → 2 ^ m x ≤ 2 * acceptCount V x (m x))
    (hno : ¬P → ∀ r : Fin (m x) → Bool, V (x, List.ofFn r) = false)
    (hm : m x ≤ H.outLen x)
    (hcomp : complexity interpretation (single fun y : BitString (H.outLen x) =>
      V (x, (List.ofFn y).take (m x))) ≤ s)
    (hH : H.IsHittingAt x s (1 / 2)) :
    hsgDecider V H m x = true ↔ P := by
  simp only [hsgDecider, TargetedHSG.toWordLists, List.any_map, List.any_eq_true,
    Function.comp_apply]
  constructor
  · rintro ⟨y, -, hVy⟩
    by_contra hP
    have hlen : ((List.ofFn y).take (m x)).length = m x := by simp [hm]
    let r : Fin (m x) → Bool := fun i => ((List.ofFn y).take (m x))[i.val]'(by omega)
    have hofFn : List.ofFn r = (List.ofFn y).take (m x) := by
      refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
      simp only [List.getElem_ofFn, r]
    rw [← hofFn, hno hP r] at hVy
    exact Bool.false_ne_true hVy
  · intro hP
    let f : BooleanFunction (H.outLen x) := fun y => V (x, (List.ofFn y).take (m x))
    have hacc : acceptCard f = 2 ^ (H.outLen x - m x) * acceptCount V x (m x) := by
      have htake := BitString.card_filter_take hm fun w => V (x, w) = true
      exact htake
    have hdens : (1 / 2 : ℝ) ≤ (acceptCard f : ℝ) / 2 ^ H.outLen x := by
      rw [hacc, ← pow_sub_mul_pow 2 hm]
      push_cast
      have h2m : (0 : ℝ) < 2 ^ m x := by positivity
      have h2d : (0 : ℝ) < 2 ^ (H.outLen x - m x) := by positivity
      have hyesR : (2 : ℝ) ^ m x ≤ 2 * acceptCount V x (m x) := by exact_mod_cast hyes hP
      rw [le_div_iff₀ (mul_pos h2d h2m)]
      nlinarith
    exact hH f hcomp hdens

/-- **Uniform derandomization of `PromiseRP` from polynomial-time targeted hitting sets.** If for
every polynomial coin bound `M` and polynomial size bound `s` there is a polynomial-time targeted
hitting-set generator at density `1 / 2`, then `PromiseRP enc ⊆ PromiseP enc`. -/
theorem PromiseRP_subset_PromiseP_of_targetedHSG
    (hHSG : ∀ (M s : Polynomial ℕ), ∃ H : TargetedHSG α,
      (∀ x, M.eval (enc x).length ≤ H.outLen x) ∧
      ComputableInPolyTime H.toWordLists enc (encList encBits) ∧
      ∀ x, H.IsHittingAt x (s.eval (enc x).length) (1 / 2)) :
    PromiseRP enc ⊆ PromiseP enc := by
  rintro Q ⟨p, V, hV, hdec⟩
  obtain ⟨c, a, hB⟩ := exists_complexity_verifierTest_le (enc := enc) p hV
  let sPoly : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ a
  obtain ⟨H, hHlen, hHpoly, hHhit⟩ := hHSG p sPoly
  have hmPoly : ComputableInPolyTime (fun x => p.eval (enc x).length) enc encUnary := by fun_prop
  refine mem_PromiseP_iff.2 ⟨hsgDecider V H (fun x => p.eval (enc x).length),
    computableInPolyTime_hsgDecider hV hHpoly hmPoly, fun x hx => ?_, fun x hx => ?_⟩
  · have hcomp : complexity interpretation (single fun y : BitString (H.outLen x) =>
        V (x, (List.ofFn y).take (p.eval (enc x).length))) ≤ sPoly.eval (enc x).length := by
      simpa only [sPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using
        (hB x).2 (H.outLen x) (hHlen x)
    exact (hsgDecider_eq_true_iff_of_oneSidedError (P := True)
      (fun _ => (hdec x).1 hx) (fun h => absurd trivial h) (hHlen x) hcomp (hHhit x)).2 trivial
  · rw [Bool.eq_false_iff]
    have hcomp : complexity interpretation (single fun y : BitString (H.outLen x) =>
        V (x, (List.ofFn y).take (p.eval (enc x).length))) ≤ sPoly.eval (enc x).length := by
      simpa only [sPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using
        (hB x).2 (H.outLen x) (hHlen x)
    exact mt (hsgDecider_eq_true_iff_of_oneSidedError (P := False)
      (fun h => h.elim) (fun _ => (hdec x).2 hx) (hHlen x) hcomp (hHhit x)).1 id

/-- **Uniform derandomization of `RP` from polynomial-time targeted hitting sets.** -/
theorem RP_subset_P_of_targetedHSG
    (hHSG : ∀ (M s : Polynomial ℕ), ∃ H : TargetedHSG α,
      (∀ x, M.eval (enc x).length ≤ H.outLen x) ∧
      ComputableInPolyTime H.toWordLists enc (encList encBits) ∧
      ∀ x, H.IsHittingAt x (s.eval (enc x).length) (1 / 2)) :
    RP enc ⊆ P enc := fun _ hA =>
  ofSet_mem_PromiseP.1 (PromiseRP_subset_PromiseP_of_targetedHSG hHSG (ofSet_mem_PromiseRP.2 hA))

/-- Deterministic two-level shifted-conjunction decider from two targeted hitting-set generators
`H₁` and `H₂`: returns `true` iff some `u ∈ H₂(x)` makes `V(x, y ⊕ u)` accept for every
`y ∈ H₁(x)`. -/
def twoLevelHsgDecider (V : α × List Bool → Bool) (H₁ H₂ : TargetedHSG α) (x : α) : Bool :=
  (H₂.toWordLists x).any fun u =>
    (H₁.toWordLists x).all fun y => V (x, y.zipWith Bool.xor u)

/-- **Polynomial-time two-level targeted HSG decider.** -/
theorem computableInPolyTime_twoLevelHsgDecider {V : α × List Bool → Bool}
    {H₁ H₂ : TargetedHSG α}
    (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    (hH₁ : ComputableInPolyTime H₁.toWordLists enc (encList encBits))
    (hH₂ : ComputableInPolyTime H₂.toWordLists enc (encList encBits)) :
    ComputableInPolyTime (twoLevelHsgDecider V H₁ H₂) enc encBool := by
  unfold twoLevelHsgDecider
  refine ComputableInPolyTime.anyWithInput hH₂ ?_
  have hH₁' : ComputableInPolyTime (fun p : α × List Bool => H₁.toWordLists p.1)
      (encPair enc encBits) (encList encBits) := hH₁.comp (ComputableInPolyTime.fst enc encBits)
  have htest : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool => V (q.1.1, q.2.zipWith Bool.xor q.1.2))
      (encPair (encPair enc encBits) encBits) encBool := by
    have hxor : ComputableInPolyTime
        (fun q : (α × List Bool) × List Bool => q.2.zipWith Bool.xor q.1.2)
        (encPair (encPair enc encBits) encBits) encBits :=
      ComputableInPolyTime.bitsZipWithInput Bool.xor
        (ComputableInPolyTime.snd (encPair enc encBits) encBits)
        ((ComputableInPolyTime.snd enc encBits).comp
          (ComputableInPolyTime.fst (encPair enc encBits) encBits))
    exact hV.comp (((ComputableInPolyTime.fst enc encBits).comp
      (ComputableInPolyTime.fst (encPair enc encBits) encBits)).prod hxor)
  exact ComputableInPolyTime.allWith
    (encP := encPair enc encBits) (encA := encBits) (par := fun p => p)
    (list := fun p => H₁.toWordLists p.1) htest
    (ComputableInPolyTime.id' (encIn := encPair enc encBits)) hH₁'

/-- Pointwise XOR of equal-length bit lists agrees with addition in `BitString M`. -/
private theorem zipWith_xor_ofFn {M : ℕ} (y u : BitString M) :
    (List.ofFn y).zipWith Bool.xor (List.ofFn u) = List.ofFn (y + u) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_zipWith, List.getElem_ofFn, Pi.add_apply]
  cases y ⟨i, by simpa using hi⟩ <;> cases u ⟨i, by simpa using hi⟩ <;> rfl

/-- `twoLevelHsgDecider` agrees with `twoLevelEval` on the verifier's slice at target `x`. -/
private theorem twoLevelHsgDecider_eq_twoLevelEval (V : α × List Bool → Bool)
    (H₁ H₂ : TargetedHSG α) (x : α) {M : ℕ} (hL₁ : H₁.outLen x = M) (hL₂ : H₂.outLen x = M) :
    twoLevelHsgDecider V H₁ H₂ x =
      twoLevelEval (fun r : BitString M => V (x, List.ofFn r))
        ((H₁.samples x).map fun y => y ∘ Fin.cast hL₁.symm)
        ((H₂.samples x).map fun u => u ∘ Fin.cast hL₂.symm) := by
  simp only [twoLevelHsgDecider, twoLevelEval, TargetedHSG.toWordLists, List.any_map, List.all_map]
  refine congrArg (List.any (H₂.samples x)) (funext fun u => ?_)
  refine congrArg (List.all (H₁.samples x)) (funext fun y => ?_)
  have hy : List.ofFn y = List.ofFn (y ∘ Fin.cast hL₁.symm) := by
    refine List.ext_getElem (by simp [hL₁]) fun i hi _ => ?_
    simp only [List.getElem_ofFn, Function.comp_apply, Fin.cast_mk]
  have hu : List.ofFn u = List.ofFn (u ∘ Fin.cast hL₂.symm) := by
    refine List.ext_getElem (by simp [hL₂]) fun i hi _ => ?_
    simp only [List.getElem_ofFn, Function.comp_apply, Fin.cast_mk]
  simp only [Function.comp_apply, hy, hu, zipWith_xor_ofFn]

/-- Length of a list is bounded by the length of its framed encoding `encList encBits`. -/
private theorem length_le_length_encList_bits (L : List (List Bool)) :
    L.length ≤ (encList encBits L).length := by
  rw [length_encList]
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- A polynomial in `k + E` is eventually dominated by `2 ^ k`. -/
private theorem exists_mul_pow_add_le_two_pow (C E d : ℕ) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ C * (K₀ + E + 1) ^ d ≤ 2 ^ K₀ := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
    (PolynomiallyBounded.eventually_lt_two_pow (f := fun k => C * (k + E + 1) ^ d) (by fun_prop))
  exact ⟨max K 1, le_max_right _ _, (hK (max K 1) (le_max_left _ _)).le⟩

/-- Padding a bounded-error solver's coin polynomial by `1` keeps bounded error and ensures at least
one random bit on every instance. -/
private theorem solvesWithBoundedError_padOne {Q : PromiseProblem α} {p : Polynomial ℕ}
    {V : α × List Bool → Bool} (hdec : Q.SolvesWithBoundedError enc p V) :
    Q.SolvesWithBoundedError enc (p + 1)
      fun q => V (q.1, q.2.take (p.eval (enc q.1).length)) := by
  intro x
  have hplen : p.eval (enc x).length ≤ (p + 1).eval (enc x).length := by
    simp only [Polynomial.eval_add, Polynomial.eval_one]; omega
  have hcount (b : Bool) :
      #{r : Fin ((p + 1).eval (enc x).length) → Bool |
          V (x, (List.ofFn r).take (p.eval (enc x).length)) = b} =
        2 ^ ((p + 1).eval (enc x).length - p.eval (enc x).length) *
          #{r : Fin (p.eval (enc x).length) → Bool | V (x, List.ofFn r) = b} :=
    BitString.card_filter_take hplen fun w => V (x, w) = b
  have hpow : 2 ^ (p + 1).eval (enc x).length =
      2 ^ ((p + 1).eval (enc x).length - p.eval (enc x).length) * 2 ^ p.eval (enc x).length :=
    (pow_sub_mul_pow 2 hplen).symm
  constructor <;> intro hx
  · dsimp only [BoundedErrorAt]
    rw [hcount true, hpow]
    have h := (hdec x).1 hx
    dsimp only [BoundedErrorAt] at h
    calc 2 * (2 ^ ((p + 1).eval (enc x).length - p.eval (enc x).length) *
            2 ^ p.eval (enc x).length)
        = 2 ^ ((p + 1).eval (enc x).length - p.eval (enc x).length) *
            (2 * 2 ^ p.eval (enc x).length) := by ring
      _ ≤ 2 ^ ((p + 1).eval (enc x).length - p.eval (enc x).length) *
            (3 * #{r : Fin (p.eval (enc x).length) → Bool | V (x, List.ofFn r) = true}) :=
          Nat.mul_le_mul_left _ h
      _ = 3 * (2 ^ ((p + 1).eval (enc x).length - p.eval (enc x).length) *
            #{r : Fin (p.eval (enc x).length) → Bool | V (x, List.ofFn r) = true}) := by ring
  · dsimp only [BoundedErrorAt]
    rw [hcount false, hpow]
    have h := (hdec x).2 hx
    dsimp only [BoundedErrorAt] at h
    calc 2 * (2 ^ ((p + 1).eval (enc x).length - p.eval (enc x).length) *
            2 ^ p.eval (enc x).length)
        = 2 ^ ((p + 1).eval (enc x).length - p.eval (enc x).length) *
            (2 * 2 ^ p.eval (enc x).length) := by ring
      _ ≤ 2 ^ ((p + 1).eval (enc x).length - p.eval (enc x).length) *
            (3 * #{r : Fin (p.eval (enc x).length) → Bool | V (x, List.ofFn r) = false}) :=
          Nat.mul_le_mul_left _ h
      _ = 3 * (2 ^ ((p + 1).eval (enc x).length - p.eval (enc x).length) *
            #{r : Fin (p.eval (enc x).length) → Bool | V (x, List.ofFn r) = false}) := by ring

/-- Circuit complexity of the amplified majority verifier `repeatMajority enc (6 * q) p₁ V₁` at
instance `x`. -/
private theorem complexity_repeatMajority_le {p₁ q : Polynomial ℕ} {V₁ : α × List Bool → Bool}
    {x : α} {sV : ℕ}
    (hf : complexity interpretation
      (single fun u : BitString (p₁.eval (enc x).length) => V₁ (x, List.ofFn u)) ≤ sV) :
    complexity interpretation
      (single fun u : BitString ((12 * q * p₁).eval (enc x).length) =>
        Complexity.repeatMajority enc (6 * q) p₁ V₁ (x, List.ofFn u)) ≤
      12 * q.eval (enc x).length * (sV + 2) +
        (2 + 12 * q.eval (enc x).length * (2 * (12 * q.eval (enc x).length + 2))) := by
  set n := (enc x).length
  set pv := p₁.eval n
  set Qv := q.eval n
  set M := (12 * q * p₁).eval n
  have hM_eq : M = 12 * Qv * pv := by
    simp only [M, Qv, pv, Polynomial.eval_mul, Polynomial.eval_ofNat]
  have hlen_eq : M = 2 * (6 * q).eval n * pv := by
    rw [hM_eq]; simp only [Qv, Polynomial.eval_mul, Polynomial.eval_ofNat]; ring
  have h6q : 2 * (6 * q).eval n = 12 * Qv := by
    simp only [Qv, Polynomial.eval_mul, Polynomial.eval_ofNat]; ring
  let f_base : BooleanFunction pv := fun u => V₁ (x, List.ofFn u)
  have hVamp_eq : (fun u : BitString M => Complexity.repeatMajority enc (6 * q) p₁ V₁
      (x, List.ofFn u)) =
      fun u => threshold (2 * (6 * q).eval n) ((6 * q).eval n + 1) fun i =>
        f_base (BitString.block (u ∘ Fin.cast hlen_eq.symm) i) := by
    funext u
    let u' : BitString (2 * (6 * q).eval n * pv) := u ∘ Fin.cast hlen_eq.symm
    have hofFn : List.ofFn u = List.ofFn u' := by
      refine List.ext_getElem (by simp [hlen_eq]) fun i hi _ => ?_
      simp only [List.getElem_ofFn, u', Function.comp_apply, Fin.cast_mk]
    rw [hofFn, Complexity.repeatMajority_ofFn, threshold_apply, BitString.weight,
      Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    rfl
  rw [hVamp_eq]
  have h1 := complexity_threshold_pi_le_of_le (j := (6 * q).eval n + 1) (s := sV)
    (fun i : Fin (2 * (6 * q).eval n) => fun u : BitString M =>
      f_base (BitString.block (u ∘ Fin.cast hlen_eq.symm) i)) fun i => by
    have hcomp := complexity_comp_le (I := interpretation)
      (fun u : BitString M => u ∘ fun j : Fin pv =>
        Fin.cast hlen_eq.symm (finProdFinEquiv (i, j))) (single f_base)
    rw [complexity_wiring, zero_add] at hcomp
    exact hcomp.trans hf
  refine h1.trans ?_
  rw [h6q]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right sV 2)) _

/-- Arithmetic core bounding the sample-count polynomial of `H₁` by `2 ^ (K * (n + 1))`. -/
private theorem quantified_sample_bound_le_two_pow
    {cH dH cV dV cp dp cq₀ dq₀ K₀ n pv q₀v Qv M sampVal : ℕ}
    (hpv : pv ≤ cp * (n + 1) ^ dp)
    (hq₀ : q₀v ≤ cq₀ * (n + 1) ^ dq₀)
    (hK₀ : cH * (5 * (24 * (cq₀ + 1) * (cp + 1) + 24 * (cq₀ + 1) * (cV + 3) +
        1400 * (cq₀ + 1) ^ 2 + 100) + 5) ^ dH *
      (K₀ + (max (dq₀ + dp) (max (dq₀ + dV) (2 * dq₀)) + 2) * dH + 1) ^ (2 * dH) ≤ 2 ^ K₀)
    (hQv : Qv = q₀v + 2 * (K₀ + (max (dq₀ + dp) (max (dq₀ + dV) (2 * dq₀)) + 2) * dH) * (n + 1))
    (hM : M = 12 * Qv * pv)
    (hsamp : sampVal = 12 * Qv * (cV * (n + 1) ^ dV + 2) + (2 + 12 * Qv * (2 * (12 * Qv + 2)))) :
    cH * (4 * n + 2 * M + (sampVal + M + 1) + 4) ^ dH ≤
      2 ^ ((K₀ + (max (dq₀ + dp) (max (dq₀ + dV) (2 * dq₀)) + 2) * dH) * (n + 1)) := by
  set D₀ := max (dq₀ + dp) (max (dq₀ + dV) (2 * dq₀)) + 2
  set C₀ := 24 * (cq₀ + 1) * (cp + 1) + 24 * (cq₀ + 1) * (cV + 3) + 1400 * (cq₀ + 1) ^ 2 + 100
  set E := D₀ * dH
  set K := K₀ + E
  have h1_le : 1 ≤ n + 1 := Nat.succ_pos n
  have hq_le : Qv ≤ (cq₀ + 2 * K) * (n + 1) ^ (dq₀ + 1) := by
    have hpow1 : (n + 1) ^ dq₀ ≤ (n + 1) ^ (dq₀ + 1) :=
      Nat.pow_le_pow_right h1_le (Nat.le_succ dq₀)
    have hpow2 : n + 1 ≤ (n + 1) ^ (dq₀ + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero dq₀) (n + 1)
    calc Qv = q₀v + 2 * K * (n + 1) := hQv
      _ ≤ cq₀ * (n + 1) ^ dq₀ + 2 * K * (n + 1) := Nat.add_le_add_right hq₀ _
      _ ≤ cq₀ * (n + 1) ^ (dq₀ + 1) + 2 * K * (n + 1) ^ (dq₀ + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hpow1) (Nat.mul_le_mul_left _ hpow2)
      _ = (cq₀ + 2 * K) * (n + 1) ^ (dq₀ + 1) := (Nat.add_mul _ _ _).symm
  have hM_le : M ≤ 12 * (cq₀ + 2 * K) * cp * (n + 1) ^ D₀ := by
    have hpow : (n + 1) ^ (dq₀ + 1) * (n + 1) ^ dp ≤ (n + 1) ^ D₀ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right h1_le (by omega)
    calc M = 12 * Qv * pv := hM
      _ ≤ 12 * ((cq₀ + 2 * K) * (n + 1) ^ (dq₀ + 1)) * (cp * (n + 1) ^ dp) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 12 hq_le) hpv
      _ = 12 * (cq₀ + 2 * K) * cp * ((n + 1) ^ (dq₀ + 1) * (n + 1) ^ dp) := by ring
      _ ≤ 12 * (cq₀ + 2 * K) * cp * (n + 1) ^ D₀ := Nat.mul_le_mul_left _ hpow
  have hsamp_le : sampVal ≤
      (12 * (cq₀ + 2 * K) * (cV + 2) + 2 + 300 * (cq₀ + 2 * K) ^ 2 + 50 * (cq₀ + 2 * K)) *
        (n + 1) ^ D₀ := by
    have hpowV : (n + 1) ^ (dq₀ + 1) * (n + 1) ^ dV ≤ (n + 1) ^ D₀ := by
      rw [← pow_add]; exact Nat.pow_le_pow_right h1_le (by omega)
    have hpow2 : (n + 1) ^ (dq₀ + 1) * (n + 1) ^ (dq₀ + 1) ≤ (n + 1) ^ D₀ := by
      rw [← pow_add]; exact Nat.pow_le_pow_right h1_le (by omega)
    have hpow1 : (n + 1) ^ (dq₀ + 1) ≤ (n + 1) ^ D₀ :=
      Nat.pow_le_pow_right h1_le (by omega)
    have hpow0 : 1 ≤ (n + 1) ^ D₀ := Nat.one_le_pow _ _ h1_le
    have hterm1 : 12 * Qv * (cV * (n + 1) ^ dV + 2) ≤
        12 * (cq₀ + 2 * K) * (cV + 2) * (n + 1) ^ D₀ := by
      have hcV : cV * (n + 1) ^ dV + 2 ≤ (cV + 2) * (n + 1) ^ dV := by
        have h1dV : 1 ≤ (n + 1) ^ dV := Nat.one_le_pow dV (n + 1) h1_le
        calc cV * (n + 1) ^ dV + 2 ≤ cV * (n + 1) ^ dV + 2 * (n + 1) ^ dV :=
              Nat.add_le_add_left (by omega) _
          _ = (cV + 2) * (n + 1) ^ dV := (Nat.add_mul cV 2 _).symm
      calc 12 * Qv * (cV * (n + 1) ^ dV + 2)
          ≤ 12 * ((cq₀ + 2 * K) * (n + 1) ^ (dq₀ + 1)) * ((cV + 2) * (n + 1) ^ dV) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 12 hq_le) hcV
        _ = 12 * (cq₀ + 2 * K) * (cV + 2) * ((n + 1) ^ (dq₀ + 1) * (n + 1) ^ dV) := by ring
        _ ≤ 12 * (cq₀ + 2 * K) * (cV + 2) * (n + 1) ^ D₀ := Nat.mul_le_mul_left _ hpowV
    have hterm2 : 12 * Qv * (2 * (12 * Qv + 2)) ≤
        (300 * (cq₀ + 2 * K) ^ 2 + 50 * (cq₀ + 2 * K)) * (n + 1) ^ D₀ := by
      have hqsq : Qv * Qv ≤ (cq₀ + 2 * K) ^ 2 * (n + 1) ^ D₀ := by
        calc Qv * Qv ≤ ((cq₀ + 2 * K) * (n + 1) ^ (dq₀ + 1)) *
              ((cq₀ + 2 * K) * (n + 1) ^ (dq₀ + 1)) := Nat.mul_le_mul hq_le hq_le
          _ = (cq₀ + 2 * K) ^ 2 * ((n + 1) ^ (dq₀ + 1) * (n + 1) ^ (dq₀ + 1)) := by ring
          _ ≤ (cq₀ + 2 * K) ^ 2 * (n + 1) ^ D₀ := Nat.mul_le_mul_left _ hpow2
      have hqlin : Qv ≤ (cq₀ + 2 * K) * (n + 1) ^ D₀ :=
        hq_le.trans (Nat.mul_le_mul_left _ hpow1)
      calc 12 * Qv * (2 * (12 * Qv + 2)) = 288 * (Qv * Qv) + 48 * Qv := by ring
        _ ≤ 300 * ((cq₀ + 2 * K) ^ 2 * (n + 1) ^ D₀) +
              50 * ((cq₀ + 2 * K) * (n + 1) ^ D₀) :=
            Nat.add_le_add (Nat.mul_le_mul (by decide) hqsq) (Nat.mul_le_mul (by decide) hqlin)
        _ = (300 * (cq₀ + 2 * K) ^ 2 + 50 * (cq₀ + 2 * K)) * (n + 1) ^ D₀ := by ring
    calc sampVal
        = 12 * Qv * (cV * (n + 1) ^ dV + 2) + (2 + 12 * Qv * (2 * (12 * Qv + 2))) := hsamp
      _ ≤ 12 * (cq₀ + 2 * K) * (cV + 2) * (n + 1) ^ D₀ +
            (2 * (n + 1) ^ D₀ + (300 * (cq₀ + 2 * K) ^ 2 + 50 * (cq₀ + 2 * K)) * (n + 1) ^ D₀) :=
          Nat.add_le_add hterm1 (Nat.add_le_add (by omega) hterm2)
      _ = (12 * (cq₀ + 2 * K) * (cV + 2) + 2 + 300 * (cq₀ + 2 * K) ^ 2 + 50 * (cq₀ + 2 * K)) *
            (n + 1) ^ D₀ := by ring
  have harg_le : 4 * n + 2 * M + (sampVal + M + 1) + 4 ≤
      (5 * C₀ + 5) * (K + 1) ^ 2 * (n + 1) ^ D₀ := by
    have hK_le : cq₀ + 2 * K ≤ 2 * (cq₀ + 1) * (K + 1) := by
      have hexp : 2 * (cq₀ + 1) * (K + 1) = 2 * cq₀ * K + 2 * cq₀ + 2 * K + 2 := by ring
      omega
    have hKsq : (cq₀ + 2 * K) ^ 2 ≤ 4 * (cq₀ + 1) ^ 2 * (K + 1) ^ 2 := by
      calc (cq₀ + 2 * K) ^ 2 ≤ (2 * (cq₀ + 1) * (K + 1)) ^ 2 := Nat.pow_le_pow_left hK_le 2
        _ = 4 * (cq₀ + 1) ^ 2 * (K + 1) ^ 2 := by ring
    have hK1_sq : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
    have hcq1_sq : cq₀ + 1 ≤ (cq₀ + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
    have hcq1_pos : 1 ≤ (cq₀ + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos cq₀)
    have hKsq1 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos K)
    have hpow0 : 1 ≤ (n + 1) ^ D₀ := Nat.one_le_pow _ _ h1_le
    have hn_le : n + 1 ≤ (n + 1) ^ D₀ := Nat.le_self_pow (by omega) (n + 1)
    have h1 : 12 * (cq₀ + 2 * K) * cp ≤ C₀ * (K + 1) ^ 2 := by
      have hC1 : 24 * (cq₀ + 1) * (cp + 1) ≤ C₀ := by dsimp only [C₀]; omega
      calc 12 * (cq₀ + 2 * K) * cp
          ≤ 12 * (2 * (cq₀ + 1) * (K + 1)) * (cp + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 12 hK_le) (Nat.le_succ cp)
        _ = 24 * (cq₀ + 1) * (cp + 1) * (K + 1) := by ring
        _ ≤ C₀ * (K + 1) ^ 2 := Nat.mul_le_mul hC1 hK1_sq
    have h2 : 12 * (cq₀ + 2 * K) * (cV + 2) + 2 + 300 * (cq₀ + 2 * K) ^ 2 + 50 * (cq₀ + 2 * K) ≤
        C₀ * (K + 1) ^ 2 := by
      have h2a : 12 * (cq₀ + 2 * K) * (cV + 2) ≤ 24 * (cq₀ + 1) * (cV + 3) * (K + 1) ^ 2 := by
        calc 12 * (cq₀ + 2 * K) * (cV + 2)
            ≤ 12 * (2 * (cq₀ + 1) * (K + 1)) * (cV + 3) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 12 hK_le) (Nat.le_succ (cV + 2))
          _ = 24 * (cq₀ + 1) * (cV + 3) * (K + 1) := by ring
          _ ≤ 24 * (cq₀ + 1) * (cV + 3) * (K + 1) ^ 2 := Nat.mul_le_mul_left _ hK1_sq
      have h2b : 50 * (cq₀ + 2 * K) ≤ 100 * (cq₀ + 1) ^ 2 * (K + 1) ^ 2 := by
        calc 50 * (cq₀ + 2 * K)
            ≤ 50 * (2 * (cq₀ + 1) * (K + 1)) := Nat.mul_le_mul_left 50 hK_le
          _ = 100 * ((cq₀ + 1) * (K + 1)) := by ring
          _ ≤ 100 * ((cq₀ + 1) ^ 2 * (K + 1) ^ 2) :=
              Nat.mul_le_mul_left 100 (Nat.mul_le_mul hcq1_sq hK1_sq)
          _ = 100 * (cq₀ + 1) ^ 2 * (K + 1) ^ 2 := by ring
      have h2c : 2 ≤ 100 * (cq₀ + 1) ^ 2 * (K + 1) ^ 2 := by
        calc 2 ≤ 100 * 1 * 1 := by decide
          _ ≤ 100 * (cq₀ + 1) ^ 2 * (K + 1) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 100 hcq1_pos) hKsq1
      have h2d : 300 * (cq₀ + 2 * K) ^ 2 ≤ 1200 * (cq₀ + 1) ^ 2 * (K + 1) ^ 2 := by
        calc 300 * (cq₀ + 2 * K) ^ 2
            ≤ 300 * (4 * (cq₀ + 1) ^ 2 * (K + 1) ^ 2) := Nat.mul_le_mul_left 300 hKsq
          _ = 1200 * (cq₀ + 1) ^ 2 * (K + 1) ^ 2 := by ring
      have hC2 : 24 * (cq₀ + 1) * (cV + 3) + 1400 * (cq₀ + 1) ^ 2 ≤ C₀ := by
        dsimp only [C₀]; omega
      calc 12 * (cq₀ + 2 * K) * (cV + 2) + 2 + 300 * (cq₀ + 2 * K) ^ 2 + 50 * (cq₀ + 2 * K)
          ≤ 24 * (cq₀ + 1) * (cV + 3) * (K + 1) ^ 2 + 100 * (cq₀ + 1) ^ 2 * (K + 1) ^ 2 +
              1200 * (cq₀ + 1) ^ 2 * (K + 1) ^ 2 + 100 * (cq₀ + 1) ^ 2 * (K + 1) ^ 2 :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h2a h2c) h2d) h2b
        _ = (24 * (cq₀ + 1) * (cV + 3) + 1400 * (cq₀ + 1) ^ 2) * (K + 1) ^ 2 := by ring
        _ ≤ C₀ * (K + 1) ^ 2 := Nat.mul_le_mul_right _ hC2
    have hM' : M ≤ C₀ * (K + 1) ^ 2 * (n + 1) ^ D₀ :=
      hM_le.trans (Nat.mul_le_mul_right _ h1)
    have hsamp' : sampVal ≤ C₀ * (K + 1) ^ 2 * (n + 1) ^ D₀ :=
      hsamp_le.trans (Nat.mul_le_mul_right _ h2)
    have h3 : 4 * n + 5 ≤ 5 * (K + 1) ^ 2 * (n + 1) ^ D₀ := by
      have h3a : 4 * n + 5 ≤ 5 * (n + 1) ^ D₀ := by omega
      calc 4 * n + 5 ≤ 5 * 1 * (n + 1) ^ D₀ := by simpa only [mul_one] using h3a
        _ ≤ 5 * (K + 1) ^ 2 * (n + 1) ^ D₀ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hKsq1)
    calc 4 * n + 2 * M + (sampVal + M + 1) + 4
        = (4 * n + 5) + 3 * M + sampVal := by ring
      _ ≤ 5 * (K + 1) ^ 2 * (n + 1) ^ D₀ + 3 * (C₀ * (K + 1) ^ 2 * (n + 1) ^ D₀) +
            C₀ * (K + 1) ^ 2 * (n + 1) ^ D₀ :=
          Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left 3 hM')) hsamp'
      _ = (4 * C₀ + 5) * (K + 1) ^ 2 * (n + 1) ^ D₀ := by ring
      _ ≤ (5 * C₀ + 5) * (K + 1) ^ 2 * (n + 1) ^ D₀ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hstep1 : cH * (4 * n + 2 * M + (sampVal + M + 1) + 4) ^ dH ≤
      cH * (5 * C₀ + 5) ^ dH * (K + 1) ^ (2 * dH) * (n + 1) ^ E := by
    calc cH * (4 * n + 2 * M + (sampVal + M + 1) + 4) ^ dH
        ≤ cH * ((5 * C₀ + 5) * (K + 1) ^ 2 * (n + 1) ^ D₀) ^ dH :=
          Nat.mul_le_mul_left cH (Nat.pow_le_pow_left harg_le dH)
      _ = cH * (5 * C₀ + 5) ^ dH * (K + 1) ^ (2 * dH) * (n + 1) ^ E := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  have hstep2 : (n + 1) ^ E ≤ 2 ^ (E * (n + 1)) := by
    rw [pow_mul' 2 E (n + 1)]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n + 1)).le E
  have hstep3 : cH * (5 * C₀ + 5) ^ dH * (K + 1) ^ (2 * dH) ≤ 2 ^ (K₀ * (n + 1)) :=
    hK₀.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right K₀ h1_le))
  calc cH * (4 * n + 2 * M + (sampVal + M + 1) + 4) ^ dH
      ≤ cH * (5 * C₀ + 5) ^ dH * (K + 1) ^ (2 * dH) * (n + 1) ^ E := hstep1
    _ ≤ 2 ^ (K₀ * (n + 1)) * 2 ^ (E * (n + 1)) := Nat.mul_le_mul hstep3 hstep2
    _ = 2 ^ (K * (n + 1)) := by rw [← pow_add, ← Nat.add_mul]

/-- **Quantified targeted hitting sets derandomize `PromiseBPP`.** Fix `a : ℕ` and an exception
bound `B : ℕ → ℕ` tolerating `2 ^ (M - r)` exceptional inputs whenever `M ^ a ≤ r ^ (a + 1)` (for
`a = 0`, `M ^ 0 = 1 ≤ r` gives standard `1 / 2`-dense hitting sets `B M ≥ 2 ^ (M - 1)`; for
`a ≥ 1`, this tolerates `2 ^ (M - ⌈M ^ (a / (a + 1))⌉)` exceptional inputs). If a uniform
polynomial-time targeted hitting-set generator `H M s` achieves quantified hitting for circuit size
`s` with exception bound `B M` at every instance `x`, then `PromiseBPP enc ⊆ PromiseP enc`. -/
theorem PromiseBPP_subset_PromiseP_of_quantifiedTargetedHSG
    {a : ℕ} {B : ℕ → ℕ}
    (hB : ∀ M r, 1 ≤ M → M ^ a ≤ r ^ (a + 1) → 2 ^ (M - r) ≤ B M)
    (H : ℕ → ℕ → TargetedHSG α)
    (hLen : ∀ M s x, (H M s).outLen x = M)
    (hPoly : ComputableInPolyTime (fun p : α × ℕ × ℕ => (H p.2.1 p.2.2).toWordLists p.1)
      (encPair enc (encPair encUnary encUnary)) (encList encBits))
    (hHit : ∀ M s x, 1 ≤ M → (H M s).IsQuantifiedHittingAt x s (B M)) :
    PromiseBPP enc ⊆ PromiseP enc := by
  rintro Q ⟨p, V, hV, hdec⟩
  let p₁ : Polynomial ℕ := p + 1
  let V₁ : α × List Bool → Bool := fun q => V (q.1, q.2.take (p.eval (enc q.1).length))
  have hV₁ : ComputableInPolyTime V₁ (encPair enc encBits) encBool :=
    hV.comp ((ComputableInPolyTime.fst enc encBits).prod
      (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits) (by fun_prop)))
  have hdec₁ : Q.SolvesWithBoundedError enc p₁ V₁ := solvesWithBoundedError_padOne hdec
  obtain ⟨cV, dV, hBV⟩ := exists_complexity_verifierTest_le (enc := enc) p₁ hV₁
  obtain ⟨cH, dH, hHlenBound⟩ := hPoly.polyBounded_length.exists_le
  have hp₁poly : PolynomiallyBounded (fun n => p₁.eval n) := by fun_prop
  obtain ⟨cp, dp, hcp⟩ := polynomiallyBounded_iff_le.1 hp₁poly
  let q₀ : Polynomial ℕ := Polynomial.C (2 ^ (a + 1)) * (Polynomial.C 12 * p₁) ^ a
  have hq₀poly : PolynomiallyBounded (fun n => q₀.eval n) := by fun_prop
  obtain ⟨cq₀, dq₀, hcq₀⟩ := polynomiallyBounded_iff_le.1 hq₀poly
  let D₀ : ℕ := max (dq₀ + dp) (max (dq₀ + dV) (2 * dq₀)) + 2
  let C₀ : ℕ := 24 * (cq₀ + 1) * (cp + 1) + 24 * (cq₀ + 1) * (cV + 3) + 1400 * (cq₀ + 1) ^ 2 + 100
  let E : ℕ := D₀ * dH
  obtain ⟨K₀, hK₀1, hK₀⟩ := exists_mul_pow_add_le_two_pow (cH * (5 * C₀ + 5) ^ dH) E (2 * dH)
  let K : ℕ := K₀ + E
  let q : Polynomial ℕ := q₀ + Polynomial.C (2 * K) * (Polynomial.X + 1)
  let V_amp : α × List Bool → Bool := Complexity.repeatMajority enc (6 * q) p₁ V₁
  have hVamp_poly : ComputableInPolyTime V_amp (encPair enc encBits) encBool :=
    computableInPolyTime_repeatMajority hV₁ (6 * q) p₁
  have hVamp_err := hdec₁.repeatMajority q
  let Mfun : α → ℕ := fun x => (12 * q * p₁).eval (enc x).length
  let samp : α → ℕ := fun x =>
    12 * q.eval (enc x).length * (cV * ((enc x).length + 1) ^ dV + 2) +
      (2 + 12 * q.eval (enc x).length * (2 * (12 * q.eval (enc x).length + 2)))
  let s₁fun : α → ℕ := fun x => samp x + Mfun x + 1
  let t₁bound : α → ℕ := fun x => cH * (4 * (enc x).length + 2 * Mfun x + s₁fun x + 4) ^ dH
  let s₂fun : α → ℕ := fun x => t₁bound x * (samp x + Mfun x + 1) + 1
  have hMpoly : ComputableInPolyTime Mfun enc encUnary := by dsimp only [Mfun]; fun_prop
  have hsampPoly : ComputableInPolyTime samp enc encUnary := by dsimp only [samp]; fun_prop
  have hs₁poly : ComputableInPolyTime s₁fun enc encUnary := by dsimp only [s₁fun]; fun_prop
  have ht₁poly : ComputableInPolyTime t₁bound enc encUnary := by dsimp only [t₁bound]; fun_prop
  have hs₂poly : ComputableInPolyTime s₂fun enc encUnary := by dsimp only [s₂fun]; fun_prop
  let H₁ : TargetedHSG α := TargetedHSG.param H hLen Mfun s₁fun
  let H₂ : TargetedHSG α := TargetedHSG.param H hLen Mfun s₂fun
  have hH₁poly : ComputableInPolyTime H₁.toWordLists enc (encList encBits) := by
    have heq : H₁.toWordLists = fun x => (H (Mfun x) (s₁fun x)).toWordLists x :=
      funext (TargetedHSG.toWordLists_param H hLen Mfun s₁fun)
    rw [heq]
    exact hPoly.comp (ComputableInPolyTime.id'.prod (hMpoly.prod hs₁poly))
  have hH₂poly : ComputableInPolyTime H₂.toWordLists enc (encList encBits) := by
    have heq : H₂.toWordLists = fun x => (H (Mfun x) (s₂fun x)).toWordLists x :=
      funext (TargetedHSG.toWordLists_param H hLen Mfun s₂fun)
    rw [heq]
    exact hPoly.comp (ComputableInPolyTime.id'.prod (hMpoly.prod hs₂poly))
  -- Shared per-instance parameter relations for any `x : α`.
  have hparams (x : α) :
      let n := (enc x).length
      let M := Mfun x
      let Qv := q.eval n
      let r := 2 ^ (a + 1) * (12 * p₁.eval n) ^ a + K * (n + 1)
      1 ≤ M ∧ r + K * (n + 1) = Qv ∧ r ≤ M ∧ 2 ^ (M - r) ≤ B M ∧
      complexity interpretation (single fun u : BitString M => V_amp (x, List.ofFn u)) ≤
        samp x := by
    intro n M Qv r
    have hpv1 : 1 ≤ p₁.eval n := by simp only [p₁, Polynomial.eval_add, Polynomial.eval_one]; omega
    have hM_eq : M = 12 * Qv * p₁.eval n := by
      simp only [M, Mfun, Qv, n, Polynomial.eval_mul, Polynomial.eval_ofNat]
    have hQ_eq : Qv = 2 ^ (a + 1) * (12 * p₁.eval n) ^ a + 2 * K * (n + 1) := by
      simp only [Qv, q, q₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hrQ : r + K * (n + 1) = Qv := by rw [hQ_eq]; dsimp only [r]; ring
    have hQ2r : Qv ≤ 2 * r := by rw [← hrQ]; dsimp only [r]; omega
    have hM1 : 1 ≤ M := by
      have hK1 : 1 ≤ K := le_trans hK₀1 (Nat.le_add_right K₀ E)
      have hQ1 : 1 ≤ Qv := by rw [hQ_eq]; nlinarith
      rw [hM_eq]; nlinarith
    have hrM : r ≤ M := by
      have hQM : Qv ≤ M := by rw [hM_eq]; nlinarith
      omega
    have hMar : M ^ a ≤ r ^ (a + 1) := by
      have hbase : 2 ^ a * (12 * p₁.eval n) ^ a ≤ r := by
        have h2 : 2 ^ a ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ a)
        have := Nat.mul_le_mul_right ((12 * p₁.eval n) ^ a) h2
        dsimp only [r]; omega
      calc M ^ a = (12 * p₁.eval n) ^ a * Qv ^ a := by rw [hM_eq, mul_right_comm, mul_pow]
        _ ≤ (12 * p₁.eval n) ^ a * (2 * r) ^ a :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ2r a)
        _ = (2 ^ a * (12 * p₁.eval n) ^ a) * r ^ a := by rw [mul_pow 2 r a]; ring
        _ ≤ r * r ^ a := Nat.mul_le_mul_right _ hbase
        _ = r ^ (a + 1) := by rw [pow_succ']
    have hbaseComp : complexity interpretation
        (single fun u : BitString (p₁.eval n) => V₁ (x, List.ofFn u)) ≤ cV * (n + 1) ^ dV := by
      have h := (hBV x).2 (p₁.eval n) le_rfl
      simpa only [n, List.take_of_length_le (le_of_eq List.length_ofFn)] using h
    exact ⟨hM1, hrQ, hrM, hB M r hM1 hMar, complexity_repeatMajority_le hbaseComp⟩
  refine mem_PromiseP_iff.2 ⟨twoLevelHsgDecider V_amp H₁ H₂,
    computableInPolyTime_twoLevelHsgDecider hVamp_poly hH₁poly hH₂poly, fun x hx => ?_,
    fun x hx => ?_⟩
  · set n := (enc x).length
    set M := Mfun x
    set Qv := q.eval n
    set r := 2 ^ (a + 1) * (12 * p₁.eval n) ^ a + K * (n + 1)
    obtain ⟨hM1, hrQ, hrM, hBM, hcomp_amp⟩ := hparams x
    rw [twoLevelHsgDecider_eq_twoLevelEval V_amp H₁ H₂ x (M := M) rfl rfl]
    have herr : 2 ^ Qv * rejectCard (fun u : BitString M => V_amp (x, List.ofFn u)) ≤ 2 ^ M := by
      simpa only [ErrorExponentAt, Bool.not_true, rejectCard, M, Mfun, Qv, n] using
        (hVamp_err x).1 hx
    have hL₁_le : (H₁.samples x).length ≤ t₁bound x := by
      have hlen_enc : (H₁.samples x).length ≤ (encList encBits (H₁.toWordLists x)).length := by
        simpa only [TargetedHSG.length_toWordLists] using
          length_le_length_encList_bits (H₁.toWordLists x)
      rw [TargetedHSG.toWordLists_param] at hlen_enc
      have hbound := hHlenBound (x, (M, s₁fun x))
      have hinp : (encPair enc (encPair encUnary encUnary) (x, (M, s₁fun x))).length + 1 ≤
          4 * n + 2 * M + s₁fun x + 4 := by
        simp only [length_encPair, encUnary_apply, List.length_replicate, n]; omega
      exact hlen_enc.trans (hbound.trans (Nat.mul_le_mul_left cH (Nat.pow_le_pow_left hinp dH)))
    have ht₁_le_two_pow : t₁bound x ≤ 2 ^ (K * (n + 1)) :=
      quantified_sample_bound_le_two_pow (hcp n) (hcq₀ n) hK₀
        (by
          simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_one]
          rfl)
        (by simp only [Mfun, Polynomial.eval_mul, Polynomial.eval_ofNat]; rfl) rfl
    have hrejB : (H₁.samples x).length *
        rejectCard (fun u : BitString M => V_amp (x, List.ofFn u)) ≤ B M := by
      have hmul : 2 ^ r * ((H₁.samples x).length *
          rejectCard (fun u : BitString M => V_amp (x, List.ofFn u))) ≤ 2 ^ r * 2 ^ (M - r) := by
        calc 2 ^ r * ((H₁.samples x).length *
              rejectCard (fun u : BitString M => V_amp (x, List.ofFn u)))
            ≤ 2 ^ r * (2 ^ (K * (n + 1)) *
              rejectCard (fun u : BitString M => V_amp (x, List.ofFn u))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hL₁_le.trans ht₁_le_two_pow))
          _ = 2 ^ Qv * rejectCard (fun u : BitString M => V_amp (x, List.ofFn u)) := by
              rw [← mul_assoc, ← pow_add, hrQ]
          _ ≤ 2 ^ M := herr
          _ = 2 ^ r * 2 ^ (M - r) := by rw [← pow_add, Nat.add_sub_cancel' hrM]
      exact (Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos r)).trans hBM
    have hH₂hit : H₂.IsQuantifiedHittingAt x ((H₁.samples x).length * (samp x + M + 1) + 1) (B M) :=
      (TargetedHSG.isQuantifiedHittingAt_param H hLen Mfun s₂fun (hHit M (s₂fun x) x hM1)).mono
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hL₁_le) 1) le_rfl
    exact twoLevelEval_eq_true_of_quantified (H₁ := H₁) (H₂ := H₂) rfl rfl hH₂hit hcomp_amp hrejB
  · set n := (enc x).length
    set M := Mfun x
    set Qv := q.eval n
    set r := 2 ^ (a + 1) * (12 * p₁.eval n) ^ a + K * (n + 1)
    obtain ⟨hM1, hrQ, hrM, hBM, hcomp_amp⟩ := hparams x
    rw [twoLevelHsgDecider_eq_twoLevelEval V_amp H₁ H₂ x (M := M) rfl rfl]
    have herr : 2 ^ Qv * acceptCard (fun u : BitString M => V_amp (x, List.ofFn u)) ≤ 2 ^ M := by
      simpa only [ErrorExponentAt, Bool.not_false, acceptCard, M, Mfun, Qv, n] using
        (hVamp_err x).2 hx
    have haccB : acceptCard (fun u : BitString M => V_amp (x, List.ofFn u)) ≤ B M := by
      have hrleQ : r ≤ Qv := by
        dsimp only [r, Qv, n]
        rw [← hrQ]
        exact Nat.le_add_right _ _
      have hmul : 2 ^ r * acceptCard (fun u : BitString M => V_amp (x, List.ofFn u)) ≤
          2 ^ r * 2 ^ (M - r) := by
        calc 2 ^ r * acceptCard (fun u : BitString M => V_amp (x, List.ofFn u))
            ≤ 2 ^ Qv * acceptCard (fun u : BitString M => V_amp (x, List.ofFn u)) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hrleQ)
          _ ≤ 2 ^ M := herr
          _ = 2 ^ r * 2 ^ (M - r) := by rw [← pow_add, Nat.add_sub_cancel' hrM]
      exact (Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos r)).trans hBM
    have hH₁hit : H₁.IsQuantifiedHittingAt x (samp x + M + 1) (B M) :=
      TargetedHSG.isQuantifiedHittingAt_param H hLen Mfun s₁fun (hHit M (s₁fun x) x hM1)
    exact twoLevelEval_eq_false_of_quantified (H₁ := H₁) (H₂ := H₂) rfl rfl hH₁hit hcomp_amp haccB

/-- **Quantified targeted hitting sets imply `P = BPP`.** -/
theorem P_eq_BPP_of_quantifiedTargetedHSG
    {a : ℕ} {B : ℕ → ℕ}
    (hB : ∀ M r, 1 ≤ M → M ^ a ≤ r ^ (a + 1) → 2 ^ (M - r) ≤ B M)
    (H : ℕ → ℕ → TargetedHSG α)
    (hLen : ∀ M s x, (H M s).outLen x = M)
    (hPoly : ComputableInPolyTime (fun p : α × ℕ × ℕ => (H p.2.1 p.2.2).toWordLists p.1)
      (encPair enc (encPair encUnary encUnary)) (encList encBits))
    (hHit : ∀ M s x, 1 ≤ M → (H M s).IsQuantifiedHittingAt x s (B M)) :
    P enc = BPP enc :=
  P_subset_BPP.antisymm fun _ hA =>
    ofSet_mem_PromiseP.1
      (PromiseBPP_subset_PromiseP_of_quantifiedTargetedHSG hB H hLen hPoly hHit
        (ofSet_mem_PromiseBPP.2 hA))

/-- **Standard (`1 / 2`-dense) targeted hitting sets derandomize `PromiseBPP`.** Instant
specialization (`a = 0`) of `PromiseBPP_subset_PromiseP_of_quantifiedTargetedHSG`. -/
theorem PromiseBPP_subset_PromiseP_of_targetedHSG
    (H : ℕ → ℕ → TargetedHSG α)
    (hLen : ∀ M s x, (H M s).outLen x = M)
    (hPoly : ComputableInPolyTime (fun p : α × ℕ × ℕ => (H p.2.1 p.2.2).toWordLists p.1)
      (encPair enc (encPair encUnary encUnary)) (encList encBits))
    (hHit : ∀ M s x, 1 ≤ M → (H M s).IsHittingAt x s (1 / 2)) :
    PromiseBPP enc ⊆ PromiseP enc := by
  refine PromiseBPP_subset_PromiseP_of_quantifiedTargetedHSG (a := 0) (B := fun M => 2 ^ (M - 1))
    (fun M r _ hr => Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_left (by simpa using hr) M))
    H hLen hPoly fun M s x hM => ?_
  refine TargetedHSG.isQuantifiedHittingAt_of_isHittingAt (hHit M s x hM) ?_
  rw [hLen M s x]
  have hpow : (2 : ℝ) ^ M = 2 * 2 ^ (M - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hM]
  have hpos : (0 : ℝ) < 2 ^ (M - 1) := by positivity
  rw [hpow, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  linarith

/-- **Standard (`1 / 2`-dense) targeted hitting sets imply `P = BPP`.** -/
theorem P_eq_BPP_of_targetedHSG
    (H : ℕ → ℕ → TargetedHSG α)
    (hLen : ∀ M s x, (H M s).outLen x = M)
    (hPoly : ComputableInPolyTime (fun p : α × ℕ × ℕ => (H p.2.1 p.2.2).toWordLists p.1)
      (encPair enc (encPair encUnary encUnary)) (encList encBits))
    (hHit : ∀ M s x, 1 ≤ M → (H M s).IsHittingAt x s (1 / 2)) :
    P enc = BPP enc :=
  P_subset_BPP.antisymm fun _ hA =>
    ofSet_mem_PromiseP.1
      (PromiseBPP_subset_PromiseP_of_targetedHSG H hLen hPoly hHit (ofSet_mem_PromiseBPP.2 hA))

/-- **Uniform derandomization of `PromiseBPP` from polynomial-time targeted PRGs.** If for every
polynomial coin bound `M` and circuit size bound `s` there is a targeted PRG `G` with logarithmic
seed length (`2 ^ G.seedLen x` polynomially bounded), polynomial-time seed evaluation, and error at
most `1 / 7` against circuits of size `s(|enc x|)`, then `PromiseBPP enc ⊆ PromiseP enc`. -/
theorem PromiseBPP_subset_PromiseP_of_targetedPRG
    (hPRG : ∀ (M s : Polynomial ℕ), ∃ G : TargetedPRG α,
      (∀ x, M.eval (enc x).length ≤ G.outLen x) ∧
      ComputableInPolyTime G.seedLen enc encUnary ∧
      PolyBounded (fun x => (enc x).length) (fun x => 2 ^ G.seedLen x) ∧
      ComputableInPolyTime (fun p : α × List Bool => G.toWordMap p.1 p.2)
        (encPair enc encBits) encBits ∧
      ∀ x, G.FoolsAt x (s.eval (enc x).length) (1 / 7)) :
    PromiseBPP enc ⊆ PromiseP enc := by
  rintro Q ⟨p, V, hV, hdec⟩
  obtain ⟨c, a, hB⟩ := exists_complexity_verifierTest_le (enc := enc) p hV
  let sPoly : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ a
  obtain ⟨G, hGlen, hGseed, hGbud, hGpoly, hGfool⟩ := hPRG p sPoly
  let gen : α → List Bool → List Bool := fun x z => (G.toWordMap x z).take (p.eval (enc x).length)
  have hgen : ComputableInPolyTime (fun q : α × List Bool => gen q.1 q.2)
      (encPair enc encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput hGpoly (by fun_prop)
  refine mem_PromiseP_iff.2 ⟨seedDecider V gen G.seedLen,
    computableInPolyTime_seedDecider hV hgen hGseed hGbud, ?_, ?_⟩
  all_goals
    intro x hx
    set m := p.eval (enc x).length
    have hm : m ≤ G.outLen x := hGlen x
    let test : BooleanFunction (G.outLen x) := fun y => V (x, (List.ofFn y).take m)
    have hcomp : complexity interpretation (single test) ≤ sPoly.eval (enc x).length := by
      simpa only [sPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using
        (hB x).2 (G.outLen x) hm
    have hadv : (G.toGenerator x).advantage (fun y => PMF.pure (test y)) ≤ 1 / 7 :=
      hGfool x test hcomp
    rw [Generator.advantage_pure_eq] at hadv
    have hseeds : #{z : BitString (G.seedLen x) | test (G.eval x z) = true} =
        #{z : Fin (G.seedLen x) → Bool | V (x, gen x (List.ofFn z)) = true} := by
      refine congrArg Finset.card (Finset.filter_congr fun z _ => ?_)
      simp only [test, gen, m, TargetedPRG.toWordMap, BitString.ofList_ofFn]
    have hstrings : (#{y : BitString (G.outLen x) | test y = true} : ℝ) / 2 ^ G.outLen x =
        acceptCount V x m / 2 ^ m := by
      simp only [test, acceptCount, BitString.card_filter_take hm fun w => V (x, w) = true]
      rw [← pow_sub_mul_pow 2 hm]
      push_cast
      field_simp
    have hgap : |(#{z : Fin (G.seedLen x) → Bool | V (x, gen x (List.ofFn z)) = true} : ℝ) /
        2 ^ G.seedLen x - acceptCount V x m / 2 ^ m| < 1 / 6 := by
      rw [← hseeds, ← hstrings]
      change |(#{z : BitString (G.seedLen x) | test (G.eval x z) = true} : ℝ) / 2 ^ G.seedLen x -
        #{y : BitString (G.outLen x) | test y = true} / 2 ^ G.outLen x| ≤ 1 / 7 at hadv
      linarith
  · exact seedDecider_eq_of_boundedError (b := true)
      (fun _ => boundedErrorAt_true_iff.1 ((hdec x).1 hx)) (fun h => Bool.noConfusion h)
      gen G.seedLen hgap
  · exact seedDecider_eq_of_boundedError (b := false)
      (fun h => Bool.noConfusion h) (fun _ => boundedErrorAt_false_iff.1 ((hdec x).2 hx))
      gen G.seedLen hgap

/-- **Uniform derandomization `P = BPP` from polynomial-time targeted PRGs.** -/
theorem P_eq_BPP_of_targetedPRG
    (hPRG : ∀ (M s : Polynomial ℕ), ∃ G : TargetedPRG α,
      (∀ x, M.eval (enc x).length ≤ G.outLen x) ∧
      ComputableInPolyTime G.seedLen enc encUnary ∧
      PolyBounded (fun x => (enc x).length) (fun x => 2 ^ G.seedLen x) ∧
      ComputableInPolyTime (fun p : α × List Bool => G.toWordMap p.1 p.2)
        (encPair enc encBits) encBits ∧
      ∀ x, G.FoolsAt x (s.eval (enc x).length) (1 / 7)) :
    P enc = BPP enc :=
  P_subset_BPP.antisymm fun _ hA =>
    ofSet_mem_PromiseP.1
      (PromiseBPP_subset_PromiseP_of_targetedPRG hPRG (ofSet_mem_PromiseBPP.2 hA))

end UniformDerandomization

/-! ### : Uniform hardness-vs-randomness bootstrapping theorems -/

section UniformBootstrapping

/-- **The targeted avoidance language** of a targeted hitting-set generator `H` on bit words. A
word `w` of length `N` is split into prefix `x = w.take (N / 2)` and middle block
`y = (w.drop (N / 2)).take (N / 2)` (ignoring a trailing bit when `N` is odd); `w` belongs to the
language if and only if `y` avoids `H.toWordLists x`. -/
def targetedAvoidanceLanguage (H : TargetedHSG (List Bool)) : Language Bool :=
  {w : List Bool |
    (w.drop (w.length / 2)).take (w.length / 2) ∉ H.toWordLists (w.take (w.length / 2))}

/-- Substitution hardwiring the first `n = N / 2` bits to `x`, routing the next `n` bits from the
input `y`, and setting any remaining trailing bit (when `N` is odd) to `false`. -/
private def splitHardwire (N : ℕ) (x : BitString (N / 2)) (i : Fin N) : Fin (N / 2) ⊕ Bool :=
  if h₁ : i.val < N / 2 then .inr (x ⟨i.val, h₁⟩)
  else if h₂ : i.val < 2 * (N / 2) then .inl ⟨i.val - N / 2, by omega⟩
  else .inr false

private theorem ofFn_substitute_splitHardwire (N : ℕ) (x y : BitString (N / 2)) :
    (List.ofFn (substitute (splitHardwire N x) y)).take (N / 2) = List.ofFn x ∧
    ((List.ofFn (substitute (splitHardwire N x) y)).drop (N / 2)).take (N / 2) = List.ofFn y := by
  have hhalf : N / 2 ≤ N := Nat.div_le_self N 2
  have h2half : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
  constructor
  · refine List.ext_getElem (by simp [hhalf]) fun i hi _ => ?_
    have hi' : i < N / 2 := by simpa [hhalf] using hi
    simp only [List.getElem_take, List.getElem_ofFn, substitute, splitHardwire, hi', dite_true,
      Sum.elim_inr, id_eq]
  · refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    have hi' : i < N / 2 := by simp at hi; omega
    have hnot1 : ¬ (N / 2 + i < N / 2) := by omega
    have hlt2 : N / 2 + i < 2 * (N / 2) := by omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, substitute, splitHardwire,
      hnot1, dite_false, hlt2, dite_true, Sum.elim_inl, Nat.add_sub_cancel_left]

/-- **Circuit lower bound from a single working target.** If at length `n = N / 2` there exists at
least one target word `x₀` of length `n` with `H.outLen x₀ = n` on which `H` is mildly nontrivial
(`#(H.image x₀) ≤ B`) and achieves quantified `(s + 2, B)`-hitting, then the `N`-th slice of
`targetedAvoidanceLanguage H` requires strictly more than `s` De Morgan gates. -/
theorem lt_complexity_slice_targetedAvoidanceLanguage {H : TargetedHSG (List Bool)} {N s B : ℕ}
    {x₀ : List Bool} (hx₀ : x₀.length = N / 2) (hLen : H.outLen x₀ = N / 2)
    (hCard : (H.image x₀).card ≤ B) (hHit : H.IsQuantifiedHittingAt x₀ (s + 2) B) :
    s < complexity interpretation (single ((targetedAvoidanceLanguage H).slice N)) := by
  by_contra hle
  push Not at hle
  let xBits : BitString (N / 2) := BitString.ofList (N / 2) x₀
  have hxBits : List.ofFn xBits = x₀ := by
    rw [BitString.ofFn_ofList_eq_take, ← hx₀, List.take_left]
  let g : BooleanFunction (H.outLen x₀) := fun y =>
    (targetedAvoidanceLanguage H).slice N
      (substitute (splitHardwire N xBits) (y ∘ Fin.cast hLen.symm))
  have hg_comp : complexity interpretation (single g) ≤ s + 2 := by
    let g0 : BooleanFunction (N / 2) := fun y =>
      (targetedAvoidanceLanguage H).slice N (substitute (splitHardwire N xBits) y)
    have hg0 : complexity interpretation (single g0) ≤ s + 2 :=
      (complexity_substitute_le (splitHardwire N xBits) _).trans (Nat.add_le_add_right hle 2)
    have hcomp := complexity_comp_le (I := interpretation)
      (fun y : BitString (H.outLen x₀) => y ∘ Fin.cast hLen.symm) (single g0)
    rw [complexity_wiring, zero_add] at hcomp
    exact hcomp.trans hg0
  have hg_iff (y : BitString (H.outLen x₀)) : g y = true ↔ y ∉ H.samples x₀ := by
    dsimp only [g]
    rw [Language.slice_eq_true_iff]
    let w : List Bool := List.ofFn (substitute (splitHardwire N xBits) (y ∘ Fin.cast hLen.symm))
    change (w.drop (w.length / 2)).take (w.length / 2) ∉ H.toWordLists (w.take (w.length / 2)) ↔ _
    have hw_len : w.length = N := List.length_ofFn
    have hw_take : w.take (N / 2) = x₀ :=
      (ofFn_substitute_splitHardwire N xBits (y ∘ Fin.cast hLen.symm)).1.trans hxBits
    have hw_drop : (w.drop (N / 2)).take (N / 2) = List.ofFn y := by
      rw [(ofFn_substitute_splitHardwire N xBits (y ∘ Fin.cast hLen.symm)).2]
      refine List.ext_getElem (by simp [hLen]) fun i hi _ => ?_
      simp only [List.getElem_ofFn, Function.comp_apply, Fin.cast_mk]
    rw [hw_len, hw_take, hw_drop]
    simp only [TargetedHSG.toWordLists, List.mem_map]
    constructor
    · intro h hy
      exact h ⟨y, hy, rfl⟩
    · rintro h ⟨y', hy', hEq⟩
      have hyeq : y' = y := by
        have := congrArg (BitString.ofList (H.outLen x₀)) hEq
        simpa only [BitString.ofList_ofFn] using this
      exact h (hyeq ▸ hy')
  have hg_rej : rejectCard g ≤ B := by
    rw [rejectCard]
    have hfilt : (univ.filter fun y : BitString (H.outLen x₀) => g y = false) = H.image x₀ := by
      ext y
      simp only [mem_filter, mem_univ, true_and, TargetedHSG.mem_image, ← Bool.not_eq_true,
        hg_iff, not_not]
    rw [hfilt]
    exact hCard
  obtain ⟨y, hy, hgy⟩ := hHit g hg_comp hg_rej
  exact (hg_iff y).1 hgy hy

/-- **Uniform polynomial-time membership of `targetedAvoidanceLanguage H` in `P`.** -/
theorem targetedAvoidanceLanguage_mem_P {H : TargetedHSG (List Bool)}
    (hPoly : ComputableInPolyTime H.toWordLists encBits (encList encBits)) :
    (targetedAvoidanceLanguage H : Set (List Bool)) ∈ P encBits := by
  let half : List Bool → ℕ := fun w => w.length / 2
  have hhalf : ComputableInPolyTime half encBits encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp ComputableInPolyTime.length_bits
  have hx : ComputableInPolyTime (fun w : List Bool => w.take (half w)) encBits encBits :=
    ComputableInPolyTime.bitsTakeWithInput .id' hhalf
  have hy : ComputableInPolyTime (fun w : List Bool => (w.drop (half w)).take (half w))
      encBits encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput .id' hhalf) hhalf
  let decideMem : List Bool → Bool := fun w =>
    decide ((w.drop (half w)).take (half w) ∉ H.toWordLists (w.take (half w)))
  have hdec : ComputableInPolyTime decideMem encBits encBool :=
    ComputableInPolyTime.decide_not (ComputableInPolyTime.decide_mem (hPoly.comp hx) hy)
  refine ⟨decideMem, hdec, fun w => ?_⟩
  simp only [targetedAvoidanceLanguage, Set.mem_ofPred_eq, decideMem, half, decide_eq_true_eq]

/-- **Uniform exponential-time membership of `targetedAvoidanceLanguage H` in `E`.** If
`H.toWordLists` runs in time and space `O(2 ^ (k * |x|))`, then `targetedAvoidanceLanguage H`
belongs to `E encBits`. -/
theorem targetedAvoidanceLanguage_mem_E {H : TargetedHSG (List Bool)} {k : ℕ}
    (hTime : ComputableInO H.toWordLists encBits (encList encBits)
      (fun x => 2 ^ (k * x.length)) (fun x => 2 ^ (k * x.length))) :
    (targetedAvoidanceLanguage H : Set (List Bool)) ∈ E encBits := by
  let cut : List Bool × ℕ → ℕ := fun q => min (q.1.length / 2) (Nat.log 2 q.2)
  have hcut : ComputableInPolyTime cut (encPair encBits encUnary) encUnary := by
    have h1 : ComputableInPolyTime (fun q : List Bool × ℕ => q.1.length / 2)
        (encPair encBits encUnary) encUnary :=
      (ComputableInPolyTime.unary_div_const 2).comp
        (ComputableInPolyTime.length_bits.comp (.fst encBits encUnary))
    have h2 : ComputableInPolyTime (fun q : List Bool × ℕ => Nat.log 2 q.2)
        (encPair encBits encUnary) encUnary :=
      ComputableInPolyTime.binary_log_two.comp
        (ComputableInPolyTime.unary_to_binary.comp (.snd encBits encUnary))
    simpa only [cut, Nat.min_def] using ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.unary_le' h1 h2) h1 h2
  have hpow_le (q : List Bool × ℕ) : 2 ^ cut q ≤ q.2 + 1 := by
    rcases Nat.eq_zero_or_pos q.2 with h0 | hpos
    · simp only [cut, h0, Nat.log_zero_right, Nat.min_zero, pow_zero, zero_add, le_refl]
    · calc 2 ^ cut q ≤ 2 ^ Nat.log 2 q.2 := Nat.pow_le_pow_right two_pos (min_le_right _ _)
        _ ≤ q.2 := Nat.pow_log_le_self 2 hpos.ne'
        _ ≤ q.2 + 1 := Nat.le_succ _
  have hbudget : PolyBounded (fun q : List Bool × ℕ => (encPair encBits encUnary q).length)
      fun q => 2 ^ (k * cut q) := by
    have h1 : PolyBounded (fun q : List Bool × ℕ => (encPair encBits encUnary q).length)
        fun q => q.2 + 1 := by
      have hsnd := (ComputableInPolyTime.snd encBits encUnary).polyBounded_length
      refine hsnd.add (.const 1) |>.mono fun q => ?_
      simp only [encUnary_apply, List.length_replicate, le_refl]
    refine (h1.pow k).mono fun q => ?_
    rw [mul_comm k, pow_mul]
    exact Nat.pow_le_pow_left (hpow_le q) k
  have hTmono : Monotone fun n : ℕ => 2 ^ (k * n) := fun a b hab =>
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left k hab)
  have hHpad : ComputableInPolyTime (fun q : List Bool × ℕ => H.toWordLists (q.1.take (cut q)))
      (encPair encBits encUnary) (encList encBits) := by
    have htake := ComputableInO.computableInPolyTime_take hTmono hTime hcut hbudget
    exact htake.comp ((ComputableInPolyTime.id' (encIn := encPair encBits encUnary)).prod
      (.fst encBits encUnary))
  have hhalf : ComputableInPolyTime (fun q : List Bool × ℕ => q.1.length / 2)
      (encPair encBits encUnary) encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp
      (ComputableInPolyTime.length_bits.comp (.fst encBits encUnary))
  have hy : ComputableInPolyTime
      (fun q : List Bool × ℕ => (q.1.drop (q.1.length / 2)).take (q.1.length / 2))
      (encPair encBits encUnary) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput (.fst encBits encUnary) hhalf) hhalf
  let Ψ : List Bool × ℕ → Bool := fun q =>
    decide ((q.1.drop (q.1.length / 2)).take (q.1.length / 2) ∉ H.toWordLists (q.1.take (cut q)))
  have hΨ : ComputableInPolyTime Ψ (encPair encBits encUnary) encBool :=
    ComputableInPolyTime.decide_not (ComputableInPolyTime.decide_mem hHpad hy)
  have hmem := setOf_mem_E_of_computableInPolyTime_pad hΨ
  have heq : (targetedAvoidanceLanguage H : Set (List Bool)) =
      {w : List Bool | Ψ (w, 2 ^ w.length) = true} := by
    ext w
    have hcut_eq : cut (w, 2 ^ w.length) = w.length / 2 := by
      simp only [cut, Nat.log_pow one_lt_two, Nat.min_eq_left (Nat.div_le_self w.length 2)]
    change ((w.drop (w.length / 2)).take (w.length / 2) ∉ H.toWordLists (w.take (w.length / 2))) ↔
      decide ((w.drop (w.length / 2)).take (w.length / 2) ∉
        H.toWordLists (w.take (cut (w, 2 ^ w.length)))) = true
    rw [decide_eq_true_eq, hcut_eq]
  rwa [heq]

/-- **Exponential circuit lower bound in `E` from mildly nontrivial exponential-time targeted
hitting sets.** If `H` is computable in time `2 ^ O(n)` and for all large `n` there is at least one
target `x₀` of length `n` with `H.outLen x₀ = n`, `#(H.image x₀) ≤ B n`, and
`H.IsQuantifiedHittingAt x₀ ⌈2 ^ (γ * n)⌉₊ (B n)`, then `targetedAvoidanceLanguage H` belongs to
`E encBits` and eventually requires circuits of size `2 ^ ((γ / 3) * N)`. -/
theorem exists_mem_E_two_pow_le_complexity_of_targetedHSG
    {H : TargetedHSG (List Bool)} {k : ℕ} {γ : ℝ} {B : ℕ → ℕ}
    (hγ : 0 < γ)
    (hTime : ComputableInO H.toWordLists encBits (encList encBits)
      (fun x => 2 ^ (k * x.length)) (fun x => 2 ^ (k * x.length)))
    (hTarget : ∀ᶠ n : ℕ in atTop, ∃ x₀ : List Bool,
      x₀.length = n ∧ H.outLen x₀ = n ∧ (H.image x₀).card ≤ B n ∧
      H.IsQuantifiedHittingAt x₀ ⌈(2 : ℝ) ^ (γ * n)⌉₊ (B n)) :
    (targetedAvoidanceLanguage H : Set (List Bool)) ∈ E encBits ∧
    ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ^ ((γ / 3) * N) ≤
        complexity interpretation (single ((targetedAvoidanceLanguage H).slice N)) := by
  refine ⟨targetedAvoidanceLanguage_mem_E hTime, ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hTarget
  -- Find `M₀` so that `γ * (N / 2) ≥ (γ / 3) * N + 1` for all `N ≥ max M₀ 12`.
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (6 / γ + 12)
  filter_upwards [eventually_ge_atTop (max (2 * n₀ + 2) (max M₀ 12))] with N hN
  have hN2 : n₀ ≤ N / 2 := by
    have : 2 * n₀ + 2 ≤ N := le_trans (le_max_left _ _) hN
    omega
  obtain ⟨x₀, hx₀len, hHlen, hCard, hHit⟩ := hn₀ (N / 2) hN2
  set s := ⌈(2 : ℝ) ^ (γ * (N / 2 : ℕ))⌉₊ - 2
  have hN12 : 12 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNM₀ : (M₀ : ℝ) ≤ N := by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hγN : 6 + 12 * γ ≤ γ * N := by
    have hlt : 6 / γ + 12 < N := lt_of_lt_of_le hM₀ hNM₀
    have hmul := mul_lt_mul_of_pos_left hlt hγ
    have hcancel : γ * (6 / γ + 12) = 6 + 12 * γ := by field_simp
    linarith
  have hdiff : (γ / 3) * N + 1 ≤ γ * (N / 2 : ℕ) := by
    have hdiv : ((N : ℝ) - 1) / 2 ≤ (N / 2 : ℕ) := by
      have hnat : N - 1 ≤ 2 * (N / 2) := by omega
      have hreal : ((N - 1 : ℕ) : ℝ) ≤ 2 * (N / 2 : ℕ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hreal
      linarith
    have hmul : γ * (((N : ℝ) - 1) / 2) ≤ γ * (N / 2 : ℕ) :=
      mul_le_mul_of_nonneg_left hdiv hγ.le
    linarith
  have hpow_ge : (2 : ℝ) ^ ((γ / 3) * N) * 2 ≤ (2 : ℝ) ^ (γ * (N / 2 : ℕ)) := by
    calc (2 : ℝ) ^ ((γ / 3) * N) * 2
        = (2 : ℝ) ^ ((γ / 3) * N + 1) := by rw [Real.rpow_add two_pos, Real.rpow_one]
      _ ≤ (2 : ℝ) ^ (γ * (N / 2 : ℕ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hdiff
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((γ / 3) * N) := by
    have hexp : (1 : ℝ) ≤ (γ / 3) * N := by linarith
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((γ / 3) * N) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
  have hceil_ge : 2 ≤ ⌈(2 : ℝ) ^ (γ * (N / 2 : ℕ))⌉₊ := by
    have h2lt : (2 : ℝ) ≤ (2 : ℝ) ^ (γ * (N / 2 : ℕ)) := by linarith
    exact_mod_cast h2lt.trans (Nat.le_ceil _)
  have hs2 : s + 2 = ⌈(2 : ℝ) ^ (γ * (N / 2 : ℕ))⌉₊ := Nat.sub_add_cancel hceil_ge
  have hlt := lt_complexity_slice_targetedAvoidanceLanguage (s := s) hx₀len hHlen hCard (hs2 ▸ hHit)
  have hreal_lt : (s : ℝ) <
      complexity interpretation (single ((targetedAvoidanceLanguage H).slice N)) := by
    exact_mod_cast hlt
  have hs_ge : (2 : ℝ) ^ ((γ / 3) * N) ≤ s := by
    rw [show (s : ℝ) = (⌈(2 : ℝ) ^ (γ * (N / 2 : ℕ))⌉₊ : ℝ) - 2 by
      rw [Nat.cast_sub hceil_ge, Nat.cast_ofNat]]
    have hle_ceil : (2 : ℝ) ^ (γ * (N / 2 : ℕ)) ≤ ⌈(2 : ℝ) ^ (γ * (N / 2 : ℕ))⌉₊ := Nat.le_ceil _
    linarith
  exact hs_ge.trans hreal_lt.le

/-- **Full uniform derandomization of `PromiseBPP` from mildly nontrivial exponential-time targeted
hitting sets.** Any `2 ^ O(n)`-time targeted quantified hitting-set generator succeeding on even
one target per sufficiently large length for size `2 ^ (γ n)` bootstraps via
`targetedAvoidanceLanguage`, worst-case-to-average-case hardness encoding, and the Nisan–Wigderson
generator to `PromiseBPP enc ⊆ PromiseP enc`. -/
theorem PromiseBPP_subset_PromiseP_of_expTime_targetedHSG
    {H : TargetedHSG (List Bool)} {k : ℕ} {γ : ℝ} {B : ℕ → ℕ}
    (hγ : 0 < γ)
    (hTime : ComputableInO H.toWordLists encBits (encList encBits)
      (fun x => 2 ^ (k * x.length)) (fun x => 2 ^ (k * x.length)))
    (hTarget : ∀ᶠ n : ℕ in atTop, ∃ x₀ : List Bool,
      x₀.length = n ∧ H.outLen x₀ = n ∧ (H.image x₀).card ≤ B n ∧
      H.IsQuantifiedHittingAt x₀ ⌈(2 : ℝ) ^ (γ * n)⌉₊ (B n))
    {α : Type} (enc : α ↪ List Bool) :
    PromiseBPP enc ⊆ PromiseP enc := by
  obtain ⟨hE, hHard⟩ := exists_mem_E_two_pow_le_complexity_of_targetedHSG hγ hTime hTarget
  have hγ3 : 0 < γ / 3 := by positivity
  exact PromiseBPP_subset_PromiseP_of_isAverageCaseHard
    (Cslib.HardnessEncoding.encodedLanguage_mem_E hE (Cslib.HardnessEncoding.blockFactor (γ / 3)))
    (c := Cslib.HardnessEncoding.hardnessDivisor (γ / 3))
    (by unfold Cslib.HardnessEncoding.hardnessDivisor; positivity)
    (by
      simpa only [Cslib.HardnessEncoding.slice_encodedLanguage] using
        Cslib.HardnessEncoding.eventually_isAverageCaseHard_encodedSlice hγ3 hHard)
    enc

/-- **`P = BPP` from mildly nontrivial exponential-time targeted hitting sets.** -/
theorem P_eq_BPP_of_expTime_targetedHSG
    {H : TargetedHSG (List Bool)} {k : ℕ} {γ : ℝ} {B : ℕ → ℕ}
    (hγ : 0 < γ)
    (hTime : ComputableInO H.toWordLists encBits (encList encBits)
      (fun x => 2 ^ (k * x.length)) (fun x => 2 ^ (k * x.length)))
    (hTarget : ∀ᶠ n : ℕ in atTop, ∃ x₀ : List Bool,
      x₀.length = n ∧ H.outLen x₀ = n ∧ (H.image x₀).card ≤ B n ∧
      H.IsQuantifiedHittingAt x₀ ⌈(2 : ℝ) ^ (γ * n)⌉₊ (B n))
    {α : Type} (enc : α ↪ List Bool) :
    P enc = BPP enc :=
  P_subset_BPP.antisymm fun _ hA =>
    ofSet_mem_PromiseP.1
      (PromiseBPP_subset_PromiseP_of_expTime_targetedHSG hγ hTime hTarget enc
        (ofSet_mem_PromiseBPP.2 hA))

/-- **Bootstrapping from saving a single bit in exponential time.** If a `2 ^ O(n)`-time targeted
hitting-set generator emits at most `2 ^ (n - 1)` strings on at least one target `x₀` of length `n`
and hits `1 / 2`-dense circuits of size `2 ^ (γ n)` at `x₀`, then `P enc = BPP enc`. -/
theorem P_eq_BPP_of_expTime_targetedHSG_half
    {H : TargetedHSG (List Bool)} {k : ℕ} {γ : ℝ}
    (hγ : 0 < γ)
    (hTime : ComputableInO H.toWordLists encBits (encList encBits)
      (fun x => 2 ^ (k * x.length)) (fun x => 2 ^ (k * x.length)))
    (hTarget : ∀ᶠ n : ℕ in atTop, ∃ x₀ : List Bool,
      x₀.length = n ∧ H.outLen x₀ = n ∧ (H.image x₀).card ≤ 2 ^ (n - 1) ∧
      H.IsHittingAt x₀ ⌈(2 : ℝ) ^ (γ * n)⌉₊ (1 / 2))
    {α : Type} (enc : α ↪ List Bool) :
    P enc = BPP enc := by
  refine P_eq_BPP_of_expTime_targetedHSG (B := fun n => 2 ^ (n - 1)) hγ hTime ?_ enc
  filter_upwards [hTarget, eventually_ge_atTop 1] with n ⟨x₀, hx₀, hLen, hCard, hHit⟩ hn1
  refine ⟨x₀, hx₀, hLen, hCard, TargetedHSG.isQuantifiedHittingAt_of_isHittingAt hHit ?_⟩
  rw [hLen]
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn1]
  have hpos : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  rw [hpow, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  linarith

/-- **Superpolynomial circuit lower bound in `E` (`E ⊄ P/poly`).** If a `2 ^ O(n)`-time targeted
quantified hitting-set generator is mildly nontrivial and hits circuits of every polynomial size
`n ^ d` on at least one target of each large length `n`, then
`targetedAvoidanceLanguage H ∈ E encBits` and `targetedAvoidanceLanguage H ∉ PPoly`. -/
theorem exists_mem_E_not_mem_PPoly_of_targetedHSG
    {H : TargetedHSG (List Bool)} {k : ℕ} {B : ℕ → ℕ}
    (hTime : ComputableInO H.toWordLists encBits (encList encBits)
      (fun x => 2 ^ (k * x.length)) (fun x => 2 ^ (k * x.length)))
    (hTarget : ∀ d : ℕ, ∀ᶠ n : ℕ in atTop, ∃ x₀ : List Bool,
      x₀.length = n ∧ H.outLen x₀ = n ∧ (H.image x₀).card ≤ B n ∧
      H.IsQuantifiedHittingAt x₀ (n ^ d) (B n)) :
    (targetedAvoidanceLanguage H : Set (List Bool)) ∈ E encBits ∧
    targetedAvoidanceLanguage H ∉ PPoly := by
  refine ⟨targetedAvoidanceLanguage_mem_E hTime, fun hPPoly => ?_⟩
  obtain ⟨c, hSIZE⟩ := mem_PPoly_iff_exists_mem_SIZE.1 hPPoly
  -- Choose `d = c + 2` so `n ^ d` beats `c * (2 * n + 1) ^ c + 2` for large `n`.
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hTarget (c + 2))
  let n : ℕ := max n₀ (max (c * 3 ^ c + 3) 4)
  have hn₀' : n₀ ≤ n := le_max_left _ _
  have hn3 : c * 3 ^ c + 3 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨x₀, hx₀, hLen, hCard, hHit⟩ := hn₀ n hn₀'
  have h2n : (2 * n) / 2 = n := Nat.mul_div_cancel_left n two_pos
  have hs_le : c * (2 * n + 1) ^ c + 2 ≤ n ^ (c + 2) := by
    have h2n1 : 2 * n + 1 ≤ 3 * n := by omega
    have hpow : (2 * n + 1) ^ c ≤ 3 ^ c * n ^ c := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h2n1 c
    have hn_le : 1 ≤ n ^ c := Nat.one_le_pow c n (by omega)
    have hn_sq : n ^ (c + 2) = n * n * n ^ c := by
      rw [pow_add, pow_two]; ring
    calc c * (2 * n + 1) ^ c + 2
        ≤ c * (3 ^ c * n ^ c) + 2 * n ^ c := by nlinarith
      _ = (c * 3 ^ c + 2) * n ^ c := by ring
      _ ≤ n * n ^ c := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n * n * n ^ c := Nat.mul_le_mul_right _ (by nlinarith)
      _ = n ^ (c + 2) := hn_sq.symm
  have hlt := lt_complexity_slice_targetedAvoidanceLanguage (N := 2 * n) (s := c * (2 * n + 1) ^ c)
    (hx₀.trans h2n.symm) (hLen.trans h2n.symm) hCard (hHit.mono hs_le le_rfl)
  exact hlt.not_ge (hSIZE (2 * n))

/-- **Fixed-polynomial circuit lower bounds in `P`.** A polynomial-time targeted hitting-set
generator that is mildly nontrivial and hits circuits of size `s n + 2` at some target of length
`n` places `targetedAvoidanceLanguage H` in `P encBits` and outside
`SIZE (fun N => s (N / 2))`. -/
theorem exists_mem_P_not_mem_SIZE_of_polyTime_targetedHSG
    {H : TargetedHSG (List Bool)} {s B : ℕ → ℕ}
    (hPoly : ComputableInPolyTime H.toWordLists encBits (encList encBits))
    (hTarget : ∃ n : ℕ, ∃ x₀ : List Bool,
      x₀.length = n ∧ H.outLen x₀ = n ∧ (H.image x₀).card ≤ B n ∧
      H.IsQuantifiedHittingAt x₀ (s n + 2) (B n)) :
    (targetedAvoidanceLanguage H : Set (List Bool)) ∈ P encBits ∧
    targetedAvoidanceLanguage H ∉ SIZE (fun N => s (N / 2)) := by
  refine ⟨targetedAvoidanceLanguage_mem_P hPoly, fun hSIZE => ?_⟩
  obtain ⟨n, x₀, hx₀, hLen, hCard, hHit⟩ := hTarget
  have h2n : (2 * n) / 2 = n := Nat.mul_div_cancel_left n two_pos
  have hlt := lt_complexity_slice_targetedAvoidanceLanguage (N := 2 * n) (s := s n)
    (hx₀.trans h2n.symm) (hLen.trans h2n.symm) hCard hHit
  have hle := hSIZE (2 * n)
  dsimp only at hle
  rw [h2n] at hle
  exact hlt.not_ge hle

/-- **Unconditional impossibility barrier for polynomial-time targeted hitting sets.** No
polynomial-time mildly nontrivial targeted hitting-set generator can hit circuits of every
polynomial size `n ^ d`, even on just one target per sufficiently large length `n` (because
`targetedAvoidanceLanguage H ∈ P ⊆ P/poly`). -/
theorem not_polyTime_targetedHSG_superpoly
    {H : TargetedHSG (List Bool)} {B : ℕ → ℕ}
    (hPoly : ComputableInPolyTime H.toWordLists encBits (encList encBits))
    (hTarget : ∀ d : ℕ, ∀ᶠ n : ℕ in atTop, ∃ x₀ : List Bool,
      x₀.length = n ∧ H.outLen x₀ = n ∧ (H.image x₀).card ≤ B n ∧
      H.IsQuantifiedHittingAt x₀ (n ^ d) (B n)) : False := by
  have hPPoly : targetedAvoidanceLanguage H ∈ PPoly :=
    mem_PPolyOn_encBits_iff.1 (P_subset_PPolyOn (targetedAvoidanceLanguage_mem_P hPoly))
  obtain ⟨c, hSIZE⟩ := mem_PPoly_iff_exists_mem_SIZE.1 hPPoly
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hTarget (c + 2))
  let n : ℕ := max n₀ (max (c * 3 ^ c + 3) 4)
  obtain ⟨x₀, hx₀, hLen, hCard, hHit⟩ := hn₀ n (le_max_left _ _)
  have hn3 : c * 3 ^ c + 3 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have h2n : (2 * n) / 2 = n := Nat.mul_div_cancel_left n two_pos
  have hs_le : c * (2 * n + 1) ^ c + 2 ≤ n ^ (c + 2) := by
    have h2n1 : 2 * n + 1 ≤ 3 * n := by omega
    have hpow : (2 * n + 1) ^ c ≤ 3 ^ c * n ^ c := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left h2n1 c
    have hn_le : 1 ≤ n ^ c := Nat.one_le_pow c n (by omega)
    have hn_sq : n ^ (c + 2) = n * n * n ^ c := by rw [pow_add, pow_two]; ring
    calc c * (2 * n + 1) ^ c + 2
        ≤ c * (3 ^ c * n ^ c) + 2 * n ^ c := by nlinarith
      _ = (c * 3 ^ c + 2) * n ^ c := by ring
      _ ≤ n * n ^ c := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n * n * n ^ c := Nat.mul_le_mul_right _ (by nlinarith)
      _ = n ^ (c + 2) := hn_sq.symm
  have hlt := lt_complexity_slice_targetedAvoidanceLanguage (N := 2 * n) (s := c * (2 * n + 1) ^ c)
    (hx₀.trans h2n.symm) (hLen.trans h2n.symm) hCard (hHit.mono hs_le le_rfl)
  exact hlt.not_ge (hSIZE (2 * n))

/-- **Instance-wise targeted Nisan–Wigderson PRG.** Given a design `D x` and an instance-dependent
hard function `f x : BooleanFunction (n x)` at each target `x : α`, evaluate the Nisan–Wigderson
generator on `D x` and `f x`. -/
def targetedNWPRG {α : Type*} {ℓ n a m : α → ℕ}
    (D : ∀ x : α, Design (ℓ x) (n x) (a x) (m x))
    (f : ∀ x : α, BooleanFunction (n x)) : TargetedPRG α where
  seedLen := ℓ
  outLen := m
  eval x z := generator (D x) (f x) z

/-- **Instance-wise fooling for the targeted Nisan–Wigderson PRG.** Whenever the single function
`f x` associated to target `x` is average-case hard for size `s` (regardless of the complexity of
`f` on other targets), `targetedNWPRG D f` fools every circuit of size at most `S` at target `x`
within error `ε`. -/
theorem targetedNWPRG_foolsAt {α : Type*} {ℓ n a m : α → ℕ}
    (D : ∀ x : α, Design (ℓ x) (n x) (a x) (m x))
    (f : ∀ x : α, BooleanFunction (n x)) {x : α} {s S : ℕ} {ε : ℝ}
    (hf : IsAverageCaseHard (f x) s)
    (hs : S + 1 + m x * (2 ^ a x * (2 * a x + 3) + 1) + 1 ≤ s)
    (hm : (m x : ℝ) < ε * s) :
    (targetedNWPRG D f).FoolsAt x S ε := by
  intro test htest
  rw [Generator.advantage_pure_eq]
  exact (abs_card_div_sub_card_div_lt (D x) hf hs hm test htest).le

/-- **Instance-wise hitting for the targeted Nisan–Wigderson HSG.** -/
theorem targetedNWPRG_isHittingAt {α : Type*} {ℓ n a m : α → ℕ}
    (D : ∀ x : α, Design (ℓ x) (n x) (a x) (m x))
    (f : ∀ x : α, BooleanFunction (n x)) {x : α} {s S : ℕ} {ε δ : ℝ}
    (hf : IsAverageCaseHard (f x) s)
    (hs : S + 1 + m x * (2 ^ a x * (2 * a x + 3) + 1) + 1 ≤ s)
    (hm : (m x : ℝ) < ε * s) (hεδ : ε < δ) :
    (targetedNWPRG D f).toTargetedHSG.IsHittingAt x S δ :=
  TargetedPRG.isHittingAt_toTargetedHSG (targetedNWPRG_foolsAt D f hf hs hm) hεδ

/-- **Instance-wise targeted Nisan–Wigderson win-win theorem.** For every target `x`, every
instance function `f x`, every positive output length `0 < m x`, and every test `test` of circuit
complexity at most `S`, EITHER `targetedNWPRG D f` fools `test` within strictly less than `ε`, OR
there exists a small circuit of size at most `S + 1 + m x * (2 ^ a x * (2 * a x + 3) + 1) + 1`
approximating `f x` on at least a `1 / 2 + ε / m x` fraction of `{0, 1} ^ (n x)`. -/
theorem targetedNWPRG_win_win {α : Type*} {ℓ n a m : α → ℕ}
    (D : ∀ x : α, Design (ℓ x) (n x) (a x) (m x))
    (f : ∀ x : α, BooleanFunction (n x)) {x : α} (hm : 0 < m x)
    {S : ℕ} {ε : ℝ} (test : BooleanFunction (m x))
    (htest : complexity interpretation (single test) ≤ S) :
    ((targetedNWPRG D f).toGenerator x).advantage (fun y => PMF.pure (test y)) < ε ∨
    ∃ g : BooleanFunction (n x),
      complexity interpretation (single g) ≤
        S + 1 + m x * (2 ^ a x * (2 * a x + 3) + 1) + 1 ∧
      1 / 2 + ε / m x ≤ (#{u : BitString (n x) | g u = f x u} : ℝ) / 2 ^ n x := by
  by_cases happrox : ∃ g : BooleanFunction (n x),
      complexity interpretation (single g) ≤
        S + 1 + m x * (2 ^ a x * (2 * a x + 3) + 1) + 1 ∧
      1 / 2 + ε / m x ≤ (#{u : BitString (n x) | g u = f x u} : ℝ) / 2 ^ n x
  · exact Or.inr happrox
  · left
    push Not at happrox
    have h₁ := toReal_realExperiment_sub_toReal_idealExperiment_lt (D x) (f x) hm
      (fun g hg => happrox g (hg.trans (by omega))) test htest
    have h₂ := toReal_realExperiment_sub_toReal_idealExperiment_lt (D x) (f x) hm
      (fun g hg => happrox g hg) (fun r => !test r)
      ((complexity_not_le test).trans (Nat.add_le_add_right htest 1))
    have hcard_not {k : ℕ} (p : BitString k → Bool) :
        (#{z : BitString k | (!p z) = true} : ℝ) / 2 ^ k =
          1 - (#{z : BitString k | p z = true} : ℝ) / 2 ^ k := by
      have hpos : (0 : ℝ) < 2 ^ k := by positivity
      have hsum : #{z : BitString k | p z = true} + #{z : BitString k | (!p z) = true} = 2 ^ k := by
        simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
          card_filter_add_card_filter_not (s := (univ : Finset (BitString k)))
            (fun z => p z = true)
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpos.ne']
      exact_mod_cast (add_comm _ _).trans hsum
    simp only [Generator.toReal_realExperiment_pure, Generator.toReal_idealExperiment_pure,
      nnratCast_dens, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat] at h₁ h₂
    have h₂' : (1 - (#{z : BitString (ℓ x) | test (generator (D x) (f x) z) = true} : ℝ) /
          2 ^ ℓ x) -
        (1 - (#{y : BitString (m x) | test y = true} : ℝ) / 2 ^ m x) < ε := by
      rw [← hcard_not (fun z : BitString (ℓ x) => test (generator (D x) (f x) z)),
        ← hcard_not test]
      exact h₂
    let test' : BooleanFunction ((targetedNWPRG D f).outLen x) := test
    change ((targetedNWPRG D f).toGenerator x).advantage (fun y => PMF.pure (test' y)) < ε
    rw [Generator.advantage_pure_eq (Gk := (targetedNWPRG D f).toGenerator x) (test := test')]
    change |(#{z : BitString (ℓ x) | test (generator (D x) (f x) z) = true} : ℝ) / 2 ^ ℓ x -
      (#{y : BitString (m x) | test y = true} : ℝ) / 2 ^ m x| < ε
    exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

end UniformBootstrapping

/-! ### : Concrete non-vacuity witnesses -/

section NonVacuity

/-- **Non-vacuity of the quantified exception threshold.** For every `a : ℕ`, the explicit
exception function `B M := 2 ^ (M - Nat.find (exists_pow_ge ...))`—more concretely,
`B M = 2 ^ (M - ⌈(M : ℝ) ^ ((a : ℝ) / (a + 1))⌉₊)`—satisfies the hypothesis of
`PromiseBPP_subset_PromiseP_of_quantifiedTargetedHSG` while staying strictly below `2 ^ M` for all
`M ≥ 1` (so the exception bound is genuinely nontrivial). -/
theorem nonvacuity_quantifiedExceptionBound (a : ℕ) :
    ∃ B : ℕ → ℕ,
      (∀ M, 1 ≤ M → B M < 2 ^ M) ∧
      ∀ M r, 1 ≤ M → M ^ a ≤ r ^ (a + 1) → 2 ^ (M - r) ≤ B M := by
  let r₀ : ℕ → ℕ := fun M => ⌈(M : ℝ) ^ ((a : ℝ) / (a + 1 : ℝ))⌉₊
  refine ⟨fun M => 2 ^ (M - r₀ M), fun M hM => ?_, fun M r hM hr => ?_⟩
  · have hr₀_pos : 1 ≤ r₀ M := by
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have hpos : (1 : ℝ) ≤ (M : ℝ) ^ ((a : ℝ) / (a + 1 : ℝ)) :=
        Real.one_le_rpow hM1 (by positivity)
      exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (lt_of_lt_of_le zero_lt_one hpos)).ne'
    exact Nat.pow_lt_pow_right one_lt_two (by omega)
  · refine Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_left ?_ M)
    refine Nat.ceil_le.2 ?_
    have hrR : ((M : ℝ) ^ a) ≤ (r : ℝ) ^ (a + 1) := by exact_mod_cast hr
    have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    calc (M : ℝ) ^ ((a : ℝ) / (a + 1 : ℝ))
        = ((M : ℝ) ^ (a : ℝ)) ^ (((a : ℝ) + 1)⁻¹) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg M), div_eq_mul_inv]
      _ = ((M : ℝ) ^ a) ^ (((a : ℝ) + 1)⁻¹) := by rw [Real.rpow_natCast]
      _ ≤ ((r : ℝ) ^ (a + 1)) ^ (((a : ℝ) + 1)⁻¹) :=
            Real.rpow_le_rpow (by positivity) hrR (by positivity)
      _ = ((r : ℝ) ^ ((a : ℝ) + 1)) ^ (((a : ℝ) + 1)⁻¹) := by
            rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
      _ = r := by
            rw [← Real.rpow_mul (Nat.cast_nonneg r), mul_inv_cancel₀ ha1.ne', Real.rpow_one]

/-- **Concrete sharp witness on `BitString 2`.** The 2-element hitting set `{00, 11}` hits every
Boolean function on 2 bits with at most `1` exceptional input, and fails to hit a 2-exception
Boolean function (`y 0 ^^ y 1`, which has circuit complexity at most `4`). -/
theorem example_small_quantifiedHittingSet :
    let H : TargetedHSG Unit :=
      { outLen := fun _ => 2
        samples := fun _ => [fun _ => false, fun _ => true] }
    (∀ s, H.IsQuantifiedHittingAt () s 1) ∧ ¬ H.IsQuantifiedHittingAt () 4 2 := by
  intro H
  have hcard : (H.image ()).card = 2 := by
    have hne : (fun _ : Fin 2 => false) ≠ (fun _ : Fin 2 => true) := fun h =>
      Bool.false_ne_true (congrFun h 0)
    simp only [TargetedHSG.image, H, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      card_pair hne]
  refine ⟨fun s => TargetedHSG.isQuantifiedHittingAt_of_lt_card (by omega), fun h2 => ?_⟩
  let f : BooleanFunction 2 := fun y => y 0 ^^ y 1
  have hf_comp : complexity interpretation (single f) ≤ 4 := by
    have h := complexity_xor_le (fun y : BitString 2 => y 0) (fun y => y 1)
    simpa only [f, complexity_single_proj, zero_add] using h
  have hf_rej : rejectCard f = 2 := by
    have : #{y : BitString 2 | f y = false} = 2 := by decide
    exact this
  obtain ⟨y, hy, hfy⟩ := h2 f hf_comp (by omega)
  simp only [H, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl <;> simp [f] at hfy

/-- **Non-vacuous existence of small targeted hitting sets for arbitrary circuit size `s` and
output length `m ≥ 1`.** -/
theorem exists_nonempty_targetedHSG_half (α : Type*) (m s : α → ℕ) (hm : ∀ x, 1 ≤ m x) :
    ∃ H : TargetedHSG α,
      H.outLen = m ∧
      (∀ x, (H.samples x).length ≤ computableFunctionsLogBound (m x) (s x) + 1) ∧
      ∀ x, H.IsHittingAt x (s x) (1 / 2) := by
  classical
  choose S hScard hShit using fun x => exists_finset_isHittingSet_half (m := m x) (s := s x) (hm x)
  refine ⟨⟨m, fun x => (S x).toList⟩, rfl, fun x => ?_, fun x f hf hd => ?_⟩
  · simpa only [Finset.length_toList] using hScard x
  · obtain ⟨y, hy, hfy⟩ := hShit x f hf hd
    exact ⟨y, Finset.mem_toList.2 hy, hfy⟩

end NonVacuity

end Cslib.Circuits.Boolean


