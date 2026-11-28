/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.SeedEnumeration
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Design
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Reconstruction
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import CslibFrontier.Probability.MinEntropy
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import CslibFrontier.Foundations.Data.Code.ListDecoding.JohnsonBound
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost-All-Input Leakage-Resilient Hardness and High/Low-End Promise-BPP Derandomization

This module develops the mathematical theory connecting almost-all-input hardness against
bounded-leakage algorithms, reconstructive targeted pseudorandom generators (targeted PRGs),
and high-end / low-end deterministic simulations of promise-`BPP` (as well as average-case
effective derandomization and nondeterministic derandomization of promise-`MA`).

All constructions compose directly with `Cslib.BitString`, `Cslib.BooleanFunction`,
`Cslib.Probability.PMF.minEntropy`, `Cslib.Circuits.Boolean.complexity`,
`Cslib.Crypto.PRG.Generator`, `Cslib.Crypto.PRG.NisanWigderson`, `Cslib.ListCode`,
`Cslib.Complexity.PromiseProblem`, `Cslib.Complexity.PromiseBPP`, `Cslib.Complexity.PromiseP`,
`Cslib.Complexity.DTIME`, and `Cslib.Complexity.seedDecider`.

## Main definitions

* `Cslib.Derandomization.ShortLeakage`: finite carrier of bitstrings of length at most `ℓ`, with
  exact cardinality `2 ^ (ℓ + 1) - 1`.
* `Cslib.Derandomization.attackerFixedLeakProb`, `Cslib.Derandomization.leakAttackSuccessProb`,
  `Cslib.Derandomization.localLeakSuccessProb`: global and local randomized bounded-leakage
  success probabilities.
* `Cslib.Derandomization.IsAlmostAllLeakageResilientHard`,
  `Cslib.Derandomization.IsAlmostAllPlainHard`: almost-all-input multi-output hardness against
  bounded-leakage and plain attacker families.
* `Cslib.Derandomization.heavyOutputs`, `Cslib.Derandomization.badTargets`,
  `Cslib.Derandomization.searchYesWitnesses`: compressed bad target sets and witness sets for
  universal leakage compression.
* `Cslib.Derandomization.HasCircuitHILLPseudoentropy`: circuit-indistinguishable min-entropy.
* `Cslib.Derandomization.truthTableMultiOut`, `Cslib.Derandomization.packLocalCircuitInput`:
  input-oblivious truth-table multi-output functions for local circuit hardness.
* `Cslib.Derandomization.subcubeCount`, `Cslib.Derandomization.subcubeDensity`,
  `Cslib.Derandomization.prefixSearchRun`, `Cslib.Derandomization.prefixSearchOutput`,
  `Cslib.Derandomization.PrefixOracleStepValid`: conditional-density prefix search-to-decision.
* `Cslib.Derandomization.IsLocallyListDecodableECC`,
  `Cslib.Derandomization.reconstructiveNWGenerator`,
  `Cslib.Derandomization.ReconstructiveAdvice`, `Cslib.Derandomization.evalReconstructiveAdvice`:
  reconstructive Nisan–Wigderson generators paired with locally list-decodable codes.
* `Cslib.Derandomization.targetedPRGAdv`, `Cslib.Derandomization.IsTargetedPRG`,
  `Cslib.Derandomization.derandWithTargetedPRG`: targeted pseudorandom generators and
  seed-majority derandomization.
* `Cslib.Derandomization.IsNiceTimeClass`, `Cslib.Derandomization.IsSelfCompClosed`,
  `Cslib.Derandomization.PolyTimeBounds`, `Cslib.Derandomization.SubexpTimeBounds`,
  `Cslib.Derandomization.halfIterExp`: nice time-bound classes for high-end and low-end regimes.
* `Cslib.Derandomization.PromiseSlice`, `Cslib.Derandomization.inPromiseSymmDiff`,
  `Cslib.Derandomization.restrictDeciderToPromise`, `Cslib.Derandomization.IsAlphaAvgLeakageHard`,
  `Cslib.Derandomization.IsEffectiveContainedAt`, `Cslib.Derandomization.IsAvgTargetedPRGAt`:
  average-case leakage hardness and effective derandomization under promise symmetric difference.
* `Cslib.Derandomization.IsLeakageResilientHardRelation`,
  `Cslib.Derandomization.derandPrMAWithNPRG`: leakage-resilient hard relations and targeted
  nondeterministic PRGs for promise-`MA`.

## Main results

* `Cslib.Derandomization.card_shortLeakage_add_one`: exact counting of leakage strings of length
  at most `ℓ`.
* `Cslib.Derandomization.zero_leakage_hard_iff_plain_hard`: equivalence of `0`-bit leakage
  resilience and plain almost-all-input hardness.
* `Cslib.Derandomization.leakage_ge_len_breaks_every_function`: sharpness at `n ≤ ℓ`.
* `Cslib.Derandomization.localLeakSuccessProb_eq_assembled`: exact global-to-local identity.
* `Cslib.Derandomization.leakage_compression_card_lt`,
  `Cslib.Derandomization.searchYesWitnesses_density`: universal compression bound `< 6 * 2^(ℓ+1)`
  and `≥ 2/3` witness density at `ℓ = n - 3k`.
* `Cslib.Derandomization.minEntropy_evades_badTargets`,
  `Cslib.Derandomization.hillPseudoentropy_evades_badTargets`: min-entropy and circuit
  pseudoentropy evasion of compressed bad target sets.
* `Cslib.Derandomization.truthTableMultiOut_locallyHard`: circuit lower bounds imply local
  hardness of truth-table multi-output functions even with arbitrary leakage.
* `Cslib.Derandomization.prefixSearch_soundness`,
  `Cslib.Derandomization.prefixSearch_failure_localizes_query_error`,
  `Cslib.Derandomization.derand_implies_almostAllLeakageResilientHard`: prefix search-to-decision
  soundness, mistake localization, and derandomization to leakage-resilient hardness.
* `Cslib.Derandomization.exists_reconstruction_of_advantage_le`,
  `Cslib.Derandomization.hadamard_isListDecodable`,
  `Cslib.Derandomization.exists_locallyListDecodableECC_hadamard`,
  `Cslib.Derandomization.reconstructiveNWGenerator_reconstruct`,
  `Cslib.Derandomization.localLeakageHard_implies_targetedPRG`: two-sided Nisan–Wigderson
  reconstruction, Walsh–Hadamard Johnson-bound list decoding, and reconstructive targeted PRGs.
* `Cslib.Derandomization.polyTimeBounds_isNice`, `Cslib.Derandomization.subexpTimeBounds_isNice`,
  `Cslib.Derandomization.quadraticTimeBounds_not_isNice`,
  `Cslib.Derandomization.subexpTimeBounds_not_selfCompClosed`: high-end and low-end time-class
  characterizations and the half-exponential self-composition separation.
* `Cslib.Derandomization.targetedPRG_derandomizes_boundedError`,
  `Cslib.Derandomization.sharpness_large_adv_breaks_majority_derand`,
  `Cslib.Derandomization.mem_PromiseP_of_polyTime_targetedPRG`,
  `Cslib.Derandomization.PromiseBPP_eq_PromiseP_of_targetedPRG_family`,
  `Cslib.Derandomization.mem_promiseClass_DTIME_of_paddedPolyTime_targetedPRG`,
  `Cslib.Derandomization.leakage_resilience_amplification`: high-end and low-end promise-`BPP`
  derandomization and end-to-end leakage-resilience amplification.
* `Cslib.Derandomization.plantedZero_avg_vs_almostAll_separation`,
  `Cslib.Derandomization.effective_derand_implies_avg_leakage_hard`,
  `Cslib.Derandomization.avg_targetedPRG_implies_effective_derand`,
  `Cslib.Derandomization.avg_leakage_hard_implies_avg_targetedPRG`,
  `Cslib.Derandomization.refuter_runtime_closure`: average-case leakage hardness and effective
  derandomization equivalences.
* `Cslib.Derandomization.prMA_derand_implies_leakageHardRelation`,
  `Cslib.Derandomization.hardRelation_implies_targetedNPRG`,
  `Cslib.Derandomization.targetedNPRG_derandomizes_prMA`,
  `Cslib.Derandomization.omitting_nprg_verifier_breaks_prMA_soundness`: promise-`MA`
  derandomization via leakage-resilient hard relations and targeted nondeterministic PRGs.
-/

public section

namespace Cslib.Derandomization

open scoped BigOperators
open Finset Cslib.Probability Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson
  Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Bounded-Length Leakage Strings -/

/-- Canonical finite carrier of variable-length bitstrings of length at most `ℓ`. -/
abbrev ShortLeakage (ℓ : ℕ) : Type :=
  Σ k : Fin (ℓ + 1), BitString k.val

/-- View a bounded-length leakage string `w : ShortLeakage ℓ` as a `List Bool`. -/
@[expose] def ShortLeakage.toList {ℓ : ℕ} (w : ShortLeakage ℓ) : List Bool :=
  List.ofFn w.2

/-- The length of `ShortLeakage.toList w` is its tagged length `w.1.val`. -/
@[simp] theorem ShortLeakage.length_toList {ℓ : ℕ} (w : ShortLeakage ℓ) :
    (ShortLeakage.toList w).length = w.1.val := by
  simp [ShortLeakage.toList]

/-- Every element of `ShortLeakage ℓ` encodes a bitstring of length at most `ℓ`. -/
theorem ShortLeakage.length_toList_le {ℓ : ℕ} (w : ShortLeakage ℓ) :
    (ShortLeakage.toList w).length ≤ ℓ := by
  rw [ShortLeakage.length_toList]
  exact Nat.le_of_lt_succ w.1.isLt

/-- Pack any `s : List Bool` with `s.length ≤ ℓ` into `ShortLeakage ℓ`. -/
@[expose] def ShortLeakage.ofList {ℓ : ℕ} (s : List Bool) (hs : s.length ≤ ℓ) : ShortLeakage ℓ :=
  ⟨⟨s.length, Nat.lt_succ_of_le hs⟩, fun i => s[i.val]'i.isLt⟩

/-- Unpacking a packed bitstring recovers the original `List Bool`. -/
@[simp] theorem ShortLeakage.toList_ofList {ℓ : ℕ} (s : List Bool) (hs : s.length ≤ ℓ) :
    ShortLeakage.toList (ShortLeakage.ofList s hs) = s := by
  simp [ShortLeakage.toList, ShortLeakage.ofList]

/-- Distinct elements of `ShortLeakage ℓ` yield distinct `List Bool` values. -/
theorem ShortLeakage.toList_injective (ℓ : ℕ) :
    Function.Injective (@ShortLeakage.toList ℓ) := by
  rintro ⟨⟨k₁, hk₁⟩, f₁⟩ ⟨⟨k₂, hk₂⟩, f₂⟩ heq
  have hk : k₁ = k₂ := by
    have hl := congrArg List.length heq
    simpa [ShortLeakage.toList] using hl
  subst hk
  have hf : f₁ = f₂ := by
    funext i
    have hi := congrArg (fun l : List Bool => l[i.val]?) heq
    simpa [ShortLeakage.toList, i.isLt] using hi
  subst hf
  rfl

/-- Repacking `ShortLeakage.toList w` recovers `w`. -/
@[simp] theorem ShortLeakage.ofList_toList {ℓ : ℕ} (w : ShortLeakage ℓ) :
    ShortLeakage.ofList (ShortLeakage.toList w) (ShortLeakage.length_toList_le w) = w :=
  ShortLeakage.toList_injective ℓ
    (ShortLeakage.toList_ofList (ShortLeakage.toList w) (ShortLeakage.length_toList_le w))

private theorem sum_range_two_pow_succ : ∀ m : ℕ, (∑ k ∈ Finset.range m, 2 ^ k) + 1 = 2 ^ m
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ]
      have ih := sum_range_two_pow_succ m
      calc
        ((∑ k ∈ Finset.range m, 2 ^ k) + 2 ^ m) + 1
            = ((∑ k ∈ Finset.range m, 2 ^ k) + 1) + 2 ^ m := by omega
        _ = 2 ^ m + 2 ^ m := by rw [ih]
        _ = 2 ^ (m + 1) := by ring

/-- Exact cardinality of `ShortLeakage ℓ`: there are `2 ^ (ℓ + 1) - 1` bitstrings of length
at most `ℓ`. -/
theorem card_shortLeakage_add_one (ℓ : ℕ) :
    Fintype.card (ShortLeakage ℓ) + 1 = 2 ^ (ℓ + 1) := by
  rw [Fintype.card_sigma]
  have hcard : ∀ k : Fin (ℓ + 1), Fintype.card (BitString k.val) = 2 ^ k.val :=
    fun k => BitString.card
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) (ℓ + 1)]
  exact sum_range_two_pow_succ (ℓ + 1)

/-- Strict upper bound `|ShortLeakage ℓ| < 2 ^ (ℓ + 1)`. -/
theorem card_shortLeakage_lt (ℓ : ℕ) :
    Fintype.card (ShortLeakage ℓ) < 2 ^ (ℓ + 1) := by
  have h := card_shortLeakage_add_one ℓ
  omega

/-- There is a unique bitstring of length at most `0`. -/
theorem card_shortLeakage_zero : Fintype.card (ShortLeakage 0) = 1 := by
  have h := card_shortLeakage_add_one 0
  omega

/-! ### 2. Multi-Output Leakage-Resilient Hardness, Local Hardness, and Compression -/

/-- Success probability `Pr_{ρA}[A(x, w; ρA) = y]` of a randomized attacker `A` given input `x`,
fixed leakage string `w`, and target output `y`. -/
@[expose] noncomputable def attackerFixedLeakProb {n rA : ℕ} (x y : BitString n)
    (A : BitString n → List Bool → BitString rA → BitString n) (w : List Bool) : ℝ :=
  ((Finset.univ.filter fun ρA : BitString rA => A x w ρA = y).card : ℝ) / (2 : ℝ) ^ rA

/-- Fixed-leakage success probabilities are nonnegative. -/
theorem attackerFixedLeakProb_nonneg {n rA : ℕ} (x y : BitString n)
    (A : BitString n → List Bool → BitString rA → BitString n) (w : List Bool) :
    0 ≤ attackerFixedLeakProb x y A w := by
  unfold attackerFixedLeakProb
  positivity

/-- For any fixed `(x, w)`, the output probabilities `attackerFixedLeakProb x y A w` sum to `1`
over all `y : BitString n`. -/
theorem sum_attackerFixedLeakProb_eq_one {n rA : ℕ} (x : BitString n)
    (A : BitString n → List Bool → BitString rA → BitString n) (w : List Bool) :
    (∑ y : BitString n, attackerFixedLeakProb x y A w) = 1 := by
  unfold attackerFixedLeakProb
  rw [← Finset.sum_div]
  have hnat : (∑ y : BitString n,
      (Finset.univ.filter fun ρA : BitString rA => A x w ρA = y).card) = 2 ^ rA := by
    calc
      (∑ y : BitString n, (Finset.univ.filter fun ρA : BitString rA => A x w ρA = y).card)
          = ∑ y : BitString n, ∑ ρA : BitString rA, if A x w ρA = y then 1 else 0 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_boole]; simp
      _ = ∑ ρA : BitString rA, ∑ y : BitString n, if A x w ρA = y then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ _ρA : BitString rA, 1 := by
            refine Finset.sum_congr rfl fun ρA _ => ?_
            simp
      _ = 2 ^ rA := by
            rw [Finset.sum_const, Finset.card_univ, BitString.card, smul_eq_mul, mul_one]
  have hcount : (∑ y : BitString n,
      ((Finset.univ.filter fun ρA : BitString rA => A x w ρA = y).card : ℝ)) = (2 : ℝ) ^ rA := by
    rw [← Nat.cast_sum, hnat]
    push_cast
    rfl
  rw [hcount]
  exact div_self (by positivity)

/-- Fixed-leakage success probabilities are at most `1`. -/
theorem attackerFixedLeakProb_le_one {n rA : ℕ} (x y : BitString n)
    (A : BitString n → List Bool → BitString rA → BitString n) (w : List Bool) :
    attackerFixedLeakProb x y A w ≤ 1 := by
  rw [← sum_attackerFixedLeakProb_eq_one x A w]
  exact Finset.single_le_sum (fun y' _ => attackerFixedLeakProb_nonneg x y' A w)
    (Finset.mem_univ y)

/-- Joint success probability `Pr_{ρL, ρA}[|leak(x, y; ρL)| ≤ ℓ ∧ A(x, leak(x, y; ρL); ρA) = y]`
of a randomized leakage algorithm `leak` and randomized attacker `A` under leakage budget `ℓ`. -/
@[expose] noncomputable def leakAttackSuccessProb {n rL rA : ℕ} (ℓ : ℕ) (x y : BitString n)
    (leak : BitString n → BitString n → BitString rL → List Bool)
    (A : BitString n → List Bool → BitString rA → BitString n) : ℝ :=
  (1 / (2 : ℝ) ^ rL) * ∑ ρL : BitString rL,
    if (leak x y ρL).length ≤ ℓ then attackerFixedLeakProb x y A (leak x y ρL) else 0

/-- Bounded-leakage attack success probability lies in `[0, 1]`. -/
theorem leakAttackSuccessProb_bounds {n rL rA : ℕ} (ℓ : ℕ) (x y : BitString n)
    (leak : BitString n → BitString n → BitString rL → List Bool)
    (A : BitString n → List Bool → BitString rA → BitString n) :
    0 ≤ leakAttackSuccessProb ℓ x y leak A ∧ leakAttackSuccessProb ℓ x y leak A ≤ 1 := by
  unfold leakAttackSuccessProb
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun ρL _ => ?_), ?_⟩
  · split_ifs
    · exact attackerFixedLeakProb_nonneg x y A _
    · norm_num
  · calc
      (1 / (2 : ℝ) ^ rL) * (∑ ρL : BitString rL,
          if (leak x y ρL).length ≤ ℓ then attackerFixedLeakProb x y A (leak x y ρL) else 0)
        ≤ (1 / (2 : ℝ) ^ rL) * ∑ _ρL : BitString rL, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρL _ => ?_) (by positivity)
            split_ifs
            · exact attackerFixedLeakProb_le_one x y A _
            · norm_num
      _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, mul_one,
              Nat.cast_pow, Nat.cast_ofNat]
            exact one_div_mul_cancel (by positivity)

/-- Bounded-leakage attack success probability is monotone in the leakage length bound `ℓ`. -/
theorem leakAttackSuccessProb_mono_len {n rL rA : ℕ} {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂)
    (x y : BitString n)
    (leak : BitString n → BitString n → BitString rL → List Bool)
    (A : BitString n → List Bool → BitString rA → BitString n) :
    leakAttackSuccessProb ℓ₁ x y leak A ≤ leakAttackSuccessProb ℓ₂ x y leak A := by
  unfold leakAttackSuccessProb
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρL _ => ?_) (by positivity)
  by_cases h1 : (leak x y ρL).length ≤ ℓ₁
  · have h2 : (leak x y ρL).length ≤ ℓ₂ := le_trans h1 hℓ
    simp [h1, h2]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact attackerFixedLeakProb_nonneg x y A _
    · norm_num

/-- Almost-all-input `ℓ`-leakage-resilient hardness of a multi-output function family `f` against
an indexed family `(leakFam, attFam)` of randomized leakage and reconstruction algorithms: for
every index `α`, on all sufficiently large `n` and every `x : BitString n`, the joint success
probability is at most `1 / 3`. -/
@[expose] def IsAlmostAllLeakageResilientHard {Idx : Type} (rL rA : Idx → ℕ → ℕ)
    (leakFam : (α : Idx) → (n : ℕ) → BitString n → BitString n → BitString (rL α n) → List Bool)
    (attFam : (α : Idx) → (n : ℕ) → BitString n → List Bool → BitString (rA α n) → BitString n)
    (ℓ : ℕ → ℕ) (f : (n : ℕ) → BitString n → BitString n) : Prop :=
  ∀ α : Idx, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x : BitString n,
    leakAttackSuccessProb (ℓ n) x (f n x) (leakFam α n) (attFam α n) ≤ 1 / 3

/-- Plain (`0`-leakage) almost-all-input multi-output hardness against an indexed family. -/
@[expose] def IsAlmostAllPlainHard {Idx : Type} (rA : Idx → ℕ → ℕ)
    (plainFam : (α : Idx) → (n : ℕ) → BitString n → BitString (rA α n) → BitString n)
    (f : (n : ℕ) → BitString n → BitString n) : Prop :=
  ∀ α : Idx, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x : BitString n,
    attackerFixedLeakProb x (f n x) (fun x' _ ρ => plainFam α n x' ρ) [] ≤ 1 / 3

/-- At leakage budget `ℓ = 0`, the only admitted leakage string is `[]`, so the success probability
is bounded above by the empty-leakage probability and equals it when `leak` outputs `[]`. -/
theorem leakAttackSuccessProb_zero_le_and_tight {n rL rA : ℕ} (x y : BitString n)
    (leak : BitString n → BitString n → BitString rL → List Bool)
    (A : BitString n → List Bool → BitString rA → BitString n) :
    leakAttackSuccessProb 0 x y leak A ≤ attackerFixedLeakProb x y A [] ∧
    leakAttackSuccessProb 0 x y (fun _ _ (_ : BitString rL) => []) A =
      attackerFixedLeakProb x y A [] := by
  constructor
  · unfold leakAttackSuccessProb
    calc
      (1 / (2 : ℝ) ^ rL) * (∑ ρL : BitString rL,
          if (leak x y ρL).length ≤ 0 then attackerFixedLeakProb x y A (leak x y ρL) else 0)
        ≤ (1 / (2 : ℝ) ^ rL) * ∑ _ρL : BitString rL, attackerFixedLeakProb x y A [] := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρL _ => ?_) (by positivity)
            by_cases h0 : (leak x y ρL).length ≤ 0
            · have hnil : leak x y ρL = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp h0)
              simp [hnil]
            · simp [h0, attackerFixedLeakProb_nonneg]
      _ = attackerFixedLeakProb x y A [] := by
            rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, one_div_mul_cancel (by positivity),
              one_mul]
  · unfold leakAttackSuccessProb
    simp only [List.length_nil, le_refl, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      BitString.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_assoc, one_div_mul_cancel (by positivity), one_mul]

/-- **Equivalence of `0`-bit leakage resilience and plain almost-all-input hardness.** -/
theorem zero_leakage_hard_iff_plain_hard {Idx : Type} (rL rA : Idx → ℕ → ℕ)
    (leakFam : (α : Idx) → (n : ℕ) → BitString n → BitString n → BitString (rL α n) → List Bool)
    (plainFam : (α : Idx) → (n : ℕ) → BitString n → BitString (rA α n) → BitString n)
    (f : (n : ℕ) → BitString n → BitString n) :
    IsAlmostAllPlainHard rA plainFam f ↔
      IsAlmostAllLeakageResilientHard rL rA
        (fun _ _ _ _ _ => [])
        (fun α n x _ ρ => plainFam α n x ρ)
        (fun _ => 0) f ∧
      IsAlmostAllLeakageResilientHard rL rA leakFam
        (fun α n x _ ρ => plainFam α n x ρ)
        (fun _ => 0) f := by
  constructor
  · intro hplain
    refine ⟨fun α => ?_, fun α => ?_⟩
    · rcases hplain α with ⟨n₀, hn₀⟩
      refine ⟨n₀, fun n hn x => ?_⟩
      rw [(leakAttackSuccessProb_zero_le_and_tight x (f n x) (leakFam α n)
        (fun x' _ ρ => plainFam α n x' ρ)).2]
      exact hn₀ n hn x
    · rcases hplain α with ⟨n₀, hn₀⟩
      refine ⟨n₀, fun n hn x => ?_⟩
      exact le_trans (leakAttackSuccessProb_zero_le_and_tight x (f n x) (leakFam α n)
        (fun x' _ ρ => plainFam α n x' ρ)).1 (hn₀ n hn x)
  · rintro ⟨hempty, _⟩ α
    rcases hempty α with ⟨n₀, hn₀⟩
    refine ⟨n₀, fun n hn x => ?_⟩
    have hle := hn₀ n hn x
    rwa [(leakAttackSuccessProb_zero_le_and_tight x (f n x) (leakFam α n)
      (fun x' _ ρ => plainFam α n x' ρ)).2] at hle

/-- Full-output identity leakage returning all `n` bits of `y`. -/
@[expose] def fullOutputLeak {n : ℕ} (_x y : BitString n) (_ρ : BitString 0) : List Bool :=
  List.ofFn y

/-- **Sharpness at `n ≤ ℓ`.** When the leakage budget `ℓ` is at least the output length `n`,
full-output leakage together with `BitString.ofList n` recovers `f x` with probability `1` on
every input `x` for every function `f`. -/
theorem leakage_ge_len_breaks_every_function {n ℓ : ℕ} (hnℓ : n ≤ ℓ)
    (f : BitString n → BitString n) (x : BitString n) :
    leakAttackSuccessProb ℓ x (f x) fullOutputLeak
      (fun _ w (_ : BitString 0) => BitString.ofList n w) = 1 := by
  unfold leakAttackSuccessProb fullOutputLeak attackerFixedLeakProb
  have hlen : (List.ofFn (f x)).length ≤ ℓ := by simp [hnℓ]
  have hfilt : (Finset.univ.filter fun _ρA : BitString 0 =>
      BitString.ofList n (List.ofFn (f x)) = f x) = Finset.univ := by
    ext ρA
    simp
  simp only [hlen, ↓reduceIte, hfilt, Finset.card_univ, BitString.card, pow_zero,
    Nat.cast_one, div_one, one_mul, Finset.sum_const, nsmul_eq_mul]

/-- Local bounded-leakage success probability: the probability over `(ρL, ρA)` that
`|leak(x, y; ρL)| ≤ ℓ` and a local attacker `ALoc` simultaneously computes every bit `i : Fin n`
of `y`. -/
@[expose] noncomputable def localLeakSuccessProb {n rL rA : ℕ} (ℓ : ℕ) (x y : BitString n)
    (leak : BitString n → BitString n → BitString rL → List Bool)
    (ALoc : BitString n → List Bool → Fin n → BitString rA → Bool) : ℝ :=
  (1 / (2 : ℝ) ^ rL) * ∑ ρL : BitString rL,
    if (leak x y ρL).length ≤ ℓ then
      ((Finset.univ.filter fun ρA : BitString rA =>
        ∀ i : Fin n, ALoc x (leak x y ρL) i ρA = y i).card : ℝ) / (2 : ℝ) ^ rA
    else 0

/-- Assemble a coordinatewise local attacker into a global multi-output attacker under the same
random tape. -/
@[expose] def assembleLocalAttacker {n rA : ℕ}
    (ALoc : BitString n → List Bool → Fin n → BitString rA → Bool) :
    BitString n → List Bool → BitString rA → BitString n :=
  fun x w ρA i => ALoc x w i ρA

/-- **Exact global-to-local identity.** A local attacker succeeds on all `n` coordinates with the
exact same probability as its assembled global attacker. -/
theorem localLeakSuccessProb_eq_assembled {n rL rA : ℕ} (ℓ : ℕ) (x y : BitString n)
    (leak : BitString n → BitString n → BitString rL → List Bool)
    (ALoc : BitString n → List Bool → Fin n → BitString rA → Bool) :
    localLeakSuccessProb ℓ x y leak ALoc =
      leakAttackSuccessProb ℓ x y leak (assembleLocalAttacker ALoc) := by
  unfold localLeakSuccessProb leakAttackSuccessProb attackerFixedLeakProb assembleLocalAttacker
  congr 1
  refine Finset.sum_congr rfl fun ρL _ => ?_
  split_ifs with hlen
  · have hfilt : (Finset.univ.filter fun ρA : BitString rA =>
        ∀ i : Fin n, ALoc x (leak x y ρL) i ρA = y i) =
      (Finset.univ.filter fun ρA : BitString rA =>
        (fun i : Fin n => ALoc x (leak x y ρL) i ρA) = y) := by
      ext ρA
      simp [funext_iff]
    rw [hfilt]
  · rfl

/-- Set of `(1 / k)`-heavy candidate outputs `{y | Pr[A(x, w) = y] ≥ 1 / k}` for a fixed leakage
string `w`. -/
@[expose] noncomputable def heavyOutputs {n rA : ℕ} (k : ℕ) (x : BitString n)
    (A : BitString n → List Bool → BitString rA → BitString n) (w : List Bool) :
    Finset (BitString n) :=
  by
    classical
    exact Finset.univ.filter fun y : BitString n => (1 / (k : ℝ)) ≤ attackerFixedLeakProb x y A w

/-- **Markov pigeonhole bound on heavy outputs.** For `k ≥ 1` and any fixed `(x, w)`, at most `k`
outputs receive probability at least `1 / k`. -/
theorem card_heavyOutputs_le {n rA k : ℕ} (hk : 1 ≤ k) (x : BitString n)
    (A : BitString n → List Bool → BitString rA → BitString n) (w : List Bool) :
    (heavyOutputs k x A w).card ≤ k := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_le : ((heavyOutputs k x A w).card : ℝ) * (1 / (k : ℝ)) ≤ 1 := by
    calc
      ((heavyOutputs k x A w).card : ℝ) * (1 / (k : ℝ))
          = ∑ _y ∈ heavyOutputs k x A w, (1 / (k : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ heavyOutputs k x A w, attackerFixedLeakProb x y A w := by
            refine Finset.sum_le_sum fun y hy => ?_
            unfold heavyOutputs at hy
            exact (Finset.mem_filter.mp hy).2
      _ ≤ ∑ y : BitString n, attackerFixedLeakProb x y A w :=
            Finset.sum_le_univ_sum_of_nonneg fun y => attackerFixedLeakProb_nonneg x y A w
      _ = 1 := sum_attackerFixedLeakProb_eq_one x A w
  have hreal : ((heavyOutputs k x A w).card : ℝ) ≤ (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hsum_le (le_of_lt hkpos)
    rw [mul_assoc, one_div_mul_cancel (ne_of_gt hkpos), mul_one, one_mul] at hmul
    exact hmul
  exact_mod_cast hreal

/-- Universal compressed bad target set `⋃_{|w| ≤ ℓ} {r | Pr[A(x, w) = r] ≥ 1 / 6}` depending
only on `(ℓ, x, A)` and independent of the leakage algorithm `leak`. -/
@[expose] noncomputable def badTargets {n rA : ℕ} (ℓ : ℕ) (x : BitString n)
    (A : BitString n → List Bool → BitString rA → BitString n) : Finset (BitString n) :=
  by
    classical
    exact (Finset.univ : Finset (ShortLeakage ℓ)).biUnion fun w =>
      heavyOutputs 6 x A (ShortLeakage.toList w)

/-- Cardinality bound `|badTargets ℓ x A| ≤ 6 * |ShortLeakage ℓ|`. -/
theorem card_badTargets_le_six_mul {n rA : ℕ} (ℓ : ℕ) (x : BitString n)
    (A : BitString n → List Bool → BitString rA → BitString n) :
    (badTargets ℓ x A).card ≤ 6 * Fintype.card (ShortLeakage ℓ) := by
  classical
  unfold badTargets
  calc
    ((Finset.univ : Finset (ShortLeakage ℓ)).biUnion
        (fun w => heavyOutputs 6 x A (ShortLeakage.toList w))).card
      ≤ ∑ w : ShortLeakage ℓ, (heavyOutputs 6 x A (ShortLeakage.toList w)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _w : ShortLeakage ℓ, 6 :=
          Finset.sum_le_sum fun w _ => card_heavyOutputs_le (by omega) x A (ShortLeakage.toList w)
    _ = 6 * Fintype.card (ShortLeakage ℓ) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]

/-- Strict cardinality bound `|badTargets ℓ x A| < 6 * 2 ^ (ℓ + 1)`. -/
theorem card_badTargets_lt {n rA : ℕ} (ℓ : ℕ) (x : BitString n)
    (A : BitString n → List Bool → BitString rA → BitString n) :
    (badTargets ℓ x A).card < 6 * 2 ^ (ℓ + 1) :=
  lt_of_le_of_lt (card_badTargets_le_six_mul ℓ x A)
    (Nat.mul_lt_mul_of_pos_left (card_shortLeakage_lt ℓ) (by omega))

/-- **Randomized-leakage averaging.** If any (possibly randomized and computationally unbounded)
leakage function `leak` achieves joint success probability at least `1 / 6` on `(x, r)`, then
`r ∈ badTargets ℓ x A`. -/
theorem mem_badTargets_of_leakAttackSuccessProb {n rL rA : ℕ} {ℓ : ℕ} {x r : BitString n}
    {leak : BitString n → BitString n → BitString rL → List Bool}
    {A : BitString n → List Bool → BitString rA → BitString n}
    (hsucc : (1 / 6 : ℝ) ≤ leakAttackSuccessProb ℓ x r leak A) :
    r ∈ badTargets ℓ x A := by
  classical
  have hex_tape : ∃ ρL : BitString rL,
      (leak x r ρL).length ≤ ℓ ∧ (1 / 6 : ℝ) ≤ attackerFixedLeakProb x r A (leak x r ρL) := by
    by_contra hall
    push Not at hall
    have hlt_each : ∀ ρL : BitString rL,
        (if (leak x r ρL).length ≤ ℓ then attackerFixedLeakProb x r A (leak x r ρL) else 0) <
          1 / 6 := by
      intro ρL
      by_cases hlen : (leak x r ρL).length ≤ ℓ
      · rw [ite_eq_left hlen]; exact hall ρL hlen
      · rw [ite_eq_right hlen]; norm_num
    have hne : (Finset.univ : Finset (BitString rL)).Nonempty :=
      ⟨fun _ => false, Finset.mem_univ _⟩
    have hsum_lt : (∑ ρL : BitString rL,
        if (leak x r ρL).length ≤ ℓ then attackerFixedLeakProb x r A (leak x r ρL) else 0) <
        ∑ _ρL : BitString rL, (1 / 6 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne fun ρL _ => hlt_each ρL
    rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat] at hsum_lt
    unfold leakAttackSuccessProb at hsucc
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ rL := by positivity
    have hmul_lt := mul_lt_mul_of_pos_left hsum_lt hpos
    rw [← mul_assoc, one_div_mul_cancel (by positivity), one_mul] at hmul_lt
    linarith
  rcases hex_tape with ⟨ρL, hlen, hprob⟩
  let w : ShortLeakage ℓ := ShortLeakage.ofList (leak x r ρL) hlen
  unfold badTargets
  refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, ?_⟩
  simp only [w, ShortLeakage.toList_ofList, heavyOutputs, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact hprob

open Classical in
/-- **Universal bounded-leakage compression.** For every `n, ℓ`, every input `x : BitString n`, and
every pair `(leak, A)` of randomized algorithms, strictly fewer than `6 * 2 ^ (ℓ + 1)` target
strings `r : BitString n` achieve success probability at least `1 / 6`, so the fraction of
breakable targets is strictly less than `6 * 2 ^ (ℓ + 1) / 2 ^ n`. -/
theorem leakage_compression_card_lt {n rL rA : ℕ} (ℓ : ℕ) (x : BitString n)
    (leak : BitString n → BitString n → BitString rL → List Bool)
    (A : BitString n → List Bool → BitString rA → BitString n) :
    let broken : Finset (BitString n) :=
      Finset.univ.filter fun r : BitString n =>
        (1 / 6 : ℝ) ≤ leakAttackSuccessProb ℓ x r leak A
    broken.card < 6 * 2 ^ (ℓ + 1) ∧
    (broken.card : ℝ) / (2 : ℝ) ^ n < 6 * (2 : ℝ) ^ (ℓ + 1) / (2 : ℝ) ^ n := by
  intro broken
  have hsub : broken ⊆ badTargets ℓ x A := by
    intro r hr
    exact mem_badTargets_of_leakAttackSuccessProb (Finset.mem_filter.mp hr).2
  have hlt : broken.card < 6 * 2 ^ (ℓ + 1) :=
    lt_of_le_of_lt (Finset.card_le_card hsub) (card_badTargets_lt ℓ x A)
  refine ⟨hlt, ?_⟩
  have hreal : (broken.card : ℝ) < 6 * (2 : ℝ) ^ (ℓ + 1) := by
    exact_mod_cast hlt
  exact div_lt_div_of_pos_right hreal (by positivity)

/-- Witness set of target outputs `r : BitString n` on which every pair `j : Fin M` in a catalog
has `ℓ`-leakage success probability strictly less than `1 / 6`. -/
@[expose] noncomputable def searchYesWitnesses {n M : ℕ} {rL rA : Fin M → ℕ} (ℓ : ℕ)
    (x : BitString n)
    (leakCat : (j : Fin M) → BitString n → BitString n → BitString (rL j) → List Bool)
    (attCat : (j : Fin M) → BitString n → List Bool → BitString (rA j) → BitString n) :
    Finset (BitString n) :=
  by
    classical
    exact Finset.univ.filter fun r : BitString n =>
      ∀ j : Fin M, leakAttackSuccessProb ℓ x r (leakCat j) (attCat j) < 1 / 6

/-- Parameter budget inequality for `ℓ = n - 3k`: whenever `3 ≤ k`, `3 * k ≤ n`, and `M ≤ 2 ^ k`,
we have `18 * M * 2 ^ ((n - 3 * k) + 1) ≤ 2 ^ n`. -/
theorem three_log_leakage_budget_bound {n k M : ℕ} (hk : 3 ≤ k) (hkn : 3 * k ≤ n)
    (hM : M ≤ 2 ^ k) :
    18 * M * 2 ^ ((n - 3 * k) + 1) ≤ 2 ^ n := by
  have h36 : 36 ≤ 2 ^ (2 * k) := by
    have h6 : 6 ≤ 2 * k := by omega
    calc
      36 ≤ 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) h6
  calc
    18 * M * 2 ^ ((n - 3 * k) + 1)
      ≤ 18 * 2 ^ k * 2 ^ ((n - 3 * k) + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 18 hM)
    _ = 36 * 2 ^ (k + (n - 3 * k)) := by
          rw [pow_succ, ← mul_assoc]
          have : 18 * 2 ^ k * 2 ^ (n - 3 * k) * 2 = 36 * (2 ^ k * 2 ^ (n - 3 * k)) := by ring
          rw [this, ← pow_add]
    _ ≤ 2 ^ (2 * k) * 2 ^ (k + (n - 3 * k)) := Nat.mul_le_mul_right _ h36
    _ = 2 ^ n := by
          rw [← pow_add]
          congr 1
          omega

/-- **High density of leakage-hard search witnesses.** Whenever `18 * M * 2 ^ (ℓ + 1) ≤ 2 ^ n`,
at least `2 / 3` of all `r : BitString n` simultaneously defeat all `M` catalog pairs with
success probability `< 1 / 6`, and in particular the witness set is nonempty. -/
theorem searchYesWitnesses_density {n M : ℕ} {rL rA : Fin M → ℕ} {ℓ : ℕ} (x : BitString n)
    (leakCat : (j : Fin M) → BitString n → BitString n → BitString (rL j) → List Bool)
    (attCat : (j : Fin M) → BitString n → List Bool → BitString (rA j) → BitString n)
    (hbudget : 18 * M * 2 ^ (ℓ + 1) ≤ 2 ^ n) :
    2 * 2 ^ n ≤ 3 * (searchYesWitnesses ℓ x leakCat attCat).card ∧
    (searchYesWitnesses ℓ x leakCat attCat).Nonempty := by
  classical
  let BadUnion := (Finset.univ : Finset (Fin M)).biUnion fun j =>
    Finset.univ.filter fun r : BitString n =>
      (1 / 6 : ℝ) ≤ leakAttackSuccessProb ℓ x r (leakCat j) (attCat j)
  have hbad_le : BadUnion.card ≤ M * (6 * 2 ^ (ℓ + 1)) := by
    calc
      BadUnion.card
        ≤ ∑ j : Fin M, (Finset.univ.filter fun r : BitString n =>
            (1 / 6 : ℝ) ≤ leakAttackSuccessProb ℓ x r (leakCat j) (attCat j)).card :=
              Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin M, 6 * 2 ^ (ℓ + 1) :=
            Finset.sum_le_sum fun j _ =>
              Nat.le_of_lt (leakage_compression_card_lt ℓ x (leakCat j) (attCat j)).1
      _ = M * (6 * 2 ^ (ℓ + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcomp : (Finset.univ : Finset (BitString n)) \ BadUnion ⊆
      searchYesWitnesses ℓ x leakCat attCat := by
    intro r hr
    rw [Finset.mem_sdiff] at hr
    simp only [searchYesWitnesses, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    by_contra hge
    push Not at hge
    exact hr.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hge⟩⟩)
  have htot : ((Finset.univ : Finset (BitString n)) \ BadUnion).card + BadUnion.card ≥ 2 ^ n := by
    have hcard_u : (Finset.univ : Finset (BitString n)).card = 2 ^ n := by
      rw [Finset.card_univ, BitString.card]
    have hsub_u := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ BadUnion)
    omega
  have hsdiff_le : ((Finset.univ : Finset (BitString n)) \ BadUnion).card ≤
      (searchYesWitnesses ℓ x leakCat attCat).card := Finset.card_le_card hcomp
  have hcard_ge : 2 * 2 ^ n ≤ 3 * (searchYesWitnesses ℓ x leakCat attCat).card := by
    have h3bad : 3 * BadUnion.card ≤ 2 ^ n := by nlinarith
    omega
  have hpos : 0 < (searchYesWitnesses ℓ x leakCat attCat).card := by
    have h2pos : 0 < 2 ^ n := by positivity
    omega
  exact ⟨hcard_ge, Finset.card_pos.mp hpos⟩

/-- Real-valued acceptance expectation `Pr_{x ~ D}[P x = true]` of a Boolean predicate `P` under a
finite distribution `D : PMF (BitString n)`. -/
@[expose] noncomputable def pmfExpect {n : ℕ} (D : PMF (BitString n))
    (P : BooleanFunction n) : ℝ :=
  ∑ x : BitString n, (D x).toReal * if P x then 1 else 0

/-- Pushforward law for `pmfExpect` under `PMF.map`. -/
theorem pmfExpect_map {m tLen : ℕ} (π : BitString m → BitString tLen)
    (D : PMF (BitString m)) (P : BooleanFunction tLen) :
    pmfExpect (D.map π) P = pmfExpect D (fun x => P (π x)) :=
  PMF.sum_map_mul D π (fun y => if P y then (1 : ℝ) else 0)

/-- **Min-entropy evasion of compressed bad targets.** Any distribution `Y : PMF (BitString n)`
with `PMF.minEntropy Y ≥ k` lands inside `badTargets ℓ x A` with probability strictly less than
`6 * 2 ^ (ℓ + 1) * 2 ^ (-k)`. -/
theorem minEntropy_evades_badTargets {n rA : ℕ} (ℓ : ℕ) (x : BitString n)
    (A : BitString n → List Bool → BitString rA → BitString n)
    {Y : PMF (BitString n)} {k : ℝ} (hY : k ≤ PMF.minEntropy Y) :
    pmfExpect Y (fun r => by classical exact decide (r ∈ badTargets ℓ x A)) <
      6 * (2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ (-k) := by
  classical
  have hmass := (PMF.le_minEntropy_iff Y).mp hY
  unfold pmfExpect
  have hsum_eq :
      (∑ r : BitString n, (Y r).toReal * if decide (r ∈ badTargets ℓ x A) then 1 else 0) =
      ∑ r ∈ badTargets ℓ x A, (Y r).toReal := by
    calc
      (∑ r : BitString n, (Y r).toReal * if decide (r ∈ badTargets ℓ x A) then 1 else 0)
          = ∑ r : BitString n, if r ∈ badTargets ℓ x A then (Y r).toReal else 0 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hr : r ∈ badTargets ℓ x A <;> simp [hr]
      _ = ∑ r ∈ Finset.univ.filter (fun r : BitString n => r ∈ badTargets ℓ x A), (Y r).toReal :=
            (Finset.sum_filter _ _).symm
      _ = ∑ r ∈ badTargets ℓ x A, (Y r).toReal := by
            congr 1; ext r; simp
  rw [hsum_eq]
  have h2neg_pos : (0 : ℝ) < (2 : ℝ) ^ (-k) := Real.rpow_pos_of_pos (by norm_num) (-k)
  have hcard_lt : ((badTargets ℓ x A).card : ℝ) < 6 * (2 : ℝ) ^ (ℓ + 1) := by
    exact_mod_cast card_badTargets_lt ℓ x A
  calc
    (∑ r ∈ badTargets ℓ x A, (Y r).toReal)
      ≤ ∑ _r ∈ badTargets ℓ x A, (2 : ℝ) ^ (-k) := Finset.sum_le_sum fun r _ => hmass r
    _ = ((badTargets ℓ x A).card : ℝ) * (2 : ℝ) ^ (-k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ < 6 * (2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ (-k) :=
          mul_lt_mul_of_pos_right hcard_lt h2neg_pos

/-- A distribution `X : PMF (BitString n)` has `(k, ε, s)`-circuit HILL pseudoentropy if it is
within advantage `ε` against every De Morgan circuit of complexity at most `s` of some
distribution `Y` with min-entropy at least `k`. -/
@[expose] def HasCircuitHILLPseudoentropy {n : ℕ} (X : PMF (BitString n))
    (k ε : ℝ) (s : ℕ) : Prop :=
  ∃ Y : PMF (BitString n), k ≤ PMF.minEntropy Y ∧
    ∀ D : BooleanFunction n, complexity interpretation (single D) ≤ s →
      |pmfExpect X D - pmfExpect Y D| ≤ ε

/-- **Circuit pseudoentropy evasion of compressed bad targets.** If `X` has `(k, ε, s)`-circuit
HILL pseudoentropy and membership in `badTargets ℓ x A` has circuit complexity at most `s`, then
`X` hits `badTargets ℓ x A` with probability `< ε + 6 * 2 ^ (ℓ + 1) * 2 ^ (-k)`. -/
theorem hillPseudoentropy_evades_badTargets {n rA s : ℕ} (ℓ : ℕ) (x : BitString n)
    (A : BitString n → List Bool → BitString rA → BitString n)
    {X : PMF (BitString n)} {k ε : ℝ}
    (hHILL : HasCircuitHILLPseudoentropy X k ε s)
    (hD : complexity interpretation
      (single fun r => by classical exact decide (r ∈ badTargets ℓ x A)) ≤ s) :
    pmfExpect X (fun r => by classical exact decide (r ∈ badTargets ℓ x A)) <
      ε + 6 * (2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ (-k) := by
  classical
  rcases hHILL with ⟨Y, hY_ent, hY_ind⟩
  have hadv := (abs_le.mp (hY_ind _ hD)).2
  have hY_evade := minEntropy_evades_badTargets ℓ x A hY_ent
  linarith

/-- Any subset `S ⊆ BitString n` of density at least `2 / 3` (`1 ≤ n`) defines a flat source
`PMF.uniformOfFinset S hS` with min-entropy at least `n - 1`. -/
theorem minEntropy_uniformOfFinset_of_two_thirds_density {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (BitString n)} (hS : S.Nonempty) (hdens : 2 * 2 ^ n ≤ 3 * S.card) :
    ((n - 1 : ℕ) : ℝ) ≤ PMF.minEntropy (PMF.uniformOfFinset S hS) := by
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hcard_nat : 2 ^ (n - 1) ≤ S.card := by omega
  rw [PMF.minEntropy_uniformOfFinset]
  have hpow : ((2 : ℝ) ^ (n - 1)) ≤ (S.card : ℝ) := by exact_mod_cast hcard_nat
  calc
    ((n - 1 : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (n - 1)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    _ ≤ Real.logb 2 (S.card : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow

/-! ### 3. Truth-Table Multi-Output Local Circuit Hardness -/

/-- Truth-table multi-output function outputting the `2 ^ k`-bit truth table of `g` padded with
`false` to length `n`, ignoring its primary input `x : BitString n`. -/
@[expose] def truthTableMultiOut {k : ℕ} (n : ℕ) (g : BooleanFunction k) :
    BitString n → BitString n :=
  fun _x i => if hi : i.val < 2 ^ k then g ((BitString.equivFin k).symm ⟨i.val, hi⟩) else false

/-- `truthTableMultiOut` is input-oblivious across all primary inputs `x₁, x₂`. -/
theorem truthTableMultiOut_input_oblivious {k : ℕ} (n : ℕ) (g : BooleanFunction k)
    (x₁ x₂ : BitString n) :
    truthTableMultiOut n g x₁ = truthTableMultiOut n g x₂ := rfl

/-- Pack a `pLen`-bit prefix of `x`, an `lLen`-bit leakage string `w`, and a `k`-bit coordinate
index `idx` into a single `((pLen + lLen) + k)`-bit input. -/
@[expose] def packLocalCircuitInput {n : ℕ} (pLen lLen k : ℕ) (x : BitString n)
    (w : BitString lLen) (idx : BitString k) : BitString ((pLen + lLen) + k) :=
  fun u =>
    if h1 : u.val < pLen then
      if hxn : u.val < n then x ⟨u.val, hxn⟩ else false
    else if h2 : u.val < pLen + lLen then
      w ⟨u.val - pLen, by omega⟩
    else
      idx ⟨u.val - (pLen + lLen), by omega⟩

/-- **Truth-table local circuit hardness.** If `g : BooleanFunction k` has De Morgan circuit
complexity strictly greater than `S + 2` and `2 ^ k ≤ n`, then `truthTableMultiOut n g` cannot be
locally computed on `[0, 2 ^ k)` by any Boolean function `CLoc` of circuit complexity at most `S`,
even when supplied with an arbitrary (possibly uncomputable) `lLen`-bit leakage string `w` and a
`pLen`-bit prefix of `x`. -/
theorem truthTableMultiOut_locallyHard {k n S : ℕ} (hkn : 2 ^ k ≤ n)
    {g : BooleanFunction k} (hhard : S + 2 < complexity interpretation (single g))
    (pLen lLen : ℕ) (CLoc : BooleanFunction ((pLen + lLen) + k))
    (hC : complexity interpretation (single CLoc) ≤ S)
    (x : BitString n) (w : BitString lLen) :
    ∃ (i : Fin n) (hi : i.val < 2 ^ k),
      CLoc (packLocalCircuitInput pLen lLen k x w
        ((BitString.equivFin k).symm ⟨i.val, hi⟩)) ≠ truthTableMultiOut n g x i := by
  by_contra hall
  push Not at hall
  let ρ : Fin ((pLen + lLen) + k) → Fin k ⊕ Bool := fun u =>
    if h1 : u.val < pLen then
      .inr (if hxn : u.val < n then x ⟨u.val, hxn⟩ else false)
    else if h2 : u.val < pLen + lLen then
      .inr (w ⟨u.val - pLen, by omega⟩)
    else
      .inl ⟨u.val - (pLen + lLen), by omega⟩
  have hsub : ∀ y : BitString k, substitute ρ y = packLocalCircuitInput pLen lLen k x w y := by
    intro y
    funext u
    dsimp only [substitute, ρ]
    unfold packLocalCircuitInput
    by_cases h1 : u.val < pLen
    · simp [h1]
    · by_cases h2 : u.val < pLen + lLen <;> simp [h1, h2]
  have heq : (fun y => CLoc (substitute ρ y)) = g := by
    funext y
    let idxFin : Fin (2 ^ k) := BitString.equivFin k y
    let i : Fin n := ⟨idxFin.val, lt_of_lt_of_le idxFin.isLt hkn⟩
    have hi_lt : i.val < 2 ^ k := idxFin.isLt
    have hy_eq : (BitString.equivFin k).symm ⟨i.val, hi_lt⟩ = y :=
      (BitString.equivFin k).symm_apply_apply y
    have hagree := hall i hi_lt
    rw [hsub y]
    unfold truthTableMultiOut at hagree
    rw [dite_eq_left hi_lt, hy_eq] at hagree
    simpa [hy_eq] using hagree
  have hle : complexity interpretation (single g) ≤ S + 2 := by
    rw [← heq]
    exact (complexity_substitute_le ρ CLoc).trans (Nat.add_le_add_right hC 2)
  omega

/-! ### 4. Prefix Conditional-Density Search-to-Decision and Derandomization to Hardness -/

/-- Extend a `t`-bit prefix `pref` by an `(n - t)`-bit suffix `rest`. -/
@[expose] def extendPrefix {t n : ℕ} (pref : BitString t) (rest : BitString (n - t)) :
    BitString n :=
  fun i => if hi : i.val < t then pref ⟨i.val, hi⟩ else rest ⟨i.val - t, by omega⟩

/-- Number of `(n - t)`-bit continuations `rest` of `pref` satisfying `P (extendPrefix pref rest)`.
-/
@[expose] def subcubeCount {t : ℕ} (n : ℕ) (P : BooleanFunction n) (pref : BitString t) : ℕ :=
  (Finset.univ.filter fun rest : BitString (n - t) => P (extendPrefix pref rest) = true).card

/-- At prefix length `0`, `subcubeCount` counts all accepting `n`-bit strings. -/
theorem subcubeCount_zero (n : ℕ) (P : BooleanFunction n) (pref : BitString 0) :
    subcubeCount n P pref = (Finset.univ.filter fun x : BitString n => P x = true).card := by
  unfold subcubeCount
  refine Finset.card_bij
    (fun rest _ => extendPrefix pref rest)
    (fun rest hrest => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrest ⊢
      exact hrest)
    (fun r₁ _ r₂ _ heq => by
      funext j
      have hj := congrFun heq ⟨j.val, by omega⟩
      simpa [extendPrefix] using hj)
    (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨fun j => x ⟨j.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hext : extendPrefix pref (fun j : Fin (n - 0) => x ⟨j.val, by omega⟩) = x := by
          funext i; simp [extendPrefix]
        rwa [hext]
      · funext i; simp [extendPrefix])

/-- At full prefix length `n`, `subcubeCount` is the indicator of `P pref`. -/
theorem subcubeCount_full (n : ℕ) (P : BooleanFunction n) (pref : BitString n) :
    subcubeCount n P pref = if P pref then 1 else 0 := by
  have hext : ∀ rest : BitString (n - n), extendPrefix pref rest = pref := by
    intro rest
    funext i
    simp [extendPrefix, i.isLt]
  unfold subcubeCount
  simp_rw [hext]
  by_cases hP : P pref = true
  · simp [hP, Finset.card_univ]
  · simp [hP]

/-- **Exact subcube martingale split.** For `t < n`, `subcubeCount n P pref` is the sum of the
counts of its `false` and `true` child subcubes. -/
theorem subcubeCount_step_split {t n : ℕ} (ht : t < n) (P : BooleanFunction n)
    (pref : BitString t) :
    subcubeCount n P pref =
      subcubeCount n P (Fin.snoc pref false) + subcubeCount n P (Fin.snoc pref true) := by
  have hpos : 0 < n - t := by omega
  let splitEquiv : BitString (n - t) ≃ Bool × BitString (n - (t + 1)) :=
    { toFun := fun rest =>
        (rest ⟨0, hpos⟩, fun j => rest ⟨j.val + 1, by omega⟩)
      invFun := fun p j =>
        if hj : j.val = 0 then p.1 else p.2 ⟨j.val - 1, by omega⟩
      left_inv := fun rest => by
        funext j
        by_cases hj : j.val = 0
        · simp only [hj, ↓reduceDIte]
          exact congrArg rest (Fin.ext hj.symm)
        · simp only [hj, ↓reduceDIte]
          exact congrArg rest (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨b, tail⟩ => by
        ext
        · simp
        · simp }
  have hext_eq : ∀ (b : Bool) (tail : BitString (n - (t + 1))),
      extendPrefix pref (splitEquiv.symm (b, tail)) =
        extendPrefix (Fin.snoc pref b) tail := by
    intro b tail
    funext i
    unfold extendPrefix
    by_cases hit : i.val < t
    · have hit1 : i.val < t + 1 := by omega
      rw [dite_eq_left hit, dite_eq_left hit1]
      have hcast : (⟨i.val, hit1⟩ : Fin (t + 1)) = (⟨i.val, hit⟩ : Fin t).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    · by_cases hit1 : i.val < t + 1
      · have hieq : i.val = t := by omega
        have hij0 : i.val - t = 0 := by omega
        rw [dite_eq_right hit, dite_eq_left hit1]
        have hlast : (⟨i.val, hit1⟩ : Fin (t + 1)) = Fin.last t := Fin.ext hieq
        rw [hlast, Fin.snoc_last]
        change (if hj : i.val - t = 0 then b else tail ⟨(i.val - t) - 1, _⟩) = b
        rw [dite_eq_left hij0]
      · have hij_ne : i.val - t ≠ 0 := by omega
        rw [dite_eq_right hit, dite_eq_right hit1]
        change (if hj : i.val - t = 0 then b else tail ⟨(i.val - t) - 1, _⟩) =
          tail ⟨i.val - (t + 1), _⟩
        rw [dite_eq_right hij_ne]
        exact congrArg tail (Fin.ext (by dsimp; omega))
  unfold subcubeCount
  have hsum : (Finset.univ.filter fun rest : BitString (n - t) =>
      P (extendPrefix pref rest) = true).card =
      ∑ rest : BitString (n - t), if P (extendPrefix pref rest) = true then 1 else 0 := by
    rw [Finset.sum_boole]; simp
  rw [hsum, ← splitEquiv.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [hext_eq]
  rw [add_comm]
  congr 1 <;> { rw [Finset.sum_boole]; simp }

/-- Conditional continuation density `subcubeCount n P pref / 2 ^ (n - t) ∈ [0, 1]`. -/
@[expose] noncomputable def subcubeDensity {t : ℕ} (n : ℕ) (P : BooleanFunction n)
    (pref : BitString t) : ℝ :=
  (subcubeCount n P pref : ℝ) / (2 : ℝ) ^ (n - t)

/-- Conditional continuation density averages over the next bit. -/
theorem subcubeDensity_step_avg {t n : ℕ} (ht : t < n) (P : BooleanFunction n)
    (pref : BitString t) :
    subcubeDensity n P pref =
      ((1 / 2 : ℝ) * subcubeDensity n P (Fin.snoc pref false)) +
      ((1 / 2 : ℝ) * subcubeDensity n P (Fin.snoc pref true)) := by
  unfold subcubeDensity
  rw [subcubeCount_step_split ht P pref]
  have hpow : (2 : ℝ) ^ (n - t) = 2 * (2 : ℝ) ^ (n - (t + 1)) := by
    have heq : n - t = (n - (t + 1)) + 1 := by omega
    rw [heq, pow_succ']
  rw [hpow, Nat.cast_add]
  ring

/-- Deterministic `n`-step adaptive prefix-search machine querying `oracle` once per bit
`t ∈ {0, ..., n - 1}`. -/
@[expose] def prefixSearchRun (n : ℕ) (oracle : (t : ℕ) → t < n → BitString t → Bool) :
    (t : ℕ) → t ≤ n → BitString t
  | 0, _ => Fin.elim0
  | t + 1, ht =>
      let prev := prefixSearchRun n oracle t (Nat.le_of_succ_le ht)
      Fin.snoc prev (oracle t ht prev)

/-- Full `n`-bit output of `prefixSearchRun`. -/
@[expose] def prefixSearchOutput (n : ℕ)
    (oracle : (t : ℕ) → t < n → BitString t → Bool) : BitString n :=
  prefixSearchRun n oracle n le_rfl

/-- Gap-decision validity of a prefix-density oracle at step `t < n` with step slack `δ` around
threshold `2 / 3 - t * δ`. -/
@[expose] def PrefixOracleStepValid {n : ℕ} (NotBad : BooleanFunction n) (δ : ℝ)
    (oracle : (t : ℕ) → t < n → BitString t → Bool) (t : ℕ) (ht : t < n) : Prop :=
  let pref := prefixSearchRun n oracle t (Nat.le_of_lt ht)
  let dTrue := subcubeDensity n NotBad (Fin.snoc pref true)
  (((2 / 3 : ℝ) - (t : ℝ) * δ ≤ dTrue) → oracle t ht pref = true) ∧
  ((dTrue ≤ (2 / 3 : ℝ) - ((t + 1 : ℕ) : ℝ) * δ) → oracle t ht pref = false)

/-- **Prefix conditional-density search-to-decision soundness.** If `NotBad` accepts at least a
`2 / 3` fraction of `BitString n`, `0 < δ`, `n * δ < 2 / 3`, and `oracle` satisfies
`PrefixOracleStepValid NotBad δ` at every step `t < n`, then `prefixSearchOutput n oracle`
satisfies `NotBad = true`. -/
theorem prefixSearch_soundness {n : ℕ} (NotBad : BooleanFunction n) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_small : (n : ℝ) * δ < 2 / 3)
    (hroot : 2 * 2 ^ n ≤ 3 * (Finset.univ.filter fun x : BitString n => NotBad x = true).card)
    (oracle : (t : ℕ) → t < n → BitString t → Bool)
    (hvalid : ∀ (t : ℕ) (ht : t < n), PrefixOracleStepValid NotBad δ oracle t ht) :
    NotBad (prefixSearchOutput n oracle) = true := by
  have hinv : ∀ (t : ℕ) (ht : t ≤ n),
      (2 / 3 : ℝ) - (t : ℝ) * δ ≤ subcubeDensity n NotBad (prefixSearchRun n oracle t ht) := by
    intro t
    induction t with
    | zero =>
        intro _
        unfold subcubeDensity
        rw [subcubeCount_zero, Nat.sub_zero, Nat.cast_zero, zero_mul, sub_zero]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hr : (2 : ℝ) * (2 : ℝ) ^ n ≤
            3 * ((Finset.univ.filter fun x : BitString n => NotBad x = true).card : ℝ) := by
          exact_mod_cast hroot
        rw [div_le_div_iff₀ (by norm_num) h2pos]
        linarith
    | succ t ih =>
        intro ht
        have ht_lt : t < n := ht
        have hprev := ih (Nat.le_of_succ_le ht)
        set pref := prefixSearchRun n oracle t (Nat.le_of_succ_le ht)
        have havg := subcubeDensity_step_avg ht_lt NotBad pref
        obtain ⟨hyes, hno⟩ := hvalid t ht_lt
        change (2 / 3 : ℝ) - ((t + 1 : ℕ) : ℝ) * δ ≤
          subcubeDensity n NotBad (Fin.snoc pref (oracle t ht_lt pref))
        cases hb : oracle t ht_lt pref
        · have hd_lt : subcubeDensity n NotBad (Fin.snoc pref true) <
              (2 / 3 : ℝ) - (t : ℝ) * δ := by
            by_contra hge
            push Not at hge
            have htr := hyes hge
            rw [hb] at htr
            cases htr
          push_cast
          linarith
        · have hd_gt : (2 / 3 : ℝ) - ((t + 1 : ℕ) : ℝ) * δ <
              subcubeDensity n NotBad (Fin.snoc pref true) := by
            by_contra hle
            push Not at hle
            have hfl := hno hle
            rw [hb] at hfl
            cases hfl
          exact le_of_lt hd_gt
  have hleaf := hinv n le_rfl
  unfold prefixSearchOutput
  unfold subcubeDensity at hleaf
  rw [subcubeCount_full, Nat.sub_self, pow_zero, div_one] at hleaf
  cases hnb : NotBad (prefixSearchRun n oracle n le_rfl)
  · simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hleaf
    linarith
  · rfl

/-- **Query-mistake localization.** Contrapositive of `prefixSearch_soundness`: if the root
density is at least `2 / 3` yet `prefixSearchOutput n oracle` fails `NotBad`, then at least one
of the `n` oracle queries violates `PrefixOracleStepValid`. -/
theorem prefixSearch_failure_localizes_query_error {n : ℕ} (NotBad : BooleanFunction n) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_small : (n : ℝ) * δ < 2 / 3)
    (hroot : 2 * 2 ^ n ≤ 3 * (Finset.univ.filter fun x : BitString n => NotBad x = true).card)
    (oracle : (t : ℕ) → t < n → BitString t → Bool)
    (hfail : NotBad (prefixSearchOutput n oracle) = false) :
    ∃ t : Fin n, ¬ PrefixOracleStepValid NotBad δ oracle t.val t.isLt := by
  by_contra hall_ok
  push Not at hall_ok
  have hgood := prefixSearch_soundness NotBad hδ_pos hδ_small hroot oracle
    (fun t ht => hall_ok ⟨t, ht⟩)
  rw [hfail] at hgood
  cases hgood

/-- **Derandomization implies almost-all-input leakage-resilient hardness.** Given a deterministic
prefix-density gap oracle `decOracle` solving `PrefixOracleStepValid` on the catalog-wide
leakage-avoidance predicate whenever `18 * M n * 2 ^ (ℓ n + 1) ≤ 2 ^ n` (for example
`ℓ n = n - 3 * k n`), the multi-output function `fun n x => prefixSearchOutput n (decOracle n x)`
is almost-all-input `ℓ`-leakage-resilient hard against the indexed family `(leakFam, attFam)`. -/
theorem derand_implies_almostAllLeakageResilientHard
    {Idx : Type} (rL rA : Idx → ℕ → ℕ)
    (leakFam : (α : Idx) → (n : ℕ) → BitString n → BitString n → BitString (rL α n) → List Bool)
    (attFam : (α : Idx) → (n : ℕ) → BitString n → List Bool → BitString (rA α n) → BitString n)
    (M : ℕ → ℕ) (catEnum : (n : ℕ) → Fin (M n) → Idx)
    (hcat_cover : ∀ α : Idx, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ j : Fin (M n), catEnum n j = α)
    (ℓ : ℕ → ℕ) (n_min : ℕ)
    (hbudget : ∀ n : ℕ, n_min ≤ n → 18 * M n * 2 ^ (ℓ n + 1) ≤ 2 ^ n)
    (decOracle : (n : ℕ) → BitString n → (t : ℕ) → t < n → BitString t → Bool)
    (hdec_valid : ∀ (n : ℕ), n_min ≤ n → ∀ (x : BitString n) (t : ℕ) (ht : t < n),
      let NotBad : BooleanFunction n := fun r =>
        by classical exact decide (∀ j : Fin (M n),
          leakAttackSuccessProb (ℓ n) x r (leakFam (catEnum n j) n) (attFam (catEnum n j) n) ≤
            1 / 3)
      PrefixOracleStepValid NotBad (1 / (3 * ((n : ℝ) + 1))) (decOracle n x) t ht) :
    IsAlmostAllLeakageResilientHard rL rA leakFam attFam ℓ
      (fun n x => prefixSearchOutput n (decOracle n x)) := by
  classical
  intro α
  rcases hcat_cover α with ⟨n₁, hn₁⟩
  refine ⟨max n_min n₁, fun n hn x => ?_⟩
  have hn_min : n_min ≤ n := le_trans (le_max_left _ _) hn
  have hn_cat : n₁ ≤ n := le_trans (le_max_right _ _) hn
  rcases hn₁ n hn_cat with ⟨jα, hjα⟩
  let NotBad : BooleanFunction n := fun r =>
    decide (∀ j : Fin (M n),
      leakAttackSuccessProb (ℓ n) x r (leakFam (catEnum n j) n) (attFam (catEnum n j) n) ≤ 1 / 3)
  have hyes_sub : searchYesWitnesses (ℓ n) x
      (fun j => leakFam (catEnum n j) n) (fun j => attFam (catEnum n j) n) ⊆
      Finset.univ.filter (fun r : BitString n => NotBad r = true) := by
    intro r hr
    simp only [searchYesWitnesses, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [NotBad, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    intro j
    linarith [hr j]
  have hyes_dens := (searchYesWitnesses_density x
    (fun j => leakFam (catEnum n j) n) (fun j => attFam (catEnum n j) n)
    (hbudget n hn_min)).1
  have hroot : 2 * 2 ^ n ≤
      3 * (Finset.univ.filter fun r : BitString n => NotBad r = true).card :=
    le_trans hyes_dens (Nat.mul_le_mul_left 3 (Finset.card_le_card hyes_sub))
  have hδ_pos : (0 : ℝ) < 1 / (3 * ((n : ℝ) + 1)) := by positivity
  have hδ_small : (n : ℝ) * (1 / (3 * ((n : ℝ) + 1))) < 2 / 3 := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hgood := prefixSearch_soundness NotBad hδ_pos hδ_small hroot (decOracle n x)
    (hdec_valid n hn_min x)
  simp only [NotBad, decide_eq_true_eq] at hgood
  have hj := hgood jα
  rwa [hjα] at hj

/-! ### 5. Reconstructive Targeted PRGs via Nisan–Wigderson Designs and List-Decodable Codes -/

/-- Prediction of a Nisan–Wigderson reconstruction with an optional output negation bit `flip`
accounting for two-sided distinguishing advantage. -/
@[expose] def guessWithSign {ℓ r a m : ℕ} {D : Design ℓ r a m}
    (R : Reconstruction D) (flip : Bool) (test : BooleanFunction m) (x : BitString r) : Bool :=
  R.guess test x ^^ flip

private theorem guessWithSign_true_eq_guess_not {ℓ r a m : ℕ} {D : Design ℓ r a m}
    (R : Reconstruction D) (test : BooleanFunction m) (x : BitString r) :
    guessWithSign R true test x = R.guess (fun y => !test y) x := by
  unfold guessWithSign Reconstruction.guess nextBitGuess
  have hbool : ∀ (b t : Bool), ((if t = true then b else !b) ^^ true) =
      if (!t) = true then b else !b := by
    intro b t; cases b <;> cases t <;> rfl
  exact hbool R.bit _

/-- **Two-sided Nisan–Wigderson reconstruction.** If `0 < m` and a deterministic test `test`
distinguishes `NisanWigderson.generator D h` from uniform with absolute advantage at least `α`,
then there exist `R : Reconstruction D` (of bit-length at most `m * 2 ^ a`) and a sign bit
`flip : Bool` whose 1-query predictor `guessWithSign R flip test` agrees with `h` on at least a
`1 / 2 + α / m` fraction of inputs. -/
theorem exists_reconstruction_of_advantage_le {ℓ r a m : ℕ} (hm : 0 < m)
    (D : Design ℓ r a m) (h : BooleanFunction r) (test : BooleanFunction m) {α : ℝ}
    (hadv : α ≤ (NisanWigderson.generator D h).advantage (fun y => PMF.pure (test y))) :
    ∃ (R : Reconstruction D) (flip : Bool),
      1 / 2 + α / (m : ℝ) ≤
        (Finset.dens {x : BitString r | guessWithSign R flip test x = h x} : ℝ) ∧
      reconstructionBits D R.pos ≤ m * 2 ^ a := by
  rw [Generator.advantage] at hadv
  rcases le_abs.mp hadv with hpos | hneg
  · obtain ⟨t, ht⟩ := exists_half_add_div_le_trialAgreement D h test hm hpos
    refine ⟨Reconstruction.ofTrial D h t, false, ?_, reconstructionBits_le D _⟩
    have hguess : guessWithSign (Reconstruction.ofTrial D h t) false test =
        trialGuess D h test t := by
      funext x
      simp only [guessWithSign, Bool.xor_false]
      exact congrFun (Reconstruction.guess_ofTrial h test t) x
    simpa only [trialAgreement, hguess] using ht
  · have hreal_not : ((NisanWigderson.generator D h).realExperiment
        (fun y => PMF.pure (!test y)) true).toReal =
        1 - ((NisanWigderson.generator D h).realExperiment
          (fun y => PMF.pure (test y)) true).toReal := by
      rw [Generator.toReal_realExperiment_pure, Generator.toReal_realExperiment_pure]
      have hsplit :
          (Finset.dens {z : BitString ℓ | test (NisanWigderson.generator D h z) = true} : ℝ) +
          (Finset.dens {z : BitString ℓ | test (NisanWigderson.generator D h z) = false} : ℝ) =
          1 := by
        norm_cast
        simpa only [Bool.not_eq_true, Finset.dens_univ] using
          Finset.dens_filter_add_dens_filter_not_eq_dens (s := Finset.univ)
            (fun z : BitString ℓ => test (NisanWigderson.generator D h z) = true)
      refine Eq.trans ?_ (by linarith :
          (Finset.dens {z : BitString ℓ | test (NisanWigderson.generator D h z) = false} : ℝ) =
          1 - (Finset.dens {z : BitString ℓ | test (NisanWigderson.generator D h z) = true} : ℝ))
      exact congrArg (fun s : Finset (BitString ℓ) => (Finset.dens s : ℝ))
        (Finset.filter_congr fun z _ => by cases test (NisanWigderson.generator D h z) <;> simp)
    have hideal_not : (Generator.idealExperiment (fun y => PMF.pure (!test y)) true).toReal =
        1 - (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal := by
      rw [Generator.toReal_idealExperiment_pure, Generator.toReal_idealExperiment_pure]
      have hsplit : (Finset.dens {y : BitString m | test y = true} : ℝ) +
          (Finset.dens {y : BitString m | test y = false} : ℝ) = 1 := by
        norm_cast
        simpa only [Bool.not_eq_true, Finset.dens_univ] using
          Finset.dens_filter_add_dens_filter_not_eq_dens (s := Finset.univ)
            (fun y : BitString m => test y = true)
      refine Eq.trans ?_ (by linarith :
          (Finset.dens {y : BitString m | test y = false} : ℝ) =
          1 - (Finset.dens {y : BitString m | test y = true} : ℝ))
      exact congrArg (fun s : Finset (BitString m) => (Finset.dens s : ℝ))
        (Finset.filter_congr fun y _ => by cases test y <;> simp)
    have hneg' : α ≤ ((NisanWigderson.generator D h).realExperiment
        (fun y => PMF.pure (!test y)) true).toReal -
        (Generator.idealExperiment (fun y => PMF.pure (!test y)) true).toReal := by
      linarith
    obtain ⟨t, ht⟩ := exists_half_add_div_le_trialAgreement D h (fun y => !test y) hm hneg'
    refine ⟨Reconstruction.ofTrial D h t, true, ?_, reconstructionBits_le D _⟩
    have hguess : guessWithSign (Reconstruction.ofTrial D h t) true test =
        trialGuess D h (fun y => !test y) t := by
      funext x
      rw [guessWithSign_true_eq_guess_not]
      exact congrFun (Reconstruction.guess_ofTrial h (fun y => !test y) t) x
    simpa only [trialAgreement, hguess] using ht

/-- Locally `(L, 1 / 2 - δ)`-list-decodable binary error-correcting code: whenever a received
word `O : BitString N` errs against `Enc z` on at most `(1 / 2 - δ) * N` coordinates, with
probability at least `2 / 3` over internal randomness `γ : BitString rDec` some list position
`pos : Fin L` recovers every bit `z i` via `Dec O i pos γ`. -/
@[expose] def IsLocallyListDecodableECC (n N L rDec : ℕ) (δ : ℝ)
    (Enc : BitString n → BitString N)
    (Dec : BitString N → Fin n → Fin L → BitString rDec → Bool) : Prop :=
  ∀ (z : BitString n) (O : BitString N),
    (((Finset.univ.filter fun p : Fin N => O p ≠ Enc z p).card : ℝ) ≤
      (1 / 2 - δ) * (N : ℝ)) →
    (2 / 3 : ℝ) ≤
      ((Finset.univ.filter fun γ : BitString rDec =>
        ∃ pos : Fin L, ∀ i : Fin n, Dec O i pos γ = z i).card : ℝ) / (2 : ℝ) ^ rDec

/-- Every `Cslib.ListCode (BitString n) (BitString r) Bool L` that list-decodes up to radius
`1 / 2 - δ` yields a deterministic (`rDec = 0`) locally list-decodable ECC of blocklength
`2 ^ r`. -/
theorem listCode_to_locallyListDecodableECC {n r L : ℕ} {δ : ℝ}
    (C : ListCode (BitString n) (BitString r) Bool L)
    (hC : C.ListDecodes (1 / 2 - δ)) :
    IsLocallyListDecodableECC n (2 ^ r) L 0 δ
      (fun z p => C.encode z ((BitString.equivFin r).symm p))
      (fun O i pos _ => C.decode (fun u => O (BitString.equivFin r u)) pos i) := by
  intro z O herr
  have hdist : (hammingDist (C.encode z) (fun u => O (BitString.equivFin r u)) : ℝ) ≤
      (1 / 2 - δ) * Fintype.card (BitString r) := by
    have hbij : hammingDist (C.encode z) (fun u => O (BitString.equivFin r u)) =
        (Finset.univ.filter fun p : Fin (2 ^ r) =>
          O p ≠ C.encode z ((BitString.equivFin r).symm p)).card := by
      unfold hammingDist
      refine Finset.card_bij
        (fun u _ => BitString.equivFin r u)
        (fun u hu => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.symm_apply_apply] at hu ⊢
          exact Ne.symm hu)
        (fun _ _ _ _ h => (BitString.equivFin r).injective h)
        (fun p hp => ⟨(BitString.equivFin r).symm p, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.apply_symm_apply] at hp ⊢
          exact Ne.symm hp, (BitString.equivFin r).apply_symm_apply p⟩)
    rw [hbij, BitString.card]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using herr
  obtain ⟨pos, hpos⟩ := hC z (fun u => O (BitString.equivFin r u)) hdist
  have hfilt : (Finset.univ.filter fun _γ : BitString 0 =>
      ∃ pos : Fin L, ∀ i : Fin n,
        C.decode (fun u => O (BitString.equivFin r u)) pos i = z i) = Finset.univ := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨pos, fun i => congrFun hpos i⟩
  rw [hfilt, Finset.card_univ, BitString.card]
  norm_num

/-- **Binary Johnson bound for the Walsh–Hadamard code.** For `1 ≤ n` and `0 < δ`, the
Walsh–Hadamard code on `n`-bit messages is `(1 / 2 - δ, ⌊1 / (4 * δ ^ 2)⌋₊)`-list-decodable. -/
theorem hadamard_isListDecodable {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    Code.IsListDecodable (Set.range (BitString.hadamardCode (ι := Fin n)))
      (1 / 2 - δ) ⌊(1 : ℝ) / (4 * δ ^ 2)⌋₊ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmin : ((2 ^ (n - 1) : ℕ) : ℕ∞) ≤
      Code.minDist (Set.range (BitString.hadamardCode (ι := Fin n))) := by
    rw [BitString.minDist_range_hadamardCode, Fintype.card_fin]
  have hrel : ((2 ^ (n - 1) : ℕ) : ℝ) / (Fintype.card (BitString n) : ℝ) = 1 / 2 := by
    rw [BitString.card]
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    rw [h2n]
    push_cast
    have hpos : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp [hpos]
  have hj := Code.isListDecodable_of_le_johnsonRadius (ι := BitString n) (α := Bool)
    (by simp : 2 ≤ Fintype.card Bool) hmin hδ (ρ := 1 / 2 - δ) (by
      rw [Fintype.card_bool, Nat.cast_ofNat, hrel, Code.johnsonRadius_two]
      norm_num)
  have hlist :
      ⌊((Fintype.card Bool : ℝ) - 1) * (((2 ^ (n - 1) : ℕ) : ℝ) / Fintype.card (BitString n)) /
          (Fintype.card Bool * δ ^ 2)⌋₊ =
      ⌊(1 : ℝ) / (4 * δ ^ 2)⌋₊ := by
    rw [Fintype.card_bool, Nat.cast_ofNat, hrel]
    congr 1
    ring
  rwa [hlist] at hj

/-- **Concrete locally list-decodable ECC witness via Walsh–Hadamard.** For `1 ≤ n` and `0 < δ`,
there exists a deterministic locally `(⌊1 / (4 * δ ^ 2)⌋₊, 1 / 2 - δ)`-list-decodable ECC with
Walsh–Hadamard encoding. -/
theorem exists_locallyListDecodableECC_hadamard {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Dec : BitString (2 ^ n) → Fin n → Fin ⌊(1 : ℝ) / (4 * δ ^ 2)⌋₊ → BitString 0 → Bool,
      IsLocallyListDecodableECC n (2 ^ n) ⌊(1 : ℝ) / (4 * δ ^ 2)⌋₊ 0 δ
        (fun z p => BitString.hadamardCode z ((BitString.equivFin n).symm p)) Dec := by
  obtain ⟨C, hCenc, hCdec⟩ :=
    (Code.isListDecodable_range_iff_exists_listCode
      (BitString.hadamardCode_injective (ι := Fin n))).mp (hadamard_isListDecodable hn hδ)
  refine ⟨fun O i pos _ => C.decode (fun u => O (BitString.equivFin n u)) pos i, ?_⟩
  have hloc := listCode_to_locallyListDecodableECC C hCdec
  simpa only [hCenc] using hloc

/-- Reconstructive Nisan–Wigderson generator built from a code encoder `Enc`, a combinatorial
design `D`, and a string `z : BitString n`. -/
@[expose] def reconstructiveNWGenerator {n r d a m : ℕ}
    (Enc : BitString n → BitString (2 ^ r)) (D : Design d r a m) (z : BitString n) :
    Generator (BitString d) (BitString m) :=
  NisanWigderson.generator D (fun u => Enc z (BitString.equivFin r u))

/-- Combined reconstruction advice pairing a two-sided Nisan–Wigderson reconstruction `(nwRecon,
flip)` with local list-decoder randomness `decTape` and list slot `listPos`. -/
structure ReconstructiveAdvice {d r a m : ℕ} (D : Design d r a m) (rDec L : ℕ) : Type where
  /-- Underlying Nisan–Wigderson overlap-table reconstruction. -/
  nwRecon : Reconstruction D
  /-- Output negation bit handling two-sided distinguishing advantage. -/
  flip : Bool
  /-- Random tape supplied to the local list-decoder. -/
  decTape : BitString rDec
  /-- Index selecting the target codeword from the decoded list. -/
  listPos : Fin L

/-- Evaluate a local reconstructor using `ReconstructiveAdvice` and oracle access to a
distinguisher `T : BooleanFunction m`. -/
@[expose] def evalReconstructiveAdvice {n r d a m L rDec : ℕ}
    {D : Design d r a m}
    (Dec : BitString (2 ^ r) → Fin n → Fin L → BitString rDec → Bool)
    (adv : ReconstructiveAdvice D rDec L) (T : BooleanFunction m) (i : Fin n) : Bool :=
  Dec (fun p => guessWithSign adv.nwRecon adv.flip T ((BitString.equivFin r).symm p))
    i adv.listPos adv.decTape

/-- **Strongly black-box reconstructive PRG theorem.** Combining any `(d, r, a, m)` design `D`
(`0 < m`) with any locally `(L, 1 / 2 - δ)`-list-decodable code `(Enc, Dec)` (`δ ≤ α / m`), any
distinguisher `T` achieving advantage at least `α` against `reconstructiveNWGenerator Enc D z`
yields compact advice `adv : ReconstructiveAdvice D rDec L` (with NW reconstruction bit-length at
most `m * 2 ^ a`) that locally reconstructs every coordinate `z i` of `z`. -/
theorem reconstructiveNWGenerator_reconstruct {n r d a m L rDec : ℕ} (hm : 0 < m)
    {D : Design d r a m}
    {Enc : BitString n → BitString (2 ^ r)}
    {Dec : BitString (2 ^ r) → Fin n → Fin L → BitString rDec → Bool}
    {δ α : ℝ} (hδ : δ ≤ α / (m : ℝ))
    (hecc : IsLocallyListDecodableECC n (2 ^ r) L rDec δ Enc Dec)
    (z : BitString n) (T : BooleanFunction m)
    (hbreak : α ≤ (reconstructiveNWGenerator Enc D z).advantage (fun y => PMF.pure (T y))) :
    ∃ adv : ReconstructiveAdvice D rDec L,
      reconstructionBits D adv.nwRecon.pos ≤ m * 2 ^ a ∧
      ∀ i : Fin n, evalReconstructiveAdvice Dec adv T i = z i := by
  let hCode : BooleanFunction r := fun u => Enc z (BitString.equivFin r u)
  obtain ⟨R, flip, hR_agree, hR_bits⟩ :=
    exists_reconstruction_of_advantage_le hm D hCode T hbreak
  let OPred : BitString (2 ^ r) := fun p =>
    guessWithSign R flip T ((BitString.equivFin r).symm p)
  have herr_le : ((Finset.univ.filter fun p : Fin (2 ^ r) => OPred p ≠ Enc z p).card : ℝ) ≤
      (1 / 2 - δ) * ((2 ^ r : ℕ) : ℝ) := by
    have hbij : (Finset.univ.filter fun p : Fin (2 ^ r) => OPred p = Enc z p).card =
        (Finset.univ.filter fun u : BitString r => guessWithSign R flip T u = hCode u).card := by
      refine Finset.card_bij
        (fun p _ => (BitString.equivFin r).symm p)
        (fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, OPred, hCode,
            Equiv.apply_symm_apply] at hp ⊢
          exact hp)
        (fun _ _ _ _ h => (BitString.equivFin r).symm.injective h)
        (fun u hu => ⟨BitString.equivFin r u, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, OPred, hCode,
            Equiv.symm_apply_apply] at hu ⊢
          exact hu, (BitString.equivFin r).symm_apply_apply u⟩)
    have hpart : (Finset.univ.filter fun p : Fin (2 ^ r) => OPred p = Enc z p).card +
        (Finset.univ.filter fun p : Fin (2 ^ r) => OPred p ≠ Enc z p).card = 2 ^ r := by
      have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ r))))
        (fun p => OPred p = Enc z p)
      rw [Finset.card_univ, Fintype.card_fin] at hp
      exact hp
    have hpart_r : ((Finset.univ.filter fun p : Fin (2 ^ r) => OPred p = Enc z p).card : ℝ) +
        ((Finset.univ.filter fun p : Fin (2 ^ r) => OPred p ≠ Enc z p).card : ℝ) = (2 : ℝ) ^ r := by
      exact_mod_cast hpart
    rw [Finset.nnratCast_dens, BitString.card, ← hbij] at hR_agree
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hgood_mul : ((1 / 2 : ℝ) + α / (m : ℝ)) * (2 : ℝ) ^ r ≤
        ((Finset.univ.filter fun p : Fin (2 ^ r) => OPred p = Enc z p).card : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_right hR_agree (le_of_lt h2pos)
      have hrhs :
          (((Finset.univ.filter fun p : Fin (2 ^ r) => OPred p = Enc z p).card : ℝ) /
            ((2 ^ r : ℕ) : ℝ)) * (2 : ℝ) ^ r =
          ((Finset.univ.filter fun p : Fin (2 ^ r) => OPred p = Enc z p).card : ℝ) := by
        push_cast
        field_simp [ne_of_gt h2pos]
      simpa only [hrhs] using hm1
    push_cast
    nlinarith
  have hdec := hecc z OPred herr_le
  have hcard_pos : 0 < (Finset.univ.filter fun γ : BitString rDec =>
      ∃ pos : Fin L, ∀ i : Fin n, Dec OPred i pos γ = z i).card := by
    by_contra h0
    have heq0 : (Finset.univ.filter fun γ : BitString rDec =>
        ∃ pos : Fin L, ∀ i : Fin n, Dec OPred i pos γ = z i).card = 0 := by omega
    rw [heq0, Nat.cast_zero, zero_div] at hdec
    linarith
  obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hcard_pos
  rcases (Finset.mem_filter.mp hγ).2 with ⟨pos, hpos_ok⟩
  exact ⟨⟨R, flip, γ, pos⟩, hR_bits, hpos_ok⟩

/-- Truncating a zero-extended bitstring back to its original length recovers it. -/
@[simp] theorem zeroExtend_zeroExtend_of_le {m tLen : ℕ} (hm : m ≤ tLen) (x : BitString m) :
    BitString.zeroExtend (d' := m) (BitString.zeroExtend (d' := tLen) x) = x := by
  funext i
  have hi : i.val < tLen := lt_of_lt_of_le i.isLt hm
  simp [BitString.zeroExtend, hi, i.isLt]

/-- Distinguishing advantage of a target-aware deterministic test `A x : BooleanFunction m` against
a targeted PRG `G x : Generator (BitString sLen) (BitString m)` at target `x`. -/
@[expose] noncomputable def targetedPRGAdv {tLen sLen m : ℕ}
    (G : BitString tLen → Generator (BitString sLen) (BitString m))
    (A : BitString tLen → BooleanFunction m) (x : BitString tLen) : ℝ :=
  (G x).advantage (fun y => PMF.pure (A x y))

/-- Counting-form characterization of `targetedPRGAdv`. -/
theorem targetedPRGAdv_eq {tLen sLen m : ℕ}
    (G : BitString tLen → Generator (BitString sLen) (BitString m))
    (A : BitString tLen → BooleanFunction m) (x : BitString tLen) :
    targetedPRGAdv G A x =
      |(#{s : BitString sLen | A x (G x s) = true} : ℝ) / 2 ^ sLen -
       #{y : BitString m | A x y = true} / 2 ^ m| :=
  Generator.advantage_pure_eq (G x) (A x)

/-- Almost-all-target `< 1 / 6`-security of a targeted PRG family `G` against an indexed family of
distinguishers `distFam`. -/
@[expose] def IsTargetedPRG {DistIdx : Type}
    (targetLen seedLen : ℕ → ℕ)
    (distFam : DistIdx → (m : ℕ) → BitString (targetLen m) → BooleanFunction m)
    (G : (m : ℕ) → BitString (targetLen m) → Generator (BitString (seedLen m)) (BitString m)) :
    Prop :=
  ∀ δIdx : DistIdx, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ x : BitString (targetLen m),
    targetedPRGAdv (G m) (distFam δIdx m) x < 1 / 6

/-- **Local leakage-resilient hardness yields a targeted PRG.** If no compact
`ReconstructiveAdvice` reconstructs `f x` from oracle access to `A x`, then
`reconstructiveNWGenerator Enc D (f x)` fools `A x` within advantage `< 1 / 6`. -/
theorem localLeakageHard_implies_targetedPRG
    {n r d a m L rDec : ℕ} (hm : 0 < m)
    {D : Design d r a m}
    {Enc : BitString n → BitString (2 ^ r)}
    {Dec : BitString (2 ^ r) → Fin n → Fin L → BitString rDec → Bool}
    {δ : ℝ} (hδ : δ ≤ (1 / 6 : ℝ) / (m : ℝ))
    (hecc : IsLocallyListDecodableECC n (2 ^ r) L rDec δ Enc Dec)
    (f : BitString n → BitString n)
    (A : BitString n → BooleanFunction m)
    (x : BitString n)
    (hno_adv : ∀ adv : ReconstructiveAdvice D rDec L,
      ∃ i : Fin n, evalReconstructiveAdvice Dec adv (A x) i ≠ f x i) :
    targetedPRGAdv (fun x' => reconstructiveNWGenerator Enc D (f x')) A x < 1 / 6 := by
  by_contra hge
  push Not at hge
  obtain ⟨adv, _, hadv_ok⟩ :=
    reconstructiveNWGenerator_reconstruct hm hδ hecc (f x) (A x) hge
  obtain ⟨i, hi_ne⟩ := hno_adv adv
  exact hi_ne (hadv_ok i)

/-! ### 6. High-End and Low-End Time Classes, Promise-BPP Derandomization, and Amplification -/

/-- A class of running-time bounds `𝒞 : Set (ℕ → ℕ)` is *nice* if it is closed under outer
polynomial multiplication and inner polynomial composition `n ↦ p(n) * t(q(n))`. -/
@[expose] def IsNiceTimeClass (𝒞 : Set (ℕ → ℕ)) : Prop :=
  ∀ t ∈ 𝒞, ∀ p q : Polynomial ℕ, (fun n => p.eval n * t (q.eval n)) ∈ 𝒞

/-- Closure of a class of running-time bounds under self-composition `t ↦ t ∘ t`. -/
@[expose] def IsSelfCompClosed (𝒞 : Set (ℕ → ℕ)) : Prop :=
  ∀ t ∈ 𝒞, (fun n => t (t n)) ∈ 𝒞

/-- High-end polynomial running-time bounds `{t | ∃ p : Polynomial ℕ, ∀ n, t n ≤ p.eval n}`. -/
@[expose] def PolyTimeBounds : Set (ℕ → ℕ) :=
  {t | ∃ p : Polynomial ℕ, ∀ n : ℕ, t n ≤ p.eval n}

/-- Polynomial time bounds form a nice time class. -/
theorem polyTimeBounds_isNice : IsNiceTimeClass PolyTimeBounds := by
  rintro t ⟨pt, hpt⟩ p q
  refine ⟨p * pt.comp q, fun n => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_comp]
  exact Nat.mul_le_mul_left (p.eval n) (hpt (q.eval n))

/-- Quadratic-only time bounds `{t | ∃ C, ∀ n, t n ≤ C * (n + 1) ^ 2}`. -/
@[expose] def QuadraticTimeBounds : Set (ℕ → ℕ) :=
  {t | ∃ C : ℕ, ∀ n : ℕ, t n ≤ C * (n + 1) ^ 2}

/-- Quadratic-only time bounds do not form a nice time class. -/
theorem quadraticTimeBounds_not_isNice : ¬ IsNiceTimeClass QuadraticTimeBounds := by
  intro hnice
  have hsq : (fun n : ℕ => n ^ 2) ∈ QuadraticTimeBounds :=
    ⟨1, fun n => by
      calc
        n ^ 2 ≤ n ^ 2 + (2 * n + 1) := Nat.le_add_right _ _
        _ = 1 * (n + 1) ^ 2 := by ring⟩
  have hcomp := hnice _ hsq 1 (Polynomial.X ^ 2)
  rcases hcomp with ⟨C, hC⟩
  have hval := hC (2 * C + 4)
  simp only [Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, one_mul] at hval
  have h1 : ((2 * C + 4) ^ 2) ^ 2 = (2 * C + 4) ^ 4 := by ring
  rw [h1] at hval
  nlinarith

private theorem nat_sq_le_two_pow : ∀ q : ℕ, 4 ≤ q → q ^ 2 ≤ 2 ^ q
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | q + 5, _ => by
      have ih := nat_sq_le_two_pow (q + 4) (by omega)
      have hlin : 2 * (q + 4) + 1 ≤ (q + 4) ^ 2 := by nlinarith
      calc
        (q + 5) ^ 2 = (q + 4) ^ 2 + (2 * (q + 4) + 1) := by ring
        _ ≤ (q + 4) ^ 2 + (q + 4) ^ 2 := by omega
        _ ≤ 2 ^ (q + 4) + 2 ^ (q + 4) := Nat.add_le_add ih ih
        _ = 2 ^ (q + 5) := by ring

private theorem pow_two_mul_le_const_two_pow (A : ℕ) (r : ℕ) :
    r ^ (2 * A) ≤ (5 * (A + 1)) ^ (2 * A) * 2 ^ r := by
  let q := r / (A + 1)
  by_cases hq4 : q < 4
  · have hr_lt : r < 5 * (A + 1) := by
      have hdiv := Nat.div_add_mod r (A + 1)
      have hmod : r % (A + 1) < A + 1 := Nat.mod_lt r (by omega)
      change (A + 1) * q + r % (A + 1) = r at hdiv
      nlinarith
    have hpow : r ^ (2 * A) ≤ (5 * (A + 1)) ^ (2 * A) :=
      Nat.pow_le_pow_left (Nat.le_of_lt hr_lt) (2 * A)
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    calc
      r ^ (2 * A) ≤ (5 * (A + 1)) ^ (2 * A) * 1 := by omega
      _ ≤ (5 * (A + 1)) ^ (2 * A) * 2 ^ r := Nat.mul_le_mul_left _ h1
  · push Not at hq4
    have hq_sq : (q ^ 2) ^ A ≤ 2 ^ r := by
      calc
        (q ^ 2) ^ A ≤ (2 ^ q) ^ A := Nat.pow_le_pow_left (nat_sq_le_two_pow q hq4) A
        _ = 2 ^ (q * A) := (pow_mul 2 q A).symm
        _ ≤ 2 ^ (q * (A + 1)) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left q (by omega))
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self r (A + 1))
    have hr_le : r ≤ 5 * (A + 1) * q := by
      have hdiv := Nat.div_add_mod r (A + 1)
      have hmod : r % (A + 1) < A + 1 := Nat.mod_lt r (by omega)
      change (A + 1) * q + r % (A + 1) = r at hdiv
      nlinarith
    calc
      r ^ (2 * A) ≤ (5 * (A + 1) * q) ^ (2 * A) := Nat.pow_le_pow_left hr_le (2 * A)
      _ = (5 * (A + 1)) ^ (2 * A) * (q ^ 2) ^ A := by
          rw [Nat.mul_pow, pow_mul q 2 A]
      _ ≤ (5 * (A + 1)) ^ (2 * A) * 2 ^ r := Nat.mul_le_mul_left _ hq_sq

private theorem natPoly_le_const_pow (p : Polynomial ℕ) :
    ∃ (C d : ℕ), 1 ≤ C ∧ 1 ≤ d ∧ ∀ n : ℕ, p.eval n ≤ C * (n + 1) ^ d := by
  refine ⟨p.eval 1 + 1, p.natDegree + 1, by omega, by omega, fun n => ?_⟩
  have heval_n : p.eval n = ∑ e ∈ p.support, p.coeff e * n ^ e := by
    simp [Polynomial.eval, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  have heval_1 : (∑ e ∈ p.support, p.coeff e * 1 ^ e) = p.eval 1 := by
    simp [Polynomial.eval, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [heval_n]
  calc
    (∑ e ∈ p.support, p.coeff e * n ^ e)
      ≤ ∑ e ∈ p.support, p.coeff e * (n + 1) ^ (p.natDegree + 1) := by
          refine Finset.sum_le_sum fun e he => Nat.mul_le_mul_left _ ?_
          calc
            n ^ e ≤ (n + 1) ^ e := Nat.pow_le_pow_left (by omega) e
            _ ≤ (n + 1) ^ (p.natDegree + 1) :=
                Nat.pow_le_pow_right (by omega)
                  (Nat.le_succ_of_le (Polynomial.le_natDegree_of_mem_supp e he))
    _ = p.eval 1 * (n + 1) ^ (p.natDegree + 1) := by
          rw [← Finset.sum_mul, ← heval_1]
          congr 1
          exact Finset.sum_congr rfl fun e _ => by simp
    _ ≤ (p.eval 1 + 1) * (n + 1) ^ (p.natDegree + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_succ (p.eval 1))

/-- Low-end subexponential running-time bounds `⋂_{ε > 0} O(2 ^ (n ^ ε))`, expressed in `ℕ` as
`∀ k ≥ 1, ∃ C ≥ 1, ∀ n, ∃ r, r ^ k ≤ n + 1 ∧ t n ≤ C * 2 ^ r`. -/
@[expose] def SubexpTimeBounds : Set (ℕ → ℕ) :=
  {t | ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, ∃ r : ℕ, r ^ k ≤ n + 1 ∧ t n ≤ C * 2 ^ r}

/-- Largest natural number `r ≤ m` satisfying `r ^ k ≤ m`. -/
@[expose] def intRootFloor (k m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun r => r ^ k ≤ m)).sup id

/-- Exact floor characterization of `intRootFloor`. -/
theorem intRootFloor_spec {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (intRootFloor k m) ^ k ≤ m ∧ m < (intRootFloor k m + 1) ^ k := by
  let S := (Finset.range (m + 1)).filter (fun r => r ^ k ≤ m)
  have h0_mem : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rw [zero_pow (by omega)]; omega⟩
  have hne : S.Nonempty := ⟨0, h0_mem⟩
  obtain ⟨rmax, hrmax_mem, hrmax_eq⟩ := Finset.exists_mem_eq_sup S hne id
  have hr_eq : intRootFloor k m = rmax := hrmax_eq
  rw [hr_eq]
  refine ⟨(Finset.mem_filter.mp hrmax_mem).2, ?_⟩
  by_contra hle
  push Not at hle
  have hlt_m1 : rmax + 1 < m + 1 := by
    have h1 : rmax + 1 ≤ (rmax + 1) ^ k := Nat.le_self_pow (by omega) (rmax + 1)
    omega
  have hmem_succ : rmax + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_m1, hle⟩
  have hsup : rmax + 1 ≤ S.sup id := Finset.le_sup (f := id) hmem_succ
  rw [hrmax_eq] at hsup
  dsimp only [id] at hsup
  omega

/-- Every polynomial time bound belongs to `SubexpTimeBounds`. -/
theorem polyTimeBounds_subset_subexpTimeBounds : PolyTimeBounds ⊆ SubexpTimeBounds := by
  rintro t ⟨p, hp⟩ k hk
  obtain ⟨Cp, dp, hCp, _, hp_bnd⟩ := natPoly_le_const_pow p
  let A := k * dp
  let KExp := (5 * (A + 1)) ^ (2 * A)
  refine ⟨Cp * KExp * 2, Nat.succ_le_of_lt (by positivity : 0 < Cp * KExp * 2), fun n => ?_⟩
  let r := intRootFloor k (n + 1)
  obtain ⟨hr_le, hr_gt⟩ := intRootFloor_spec hk (n + 1)
  refine ⟨r, hr_le, ?_⟩
  have hbase := pow_two_mul_le_const_two_pow A (r + 1)
  have h1 : (r + 1) ^ A ≤ (r + 1) ^ (2 * A) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  calc
    t n ≤ p.eval n := hp n
    _ ≤ Cp * (n + 1) ^ dp := hp_bnd n
    _ ≤ Cp * ((r + 1) ^ k) ^ dp :=
        Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left (Nat.le_of_lt hr_gt) dp)
    _ = Cp * (r + 1) ^ A := by rw [← pow_mul]
    _ ≤ Cp * (KExp * 2 ^ (r + 1)) := Nat.mul_le_mul_left Cp (le_trans h1 hbase)
    _ = (Cp * KExp * 2) * 2 ^ r := by rw [h2r]; ring

/-- **Subexponential time bounds form a nice time class.** Closure under outer polynomial
multiplication and inner polynomial composition supports low-end derandomization characterizations.
-/
theorem subexpTimeBounds_isNice : IsNiceTimeClass SubexpTimeBounds := by
  intro t ht p q k hk
  obtain ⟨Cp, dp, hCp, _, hp_bnd⟩ := natPoly_le_const_pow p
  obtain ⟨Cq, dq, _, hdq, hq_bnd⟩ := natPoly_le_const_pow q
  obtain ⟨Ct, hCt, ht_sub⟩ :=
    ht (4 * k * dq) (Nat.succ_le_of_lt (by positivity : 0 < 4 * k * dq))
  let K1 := Cq + Ct + 1
  let BThresh := max K1 (2 ^ k)
  let Ap := 2 * k * dp
  let Kp := (5 * (Ap + 1)) ^ (2 * Ap)
  let COut := (Cp * Kp * 2) * (Ct * 2 ^ BThresh) * 2 ^ (2 * 2 ^ k)
  have hCout : 1 ≤ COut := Nat.succ_le_of_lt (by dsimp [COut]; positivity)
  refine ⟨COut, hCout, fun n => ?_⟩
  obtain ⟨r₁, hr₁_pow, ht_qn⟩ := ht_sub (q.eval n)
  let r₂ := intRootFloor (2 * k) (n + 1)
  obtain ⟨hr₂_le, hr₂_gt⟩ := intRootFloor_spec (by omega : 1 ≤ 2 * k) (n + 1)
  have hp_r2 : p.eval n ≤ (Cp * Kp * 2) * 2 ^ r₂ := by
    have hbase := pow_two_mul_le_const_two_pow Ap (r₂ + 1)
    have h1 : (r₂ + 1) ^ Ap ≤ (r₂ + 1) ^ (2 * Ap) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc
      p.eval n ≤ Cp * (n + 1) ^ dp := hp_bnd n
      _ ≤ Cp * ((r₂ + 1) ^ (2 * k)) ^ dp :=
          Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left (Nat.le_of_lt hr₂_gt) dp)
      _ = Cp * (r₂ + 1) ^ Ap := by rw [← pow_mul]
      _ ≤ Cp * (Kp * 2 ^ (r₂ + 1)) := Nat.mul_le_mul_left Cp (le_trans h1 hbase)
      _ = (Cp * Kp * 2) * 2 ^ r₂ := by rw [pow_succ]; ring
  have hr1_4k : r₁ ^ (4 * k) ≤ K1 * (n + 1) := by
    have hdq_ineq : (r₁ ^ (4 * k)) ^ dq ≤ (K1 * (n + 1)) ^ dq := by
      have h1d : 1 ≤ (n + 1) ^ dq := Nat.one_le_pow dq (n + 1) (by omega)
      have hK1_pow : K1 ≤ K1 ^ dq := Nat.le_self_pow (by omega) K1
      calc
        (r₁ ^ (4 * k)) ^ dq = r₁ ^ (4 * k * dq) := (pow_mul r₁ (4 * k) dq).symm
        _ ≤ q.eval n + 1 := hr₁_pow
        _ ≤ Cq * (n + 1) ^ dq + (n + 1) ^ dq := Nat.add_le_add (hq_bnd n) h1d
        _ ≤ K1 * (n + 1) ^ dq := by dsimp [K1]; nlinarith
        _ ≤ K1 ^ dq * (n + 1) ^ dq := Nat.mul_le_mul_right _ hK1_pow
        _ = (K1 * (n + 1)) ^ dq := (Nat.mul_pow K1 (n + 1) dq).symm
    by_contra hgt
    push Not at hgt
    have hlt_pow : (K1 * (n + 1)) ^ dq < (r₁ ^ (4 * k)) ^ dq :=
      Nat.pow_lt_pow_left hgt (by omega)
    omega
  let r₁Eff := if r₁ < BThresh then 0 else r₁
  have hr₁_eff_2k : r₁Eff ^ (2 * k) ≤ n + 1 := by
    dsimp [r₁Eff]
    split_ifs with hsmall
    · rw [zero_pow (by omega)]; omega
    · push Not at hsmall
      have hK1_le : K1 ≤ r₁ := le_trans (le_max_left _ _) hsmall
      have hr_2k : r₁ ≤ r₁ ^ (2 * k) := Nat.le_self_pow (by omega) r₁
      have hmul_le : K1 * r₁ ^ (2 * k) ≤ r₁ ^ (4 * k) := by
        calc
          K1 * r₁ ^ (2 * k) ≤ r₁ ^ (2 * k) * r₁ ^ (2 * k) :=
              Nat.mul_le_mul_right _ (le_trans hK1_le hr_2k)
          _ = r₁ ^ (4 * k) := by rw [← pow_add]; ring_nf
      have hcomb := le_trans hmul_le hr1_4k
      have hK1_pos : 0 < K1 := by dsimp [K1]; omega
      exact le_of_mul_le_mul_left hcomb hK1_pos
  have ht_eff : t (q.eval n) ≤ (Ct * 2 ^ BThresh) * 2 ^ r₁Eff := by
    dsimp [r₁Eff]
    split_ifs with hsmall
    · simp only [pow_zero, mul_one]
      exact le_trans ht_qn (Nat.mul_le_mul_left Ct
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hsmall)))
    · calc
        t (q.eval n) ≤ Ct * 2 ^ r₁ := ht_qn
        _ = Ct * 1 * 2 ^ r₁ := by ring
        _ ≤ Ct * 2 ^ BThresh * 2 ^ r₁ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Ct Nat.one_le_two_pow)
  let rMax := max r₁Eff r₂
  have hrmax_2k : rMax ^ (2 * k) ≤ n + 1 := by
    dsimp [rMax]
    rcases max_choice r₁Eff r₂ with hmax | hmax <;> rw [hmax]
    · exact hr₁_eff_2k
    · exact hr₂_le
  have hsum_rmax : r₁Eff + r₂ ≤ 2 * rMax := by
    have hle1 : r₁Eff ≤ rMax := le_max_left _ _
    have hle2 : r₂ ≤ rMax := le_max_right _ _
    omega
  by_cases hrm_small : rMax < 2 ^ k
  · refine ⟨0, by rw [zero_pow (by omega)]; omega, ?_⟩
    have hpow_le : 2 ^ (r₁Eff + r₂) ≤ 2 ^ (2 * 2 ^ k) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc
      p.eval n * t (q.eval n)
        ≤ ((Cp * Kp * 2) * 2 ^ r₂) * ((Ct * 2 ^ BThresh) * 2 ^ r₁Eff) :=
            Nat.mul_le_mul hp_r2 ht_eff
      _ = (Cp * Kp * 2) * (Ct * 2 ^ BThresh) * (2 ^ r₁Eff * 2 ^ r₂) := by ring
      _ = (Cp * Kp * 2) * (Ct * 2 ^ BThresh) * 2 ^ (r₁Eff + r₂) := by rw [← pow_add]
      _ ≤ (Cp * Kp * 2) * (Ct * 2 ^ BThresh) * 2 ^ (2 * 2 ^ k) :=
            Nat.mul_le_mul_left _ hpow_le
      _ = COut * 2 ^ 0 := by simp [COut]
  · push Not at hrm_small
    refine ⟨r₁Eff + r₂, ?_, ?_⟩
    · have hrmax_k : rMax ≤ rMax ^ k := Nat.le_self_pow (by omega) rMax
      calc
        (r₁Eff + r₂) ^ k ≤ (2 * rMax) ^ k := Nat.pow_le_pow_left hsum_rmax k
        _ = 2 ^ k * rMax ^ k := Nat.mul_pow 2 rMax k
        _ ≤ rMax ^ k * rMax ^ k :=
            Nat.mul_le_mul_right _ (le_trans hrm_small hrmax_k)
        _ = rMax ^ (2 * k) := by rw [← pow_add, ← two_mul]
        _ ≤ n + 1 := hrmax_2k
    · calc
        p.eval n * t (q.eval n)
          ≤ ((Cp * Kp * 2) * 2 ^ r₂) * ((Ct * 2 ^ BThresh) * 2 ^ r₁Eff) :=
              Nat.mul_le_mul hp_r2 ht_eff
        _ = (Cp * Kp * 2) * (Ct * 2 ^ BThresh) * 1 * (2 ^ r₁Eff * 2 ^ r₂) := by ring
        _ = (Cp * Kp * 2) * (Ct * 2 ^ BThresh) * 1 * 2 ^ (r₁Eff + r₂) := by rw [← pow_add]
        _ ≤ COut * 2 ^ (r₁Eff + r₂) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.one_le_two_pow)

/-- Half-exponential growth witness `halfIterExp(n) = 2 ^ (2 ^ ⌊√(⌊log₂ n⌋)⌋)`. -/
@[expose] def halfIterExp (n : ℕ) : ℕ :=
  2 ^ (2 ^ Nat.sqrt (Nat.log 2 n))

/-- `halfIterExp` belongs to `SubexpTimeBounds`. -/
theorem halfIterExp_mem_subexpTimeBounds : halfIterExp ∈ SubexpTimeBounds := by
  intro k hk
  let C : ℕ := 2 ^ (2 ^ (2 ^ k))
  refine ⟨C, Nat.one_le_two_pow, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, by rw [zero_pow (by omega)]; omega, ?_⟩
    unfold halfIterExp
    simp only [Nat.log_zero_right, Nat.sqrt_zero, pow_zero, pow_one, mul_one]
    have h2 : 1 ≤ 2 ^ (2 ^ k) := Nat.one_le_two_pow
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (2 ^ (2 ^ k)) := Nat.pow_le_pow_right (by omega) h2
  · let m := Nat.log 2 n
    let u := Nat.sqrt m
    have hm_pow : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn0
    have hu_sq : u * u ≤ m := Nat.sqrt_le m
    by_cases huk : u < k
    · refine ⟨0, by rw [zero_pow (by omega)]; omega, ?_⟩
      simp only [pow_zero, mul_one]
      change 2 ^ (2 ^ u) ≤ 2 ^ (2 ^ (2 ^ k))
      have hu_lt : u < 2 ^ k := lt_trans huk Nat.lt_two_pow_self
      have h1 : 2 ^ u ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hu_lt)
      exact Nat.pow_le_pow_right (by omega) h1
    · push Not at huk
      refine ⟨2 ^ u, ?_, ?_⟩
      · calc
          (2 ^ u) ^ k = 2 ^ (u * k) := (pow_mul 2 u k).symm
          _ ≤ 2 ^ (u * u) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left u huk)
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hu_sq
          _ ≤ n + 1 := by omega
      · unfold halfIterExp
        calc
          2 ^ (2 ^ u) = 1 * 2 ^ (2 ^ u) := (one_mul _).symm
          _ ≤ C * 2 ^ (2 ^ u) := Nat.mul_le_mul_right _ Nat.one_le_two_pow

private theorem four_sq_add_lt_two_pow : ∀ s : ℕ, 10 ≤ s → 4 * s ^ 2 + s < 2 ^ s
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, h => by omega
  | 7, h => by omega
  | 8, h => by omega
  | 9, h => by omega
  | 10, _ => by norm_num
  | s + 11, _ => by
      have ih := four_sq_add_lt_two_pow (s + 10) (by omega)
      have hstep : 8 * (s + 10) + 5 ≤ 4 * (s + 10) ^ 2 + (s + 10) := by nlinarith
      calc
        4 * (s + 11) ^ 2 + (s + 11)
          = (4 * (s + 10) ^ 2 + (s + 10)) + (8 * (s + 10) + 5) := by ring
        _ < 2 ^ (s + 10) + 2 ^ (s + 10) := by omega
        _ = 2 ^ (s + 11) := by ring

/-- **Separation between niceness and self-composition.** Although `SubexpTimeBounds` is a nice
time class (`subexpTimeBounds_isNice`), it is not closed under self-composition:
`halfIterExp ∘ halfIterExp` escapes `SubexpTimeBounds`. -/
theorem subexpTimeBounds_not_selfCompClosed : ¬ IsSelfCompClosed SubexpTimeBounds := by
  intro hclosed
  have hcomp := hclosed halfIterExp halfIterExp_mem_subexpTimeBounds
  obtain ⟨C, _, hC⟩ := hcomp 2 (by omega)
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = C + 10 := ⟨C + 10, rfl⟩
  have hs10 : 10 ≤ s := by omega
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = 2 ^ (4 * s ^ 2) := ⟨2 ^ (4 * s ^ 2), rfl⟩
  obtain ⟨r, hr_sq, hub⟩ := hC n
  have h1 : halfIterExp n = 2 ^ (2 ^ (2 * s)) := by
    rw [hn_def]
    unfold halfIterExp
    have hlog : Nat.log 2 (2 ^ (4 * s ^ 2)) = 4 * s ^ 2 := Nat.log_pow (by omega) (4 * s ^ 2)
    have hsq : 4 * s ^ 2 = (2 * s) * (2 * s) := by ring
    rw [hlog, hsq, Nat.sqrt_eq (2 * s)]
  have h2 : halfIterExp (halfIterExp n) = 2 ^ (2 ^ (2 ^ s)) := by
    rw [h1]
    unfold halfIterExp
    have hlog : Nat.log 2 (2 ^ (2 ^ (2 * s))) = 2 ^ (2 * s) := Nat.log_pow (by omega) _
    have hsq : 2 ^ (2 * s) = (2 ^ s) * (2 ^ s) := by
      have : 2 * s = s + s := by omega
      rw [this, pow_add]
    rw [hlog, hsq, Nat.sqrt_eq (2 ^ s)]
  dsimp only at hub
  rw [h2] at hub
  have hr_le : r ≤ n + 1 := by
    by_cases hr0 : r = 0
    · omega
    · have : r ≤ r ^ 2 := Nat.le_self_pow (by omega) r
      omega
  have hC_lt : C < 2 ^ s :=
    lt_trans (by omega : C < s) Nat.lt_two_pow_self
  have hprod_lt : C * 2 ^ r < 2 ^ (s + (n + 1)) := by
    calc
      C * 2 ^ r < 2 ^ s * 2 ^ r := Nat.mul_lt_mul_of_pos_right hC_lt (by positivity)
      _ ≤ 2 ^ s * 2 ^ (n + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hr_le)
      _ = 2 ^ (s + (n + 1)) := (pow_add 2 s (n + 1)).symm
  have hexp_lt : s + (n + 1) < 2 ^ (2 ^ s) := by
    have hdom := four_sq_add_lt_two_pow s hs10
    have hs_lt_n : s + 1 < n := by
      have hsp1_le : s + 1 ≤ 4 * s ^ 2 := by nlinarith
      have hlt_pow : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
      have hpow_mono : 2 ^ (s + 1) ≤ 2 ^ (4 * s ^ 2) :=
        Nat.pow_le_pow_right (by omega) hsp1_le
      rw [hn_def]
      exact lt_of_lt_of_le hlt_pow hpow_mono
    have hsum_lt : s + (n + 1) < 2 * n := by omega
    have h2n_eq : 2 * n = 2 ^ (4 * s ^ 2 + 1) := by
      rw [hn_def, pow_succ 2 (4 * s ^ 2), mul_comm]
    have hexp2 : 4 * s ^ 2 + 1 < 2 ^ s := by omega
    calc
      s + (n + 1) < 2 ^ (4 * s ^ 2 + 1) := by rwa [← h2n_eq]
      _ < 2 ^ (2 ^ s) := Nat.pow_lt_pow_right (by omega) hexp2
  have htower : 2 ^ (s + (n + 1)) < 2 ^ (2 ^ (2 ^ s)) :=
    Nat.pow_lt_pow_right (by omega) hexp_lt
  omega

/-- Bounded-error YES predicate on `m` random bits: acceptance probability at least `2 / 3`. -/
@[expose] def IsBoundedErrorYes (m : ℕ) (P : BooleanFunction m) : Prop :=
  2 * 2 ^ m ≤ 3 * #{r : BitString m | P r = true}

/-- Bounded-error NO predicate on `m` random bits: acceptance probability at most `1 / 3`. -/
@[expose] def IsBoundedErrorNo (m : ℕ) (P : BooleanFunction m) : Prop :=
  3 * #{r : BitString m | P r = true} ≤ 2 ^ m

/-- Deterministic seed-majority derandomizer using a targeted PRG `G` on zero-extended target
`BitString.zeroExtend x`. -/
@[expose] def derandWithTargetedPRG {m tLen sLen : ℕ}
    (G : BitString tLen → Generator (BitString sLen) (BitString m))
    (A : BitString m → BooleanFunction m) (x : BitString m) : Bool :=
  decide (2 ^ sLen < 2 * #{s : BitString sLen | A x (G (BitString.zeroExtend x) s) = true})

/-- **Fixed-length targeted PRG derandomization.** Whenever `m ≤ tLen` and `G` fools the
unpadded distinguisher `(xPad, r) ↦ A (zeroExtend xPad) r` on `zeroExtend x` within `< 1 / 6`,
`derandWithTargetedPRG G A x` accepts every `(2 / 3)`-YES instance and rejects every
`(1 / 3)`-NO instance. -/
theorem targetedPRG_derandomizes_boundedError {m tLen sLen : ℕ} (hm : m ≤ tLen)
    (G : BitString tLen → Generator (BitString sLen) (BitString m))
    (A : BitString m → BooleanFunction m) (x : BitString m)
    (hsec : targetedPRGAdv G (fun xPad r => A (BitString.zeroExtend xPad) r)
      (BitString.zeroExtend x) < 1 / 6) :
    (IsBoundedErrorYes m (A x) → derandWithTargetedPRG G A x = true) ∧
    (IsBoundedErrorNo m (A x) → derandWithTargetedPRG G A x = false) := by
  rw [targetedPRGAdv_eq] at hsec
  simp only [zeroExtend_zeroExtend_of_le hm] at hsec
  have habs := abs_lt.mp hsec
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ sLen := by positivity
  set seedCnt := #{s : BitString sLen | A x (G (BitString.zeroExtend x) s) = true}
  set accCnt := #{y : BitString m | A x y = true}
  constructor
  · intro hyes
    unfold derandWithTargetedPRG
    rw [decide_eq_true_eq]
    have hyes_r : (2 / 3 : ℝ) ≤ (accCnt : ℝ) / (2 : ℝ) ^ m := by
      unfold IsBoundedErrorYes at hyes
      have hr : (2 : ℝ) * (2 : ℝ) ^ m ≤ 3 * (accCnt : ℝ) := by exact_mod_cast hyes
      rw [div_le_div_iff₀ (by norm_num) h2m_pos]
      linarith
    have hgt_half : (1 / 2 : ℝ) < (seedCnt : ℝ) / (2 : ℝ) ^ sLen := by linarith [habs.1]
    rw [div_lt_div_iff₀ (by norm_num) h2s_pos] at hgt_half
    have hnat : (2 : ℝ) ^ sLen < 2 * (seedCnt : ℝ) := by linarith
    exact_mod_cast hnat
  · intro hno
    unfold derandWithTargetedPRG
    rw [decide_eq_false_iff_not, not_lt]
    have hno_r : (accCnt : ℝ) / (2 : ℝ) ^ m ≤ 1 / 3 := by
      unfold IsBoundedErrorNo at hno
      have hr : 3 * (accCnt : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hno
      rw [div_le_div_iff₀ h2m_pos (by norm_num)]
      linarith
    have hlt_half : (seedCnt : ℝ) / (2 : ℝ) ^ sLen < 1 / 2 := by linarith [habs.2]
    rw [div_lt_div_iff₀ h2s_pos (by norm_num)] at hlt_half
    have hnat : 2 * (seedCnt : ℝ) < (2 : ℝ) ^ sLen := by linarith
    exact_mod_cast le_of_lt hnat

/-- Family-level targeted PRG derandomization across an indexed family of bounded-error
algorithms. -/
theorem isTargetedPRG_derandomizes_promise_family {DistIdx : Type}
    (targetLen seedLen : ℕ → ℕ) (hm_pad : ∀ m : ℕ, m ≤ targetLen m)
    (algFam : DistIdx → (m : ℕ) → BitString m → BooleanFunction m)
    (G : (m : ℕ) → BitString (targetLen m) → Generator (BitString (seedLen m)) (BitString m))
    (htarg : IsTargetedPRG targetLen seedLen
      (fun δ m xPad r => algFam δ m (BitString.zeroExtend xPad) r) G) :
    ∀ δ : DistIdx, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ x : BitString m,
      (IsBoundedErrorYes m (algFam δ m x) → derandWithTargetedPRG (G m) (algFam δ m) x = true) ∧
      (IsBoundedErrorNo m (algFam δ m x) → derandWithTargetedPRG (G m) (algFam δ m) x = false) := by
  intro δ
  rcases htarg δ with ⟨m₀, hm₀⟩
  refine ⟨m₀, fun m hm x => ?_⟩
  exact targetedPRG_derandomizes_boundedError (hm_pad m) (G m) (algFam δ m) x
    (hm₀ m hm (BitString.zeroExtend x))

/-- **Sharpness witness for the `< 1 / 6` advantage threshold.** At `m = 3`, a generator with
advantage `≥ 1 / 3` causes seed-majority derandomization to wrongly accept a `(1 / 3)`-NO
instance. -/
theorem sharpness_large_adv_breaks_majority_derand :
    ∃ (G : BitString 3 → Generator (BitString 1) (BitString 3))
      (A : BitString 3 → BooleanFunction 3) (x : BitString 3),
      IsBoundedErrorNo 3 (A x) ∧
      (1 / 3 : ℝ) ≤ targetedPRGAdv G A x ∧
      derandWithTargetedPRG G A x = true := by
  let allOnes : BitString 3 := fun _ => true
  let G : BitString 3 → Generator (BitString 1) (BitString 3) := fun _ => ⟨fun _ => allOnes⟩
  let A : BitString 3 → BooleanFunction 3 := fun _ r => decide (r = allOnes)
  refine ⟨G, A, allOnes, ?_, ?_, ?_⟩
  · unfold IsBoundedErrorNo
    have hcard : #{r : BitString 3 | A allOnes r = true} = 1 := by
      simp [A, Finset.filter_eq']
    rw [hcard]
    norm_num
  · rw [targetedPRGAdv_eq]
    have hs : #{s : BitString 1 | A allOnes (G allOnes s) = true} = 2 := by
      simp [G, A, Finset.card_univ]
    have hm : #{y : BitString 3 | A allOnes y = true} = 1 := by
      simp [A, Finset.filter_eq']
    rw [hs, hm]
    norm_num
  · unfold derandWithTargetedPRG
    rw [decide_eq_true_eq]
    have hcard :
        #{s : BitString 1 | A allOnes (G (BitString.zeroExtend allOnes) s) = true} = 2 := by
      simp [G, A, Finset.card_univ]
    rw [hcard]
    norm_num

/-- **High-end uniform promise-`BPP` derandomization (`PromiseBPP → PromiseP`).** If a promise
problem `Q` is solved with bounded error by a polynomial-time verifier `V` with coin polynomial `p`,
and a polynomial-time targeted PRG `gen` with logarithmic seed length (`2 ^ seed x` polynomially
bounded) fools `V` within `< 1 / 6` on every instance in `Q.promise`, then `Q ∈ PromiseP enc`. -/
theorem mem_PromiseP_of_polyTime_targetedPRG {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} {p : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    (hQ : Q.SolvesWithBoundedError enc p V)
    {gen : α → List Bool → List Bool} {seed : α → ℕ}
    (hgen : ComputableInPolyTime (fun q : α × List Bool => gen q.1 q.2)
      (encPair enc encBits) encBits)
    (hseed : ComputableInPolyTime seed enc encUnary)
    (hbudget : PolyBounded (fun x => (enc x).length) fun x => 2 ^ seed x)
    (hfools : ∀ x ∈ Q.promise,
      |(#{z : BitString (seed x) | V (x, gen x (List.ofFn z)) = true} : ℝ) / 2 ^ seed x -
       acceptCount V x (p.eval (enc x).length) / 2 ^ p.eval (enc x).length| < 1 / 6) :
    Q ∈ PromiseP enc := by
  refine mem_PromiseP_iff.mpr ⟨seedDecider V gen seed,
    computableInPolyTime_seedDecider hV hgen hseed hbudget, ?_, ?_⟩
  · intro x hx
    exact seedDecider_eq_of_boundedError (b := true)
      (fun _ => boundedErrorAt_true_iff.mp ((hQ x).1 hx))
      (fun h => by cases h) gen seed (hfools x (Or.inl hx))
  · intro x hx
    exact seedDecider_eq_of_boundedError (b := false)
      (fun h => by cases h)
      (fun _ => boundedErrorAt_false_iff.mp ((hQ x).2 hx)) gen seed (hfools x (Or.inr hx))

/-- **High-end equality `PromiseBPP enc = PromiseP enc` from polynomial-time targeted PRGs.** If
every polynomial-time bounded-error verifier admits a polynomial-time targeted PRG with
logarithmic seed length fooling it within `< 1 / 6` on every instance, then
`PromiseBPP enc = PromiseP enc`. -/
theorem PromiseBPP_eq_PromiseP_of_targetedPRG_family {α : Type} (enc : α ↪ List Bool)
    (hPRG : ∀ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime V (encPair enc encBits) encBool →
      ∃ (gen : α → List Bool → List Bool) (seed : α → ℕ),
        ComputableInPolyTime (fun q : α × List Bool => gen q.1 q.2)
          (encPair enc encBits) encBits ∧
        ComputableInPolyTime seed enc encUnary ∧
        PolyBounded (fun x => (enc x).length) (fun x => 2 ^ seed x) ∧
        ∀ x : α,
          |(#{z : BitString (seed x) | V (x, gen x (List.ofFn z)) = true} : ℝ) / 2 ^ seed x -
           acceptCount V x (p.eval (enc x).length) / 2 ^ p.eval (enc x).length| < 1 / 6) :
    PromiseBPP enc = PromiseP enc := by
  refine Set.Subset.antisymm ?_ PromiseP_subset_PromiseBPP
  rintro Q ⟨p, V, hV, hQ⟩
  obtain ⟨gen, seed, hgen, hseed, hbudget, hfools⟩ := hPRG p V hV
  exact mem_PromiseP_of_polyTime_targetedPRG hV hQ hgen hseed hbudget fun x _ => hfools x

/-- **Low-end / general-seed uniform promise-`BPP` derandomization.** Given a bounded-error
polynomial-time verifier `(p, V)` for `Q` and a targeted PRG `gen` with polynomial-time unary
seed schedule `k` and a padded polynomial-time evaluator `gen'` on `(x, 2 ^ k(|x|))` that fools
`V` within `< 1 / 6` on `Q.promise`, `Q` belongs to `promiseClass (DTIME enc t)` for
`t n = 2 ^ (D * k n) * (n + 1) ^ D`. -/
theorem mem_promiseClass_DTIME_of_paddedPolyTime_targetedPRG {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} {p : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    (hQ : Q.SolvesWithBoundedError enc p V)
    {gen : α → List Bool → List Bool} {k : ℕ → ℕ}
    (gen' : α × ℕ → List Bool → List Bool)
    (hgen' : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => gen' q.1 q.2)
      (encPair (encPair enc encUnary) encBits) encBits)
    (hgen_eq : ∀ x z, z.length = k (enc x).length →
      gen' (x, 2 ^ k (enc x).length) z = gen x z)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hfools : ∀ x ∈ Q.promise,
      |(#{z : BitString (k (enc x).length) | V (x, gen x (List.ofFn z)) = true} : ℝ) /
          2 ^ k (enc x).length -
       acceptCount V x (p.eval (enc x).length) / 2 ^ p.eval (enc x).length| < 1 / 6) :
    ∃ D : ℕ, Q ∈ promiseClass (DTIME enc fun n => 2 ^ (D * k n) * (n + 1) ^ D) := by
  have hseed : ComputableInPolyTime (fun x => k (enc x).length) enc encUnary :=
    hk.comp (ComputableInPolyTime.encoding_length enc)
  obtain ⟨C, D, hO⟩ := exists_computableInO_seedDecider gen' hV hgen' hgen_eq hseed
  refine ⟨D, {x | seedDecider V gen (fun x => k (enc x).length) x = true}, ?_, ?_, ?_⟩
  · refine DTIME_mono_of_le_mul_add (C := C) (fun n => by rw [mul_assoc]; omega)
      (setOf_mem_DTIME_of_computableInO hO
        (t := fun n => C * 2 ^ (D * k n) * (n + 1) ^ D) fun _ => le_rfl)
  · intro x hx
    exact seedDecider_eq_of_boundedError (b := true)
      (fun _ => boundedErrorAt_true_iff.mp ((hQ x).1 hx))
      (fun h => by cases h) gen (fun x => k (enc x).length) (hfools x (Or.inl hx))
  · refine Set.disjoint_right.2 fun x hx htrue => ?_
    have hfalse := seedDecider_eq_of_boundedError (b := false)
      (fun h => by cases h)
      (fun _ => boundedErrorAt_false_iff.mp ((hQ x).2 hx))
      gen (fun x => k (enc x).length) (hfools x (Or.inr hx))
    rw [Set.mem_ofPred_eq, hfalse] at htrue
    cases htrue

/-- Low-end corollary: when the seed-enumeration time bound `n ↦ 2 ^ (D * k n) * (n + 1) ^ D`
lies in `SubexpTimeBounds` (e.g., whenever `n ↦ 2 ^ (D * k n)` is subexponential, by
`subexpTimeBounds_isNice`), `Q` lies in `promiseClass (DTIME enc t)` for some
`t ∈ SubexpTimeBounds`. -/
theorem mem_promiseSubexp_of_paddedPolyTime_targetedPRG {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} {p : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    (hQ : Q.SolvesWithBoundedError enc p V)
    {gen : α → List Bool → List Bool} {k : ℕ → ℕ}
    (gen' : α × ℕ → List Bool → List Bool)
    (hgen' : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => gen' q.1 q.2)
      (encPair (encPair enc encUnary) encBits) encBits)
    (hgen_eq : ∀ x z, z.length = k (enc x).length →
      gen' (x, 2 ^ k (enc x).length) z = gen x z)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hk_sub : ∀ D : ℕ, (fun n => 2 ^ (D * k n)) ∈ SubexpTimeBounds)
    (hfools : ∀ x ∈ Q.promise,
      |(#{z : BitString (k (enc x).length) | V (x, gen x (List.ofFn z)) = true} : ℝ) /
          2 ^ k (enc x).length -
       acceptCount V x (p.eval (enc x).length) / 2 ^ p.eval (enc x).length| < 1 / 6) :
    ∃ t ∈ SubexpTimeBounds, Q ∈ promiseClass (DTIME enc t) := by
  obtain ⟨D, hQ_dtime⟩ :=
    mem_promiseClass_DTIME_of_paddedPolyTime_targetedPRG hV hQ gen' hgen' hgen_eq hk hfools
  have ht_nice : (fun n => (n + 1) ^ D * 2 ^ (D * k n)) ∈ SubexpTimeBounds := by
    have h := subexpTimeBounds_isNice _ (hk_sub D) ((Polynomial.X + 1) ^ D) Polynomial.X
    simpa only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one] using h
  have ht_sub : (fun n => 2 ^ (D * k n) * (n + 1) ^ D) ∈ SubexpTimeBounds := by
    simpa only [Nat.mul_comm] using ht_nice
  exact ⟨_, ht_sub, hQ_dtime⟩

/-- End-to-end amplified multi-output function built by running `prefixSearchOutput` with the
reconstructive targeted PRG `reconstructiveNWGenerator ∘ fLow` derandomizing `prefixSim`. -/
@[expose] def amplifiedLeakageFunc
    {N r d a coinLen : ℕ → ℕ}
    (Enc : (m : ℕ) → BitString (N m) → BitString (2 ^ (r m)))
    (D : (m : ℕ) → Design (d m) (r m) (a m) m)
    (fLow : (m : ℕ) → BitString (N m) → BitString (N m))
    (prefixSim : (n : ℕ) → BitString n → (t : ℕ) → t < n → BitString t →
      BooleanFunction (coinLen n))
    (n : ℕ) (x : BitString n) : BitString n :=
  let m := coinLen n
  let Gm : BitString (N m) → Generator (BitString (d m)) (BitString m) :=
    fun x' => reconstructiveNWGenerator (Enc m) (D m) (fLow m x')
  let decOracle : (t : ℕ) → t < n → BitString t → Bool :=
    fun t ht pref =>
      derandWithTargetedPRG Gm (fun _ coins => prefixSim n x t ht pref coins)
        (BitString.zeroExtend x)
  prefixSearchOutput n decOracle

/-- **End-to-end leakage-resilience amplification.** Chaining
`localLeakageHard_implies_targetedPRG`, `targetedPRG_derandomizes_boundedError`, and
`derand_implies_almostAllLeakageResilientHard`, a multi-output function `fLow` that resists local
list-decoded Nisan–Wigderson reconstruction amplifies to an explicit almost-all-input
`(n - 3 * kLog n)`-leakage-resilient hard function `amplifiedLeakageFunc`. -/
theorem leakage_resilience_amplification
    {Idx : Type} (rL rA : Idx → ℕ → ℕ)
    (leakFam : (α : Idx) → (n : ℕ) → BitString n → BitString n → BitString (rL α n) → List Bool)
    (attFam : (α : Idx) → (n : ℕ) → BitString n → List Bool → BitString (rA α n) → BitString n)
    (M : ℕ → ℕ) (catEnum : (n : ℕ) → Fin (M n) → Idx)
    (hcat_cover : ∀ α : Idx, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ j : Fin (M n), catEnum n j = α)
    (kLog : ℕ → ℕ) (n_min : ℕ)
    (hk_ge : ∀ n : ℕ, n_min ≤ n → 3 ≤ kLog n ∧ 3 * kLog n ≤ n ∧ M n ≤ 2 ^ (kLog n))
    {N r d a L rDec coinLen : ℕ → ℕ}
    (hcoin_pos : ∀ n : ℕ, n_min ≤ n → 0 < coinLen n ∧ coinLen n ≤ N (coinLen n))
    (D : (m : ℕ) → Design (d m) (r m) (a m) m)
    (Enc : (m : ℕ) → BitString (N m) → BitString (2 ^ (r m)))
    (Dec : (m : ℕ) → BitString (2 ^ (r m)) → Fin (N m) → Fin (L m) → BitString (rDec m) → Bool)
    (δ : ℕ → ℝ) (hδ : ∀ m : ℕ, 0 < m → δ m ≤ (1 / 6 : ℝ) / (m : ℝ))
    (hecc : ∀ m : ℕ, 0 < m →
      IsLocallyListDecodableECC (N m) (2 ^ (r m)) (L m) (rDec m) (δ m) (Enc m) (Dec m))
    (fLow : (m : ℕ) → BitString (N m) → BitString (N m))
    (prefixSim : (n : ℕ) → BitString n → (t : ℕ) → t < n → BitString t →
      BooleanFunction (coinLen n))
    (hlow_hard : ∀ (n : ℕ), n_min ≤ n → ∀ (x : BitString n) (t : ℕ) (ht : t < n)
        (pref : BitString t)
        (adv : ReconstructiveAdvice (D (coinLen n)) (rDec (coinLen n)) (L (coinLen n))),
      let m := coinLen n
      let xPad : BitString (N m) := BitString.zeroExtend (BitString.zeroExtend (d' := m) x)
      ∃ i : Fin (N m),
        evalReconstructiveAdvice (Dec m) adv (prefixSim n x t ht pref) i ≠ fLow m xPad i)
    (hsim_gap : ∀ (n : ℕ), n_min ≤ n → ∀ (x : BitString n) (t : ℕ) (ht : t < n),
      let ℓHi := n - 3 * kLog n
      let NotBad : BooleanFunction n := fun rCand =>
        by classical exact decide (∀ j : Fin (M n),
          leakAttackSuccessProb ℓHi x rCand
            (leakFam (catEnum n j) n) (attFam (catEnum n j) n) ≤ 1 / 3)
      let pref := prefixSearchRun n
        (fun t' ht' p' =>
          derandWithTargetedPRG
            (fun x' => reconstructiveNWGenerator (Enc (coinLen n)) (D (coinLen n))
              (fLow (coinLen n) x'))
            (fun _ coins => prefixSim n x t' ht' p' coins) (BitString.zeroExtend x))
        t (Nat.le_of_lt ht)
      let dTrue := subcubeDensity n NotBad (Fin.snoc pref true)
      (((2 / 3 : ℝ) - (t : ℝ) * (1 / (3 * ((n : ℝ) + 1))) ≤ dTrue) →
        IsBoundedErrorYes (coinLen n) (prefixSim n x t ht pref)) ∧
      ((dTrue ≤ (2 / 3 : ℝ) - ((t + 1 : ℕ) : ℝ) * (1 / (3 * ((n : ℝ) + 1)))) →
        IsBoundedErrorNo (coinLen n) (prefixSim n x t ht pref))) :
    IsAlmostAllLeakageResilientHard rL rA leakFam attFam (fun n => n - 3 * kLog n)
      (amplifiedLeakageFunc Enc D fLow prefixSim) := by
  unfold amplifiedLeakageFunc
  refine derand_implies_almostAllLeakageResilientHard rL rA leakFam attFam M catEnum hcat_cover
    (fun n => n - 3 * kLog n) n_min ?_ _ ?_
  · intro n hn
    obtain ⟨hk3, hkn, hM⟩ := hk_ge n hn
    exact three_log_leakage_budget_bound hk3 hkn hM
  · intro n hn x t ht
    obtain ⟨hm_pos, hm_le_N⟩ := hcoin_pos n hn
    let m := coinLen n
    let Gm : BitString (N m) → Generator (BitString (d m)) (BitString m) :=
      fun x' => reconstructiveNWGenerator (Enc m) (D m) (fLow m x')
    let decOracle : (t' : ℕ) → t' < n → BitString t' → Bool :=
      fun t' ht' p' =>
        derandWithTargetedPRG Gm (fun _ coins => prefixSim n x t' ht' p' coins)
          (BitString.zeroExtend x)
    let pref := prefixSearchRun n decOracle t (Nat.le_of_lt ht)
    have hsec : targetedPRGAdv Gm
        (fun _xPad coins => prefixSim n x t ht pref coins)
        (BitString.zeroExtend (d' := N m) (BitString.zeroExtend (d' := m) x)) < 1 / 6 :=
      localLeakageHard_implies_targetedPRG hm_pos
        (hδ m hm_pos) (hecc m hm_pos) (fLow m)
        (fun _ coins => prefixSim n x t ht pref coins)
        (BitString.zeroExtend (d' := N m) (BitString.zeroExtend (d' := m) x))
        (hlow_hard n hn x t ht pref)
    obtain ⟨hder_yes, hder_no⟩ := targetedPRG_derandomizes_boundedError hm_le_N Gm
      (fun _ coins => prefixSim n x t ht pref coins) (BitString.zeroExtend x) hsec
    obtain ⟨hsim_yes, hsim_no⟩ := hsim_gap n hn x t ht
    exact ⟨fun hd => hder_yes (hsim_yes hd), fun hd => hder_no (hsim_no hd)⟩

/-! ### 7. Average-Case Leakage Hardness and Effective Derandomization -/

/-- Decidable fixed-length slice of a promise problem on `BitString n`. -/
structure PromiseSlice (n : ℕ) : Type where
  /-- Indicator of yes-instances. -/
  inYes : BooleanFunction n
  /-- Indicator of no-instances. -/
  inNo : BooleanFunction n

/-- Disjointness invariant `inYes ∩ inNo = ∅` of a valid promise slice. -/
@[expose] def IsValidPromiseSlice {n : ℕ} (PS : PromiseSlice n) : Prop :=
  ∀ x : BitString n, ¬(PS.inYes x = true ∧ PS.inNo x = true)

/-- Convert a valid `PromiseSlice n` to a `Cslib.Complexity.PromiseProblem (BitString n)`. -/
@[expose] def PromiseSlice.toPromiseProblem {n : ℕ} (PS : PromiseSlice n)
    (hvalid : IsValidPromiseSlice PS) : PromiseProblem (BitString n) where
  yes := {x | PS.inYes x = true}
  no := {x | PS.inNo x = true}
  disjoint := Set.disjoint_left.mpr fun x hy hn => hvalid x ⟨hy, hn⟩

/-- Promise symmetric difference `∇(P₁, P₂)` capturing instances where the yes- or no-sets of
`P₁` and `P₂` disagree. -/
@[expose] def inPromiseSymmDiff {n : ℕ} (P₁ P₂ : PromiseSlice n) (x : BitString n) : Bool :=
  (P₁.inYes x ^^ P₂.inYes x) || (P₁.inNo x ^^ P₂.inNo x)

/-- Promise symmetric difference is symmetric. -/
theorem inPromiseSymmDiff_symm {n : ℕ} (P₁ P₂ : PromiseSlice n) (x : BitString n) :
    inPromiseSymmDiff P₁ P₂ x = inPromiseSymmDiff P₂ P₁ x := by
  unfold inPromiseSymmDiff
  rw [Bool.xor_comm (P₁.inYes x), Bool.xor_comm (P₁.inNo x)]

/-- A promise slice has empty symmetric difference with itself. -/
@[simp] theorem inPromiseSymmDiff_self {n : ℕ} (PS : PromiseSlice n) (x : BitString n) :
    inPromiseSymmDiff PS PS x = false := by
  simp [inPromiseSymmDiff]

/-- Restrict a deterministic Boolean decider `dec` to the promise of `P₁`. -/
@[expose] def restrictDeciderToPromise {n : ℕ} (P₁ : PromiseSlice n) (dec : BooleanFunction n) :
    PromiseSlice n where
  inYes := fun x => (P₁.inYes x || P₁.inNo x) && dec x
  inNo := fun x => (P₁.inYes x || P₁.inNo x) && !dec x

/-- Restricting a decider to a promise always produces a valid promise slice. -/
theorem restrictDeciderToPromise_valid {n : ℕ} (P₁ : PromiseSlice n) (dec : BooleanFunction n) :
    IsValidPromiseSlice (restrictDeciderToPromise P₁ dec) := by
  intro x
  cases hd : dec x <;> simp [restrictDeciderToPromise, hd]

/-- Exact characterization of the symmetric difference with a promise-restricted decider: an
instance lies in `∇(P₁, restrictDeciderToPromise P₁ dec)` iff it is a promise instance on which
`dec` errs. -/
theorem inPromiseSymmDiff_restrict_iff {n : ℕ} {P₁ : PromiseSlice n}
    (hvalid : IsValidPromiseSlice P₁) (dec : BooleanFunction n) (x : BitString n) :
    inPromiseSymmDiff P₁ (restrictDeciderToPromise P₁ dec) x = true ↔
      (P₁.inYes x = true ∧ dec x = false) ∨ (P₁.inNo x = true ∧ dec x = true) := by
  have hdisj := hvalid x
  unfold inPromiseSymmDiff restrictDeciderToPromise
  cases hy : P₁.inYes x <;> cases hn : P₁.inNo x <;> cases hd : dec x <;> simp_all

/-- Probability mass under `Dn : PMF (BitString n)` of inputs `x` on which `(leak, A)` recovers
`f x` with probability at least `1 / 3`. -/
@[expose] noncomputable def avgLeakBreakMass {n rL rA : ℕ} (ℓ : ℕ) (Dn : PMF (BitString n))
    (f : BitString n → BitString n)
    (leak : BitString n → BitString n → BitString rL → List Bool)
    (A : BitString n → List Bool → BitString rA → BitString n) : ℝ :=
  pmfExpect Dn (fun x => by classical exact decide ((1 / 3 : ℝ) ≤
    leakAttackSuccessProb ℓ x (f x) leak A))

/-- `α`-average-case `ℓ`-leakage-resilient hardness of `f` on input distribution `Dn`. -/
@[expose] def IsAlphaAvgLeakageHard {n rL rA : ℕ} (ℓ : ℕ) (α : ℝ) (Dn : PMF (BitString n))
    (f : BitString n → BitString n)
    (leak : BitString n → BitString n → BitString rL → List Bool)
    (A : BitString n → List Bool → BitString rA → BitString n) : Prop :=
  avgLeakBreakMass ℓ Dn f leak A ≤ 1 - α

/-- Effective containment at error `errBound`: the refuter distribution `Fn` hits
`∇(P₁, P₂)` with probability at most `errBound`. -/
@[expose] def IsEffectiveContainedAt {n : ℕ} (P₁ P₂ : PromiseSlice n)
    (Fn : PMF (BitString n)) (errBound : ℝ) : Prop :=
  pmfExpect Fn (inPromiseSymmDiff P₁ P₂) ≤ errBound

/-- Planted-zero modification of `f`: outputs `0^n` on `0^n`, and agrees with `f` elsewhere. -/
@[expose] def plantZeroFunc {n : ℕ} (f : BitString n → BitString n) (x : BitString n) :
    BitString n :=
  if x = (fun _ => false) then (fun _ => false) else f x

/-- **Separation between average-case and almost-all-input leakage hardness.**
1. `plantZeroFunc f` always fails almost-all-input hardness on `0^n` with probability `1` even at
   `0` bits of leakage;
2. Yet on every input distribution `Dn` with `PMF.minEntropy Dn ≥ k`, `plantZeroFunc f` increases
   `avgLeakBreakMass` by at most `2 ^ (-k)`. -/
theorem plantedZero_avg_vs_almostAll_separation {n rL rA : ℕ} (ℓ : ℕ)
    (f : BitString n → BitString n) :
    (leakAttackSuccessProb 0 (fun _ : Fin n => false)
        (plantZeroFunc f (fun _ : Fin n => false))
        (fun _ _ (_ : BitString 0) => [])
        (fun _ _ (_ : BitString 0) => fun _ => false) = 1) ∧
    (∀ {Dn : PMF (BitString n)} {k : ℝ}, k ≤ PMF.minEntropy Dn →
      ∀ (leak : BitString n → BitString n → BitString rL → List Bool)
        (A : BitString n → List Bool → BitString rA → BitString n),
        avgLeakBreakMass ℓ Dn (plantZeroFunc f) leak A ≤
          avgLeakBreakMass ℓ Dn f leak A + (2 : ℝ) ^ (-k)) := by
  classical
  refine ⟨?_, ?_⟩
  · have hz : plantZeroFunc f (fun _ : Fin n => false) = (fun _ : Fin n => false) := by
      simp [plantZeroFunc]
    rw [hz]
    unfold leakAttackSuccessProb attackerFixedLeakProb
    simp
  · intro Dn k hD leak A
    have hmass := (PMF.le_minEntropy_iff Dn).mp hD
    unfold avgLeakBreakMass pmfExpect
    let z0 : BitString n := fun _ => false
    have hpt : ∀ x : BitString n,
        (Dn x).toReal *
          (if decide ((1 / 3 : ℝ) ≤ leakAttackSuccessProb ℓ x (plantZeroFunc f x) leak A)
           then (1 : ℝ) else 0) ≤
        (Dn x).toReal *
          (if decide ((1 / 3 : ℝ) ≤ leakAttackSuccessProb ℓ x (f x) leak A)
           then (1 : ℝ) else 0) +
        (if x = z0 then (Dn z0).toReal else 0) := by
      intro x
      by_cases hx : x = z0
      · subst hx
        have hnonneg : 0 ≤ (Dn z0).toReal *
            (if decide ((1 / 3 : ℝ) ≤ leakAttackSuccessProb ℓ z0 (f z0) leak A)
             then (1 : ℝ) else 0) :=
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
        have hle1 : (Dn z0).toReal *
            (if decide ((1 / 3 : ℝ) ≤ leakAttackSuccessProb ℓ z0 (plantZeroFunc f z0) leak A)
             then (1 : ℝ) else 0) ≤ (Dn z0).toReal := by
          split_ifs
          · linarith
          · simp
        simp only [↓reduceIte]
        linarith
      · have hpf : plantZeroFunc f x = f x := ite_eq_right hx
        rw [hpf, ite_eq_right hx, add_zero]
    calc
      (∑ x : BitString n, (Dn x).toReal *
          (if decide ((1 / 3 : ℝ) ≤ leakAttackSuccessProb ℓ x (plantZeroFunc f x) leak A)
           then (1 : ℝ) else 0))
        ≤ ∑ x : BitString n,
            ((Dn x).toReal * (if decide ((1 / 3 : ℝ) ≤ leakAttackSuccessProb ℓ x (f x) leak A)
              then (1 : ℝ) else 0) + (if x = z0 then (Dn z0).toReal else 0)) :=
            Finset.sum_le_sum fun x _ => hpt x
      _ = (∑ x : BitString n, (Dn x).toReal *
            (if decide ((1 / 3 : ℝ) ≤ leakAttackSuccessProb ℓ x (f x) leak A)
             then (1 : ℝ) else 0)) + (Dn z0).toReal := by
            rw [Finset.sum_add_distrib]
            simp
      _ ≤ (∑ x : BitString n, (Dn x).toReal *
            (if decide ((1 / 3 : ℝ) ≤ leakAttackSuccessProb ℓ x (f x) leak A)
             then (1 : ℝ) else 0)) + (2 : ℝ) ^ (-k) :=
            add_le_add_right (hmass z0) _

/-- Planting `0^n → 0^n` preserves average-case leakage hardness on high min-entropy sources up to
`2 ^ (-k)`. -/
theorem plantedZero_preserves_avgLeakageHard {n rL rA : ℕ} (ℓ : ℕ) {α k : ℝ}
    {Dn : PMF (BitString n)} (hD : k ≤ PMF.minEntropy Dn)
    (f : BitString n → BitString n)
    (leak : BitString n → BitString n → BitString rL → List Bool)
    (A : BitString n → List Bool → BitString rA → BitString n)
    (havg : IsAlphaAvgLeakageHard ℓ α Dn f leak A) :
    IsAlphaAvgLeakageHard ℓ (α - (2 : ℝ) ^ (-k)) Dn (plantZeroFunc f) leak A := by
  unfold IsAlphaAvgLeakageHard at havg ⊢
  have hsep := (plantedZero_avg_vs_almostAll_separation ℓ f).2 hD leak A
  linarith

open Classical in
/-- **Effective derandomization implies average-case leakage-resilient hardness.** Under the
budget `18 * M * 2 ^ (ℓ + 1) ≤ 2 ^ n`, the uniform query-index refuter `(x ~ Sn, t ~ Unif(Fin n))`
hits a mistaken prefix-oracle query with probability at least `(1 / n)` times the strict break
mass of any catalog pair `(leakCat j₀, attCat j₀)` on `Sn`. -/
theorem effective_derand_implies_avg_leakage_hard
    {n M : ℕ} (hn : 1 ≤ n) {rL rA : Fin M → ℕ} {ℓ : ℕ}
    (leakCat : (j : Fin M) → BitString n → BitString n → BitString (rL j) → List Bool)
    (attCat : (j : Fin M) → BitString n → List Bool → BitString (rA j) → BitString n)
    (hbudget : 18 * M * 2 ^ (ℓ + 1) ≤ 2 ^ n)
    (Sn : PMF (BitString n))
    (effOracle : BitString n → (t : ℕ) → t < n → BitString t → Bool)
    (j₀ : Fin M) :
    let NotBad (x : BitString n) : BooleanFunction n := fun r =>
      decide (∀ j : Fin M, leakAttackSuccessProb ℓ x r (leakCat j) (attCat j) ≤ 1 / 3)
    let fEff (x : BitString n) : BitString n := prefixSearchOutput n (effOracle x)
    let strictBreakMass : ℝ :=
      pmfExpect Sn (fun x =>
        decide (1 / 3 < leakAttackSuccessProb ℓ x (fEff x) (leakCat j₀) (attCat j₀)))
    let refuterHitProb : ℝ :=
      (1 / (n : ℝ)) * ∑ x : BitString n, (Sn x).toReal *
        ∑ t : Fin n,
          if ¬ PrefixOracleStepValid (NotBad x) (1 / (3 * ((n : ℝ) + 1)))
            (effOracle x) t.val t.isLt
          then (1 : ℝ) else 0
    (1 / (n : ℝ)) * strictBreakMass ≤ refuterHitProb := by
  intro NotBad fEff strictBreakMass refuterHitProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold strictBreakMass pmfExpect
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  dsimp only
  by_cases hbrk : 1 / 3 < leakAttackSuccessProb ℓ x (fEff x) (leakCat j₀) (attCat j₀)
  · simp_rw [decide_eq_true hbrk]
    have hfail : NotBad x (fEff x) = false := by
      simp only [NotBad, decide_eq_false_iff_not, not_forall]
      exact ⟨j₀, by linarith⟩
    have hyes_sub : searchYesWitnesses ℓ x leakCat attCat ⊆
        Finset.univ.filter (fun r : BitString n => NotBad x r = true) := by
      intro r hr
      simp only [searchYesWitnesses, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [NotBad, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      intro j; linarith [hr j]
    have hyes_dens := (searchYesWitnesses_density x leakCat attCat hbudget).1
    have hroot : 2 * 2 ^ n ≤
        3 * (Finset.univ.filter fun r : BitString n => NotBad x r = true).card :=
      le_trans hyes_dens (Nat.mul_le_mul_left 3 (Finset.card_le_card hyes_sub))
    have hδ_pos : (0 : ℝ) < 1 / (3 * ((n : ℝ) + 1)) := by positivity
    have hδ_small : (n : ℝ) * (1 / (3 * ((n : ℝ) + 1))) < 2 / 3 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    obtain ⟨t₀, ht₀_err⟩ :=
      prefixSearch_failure_localizes_query_error (NotBad x) hδ_pos hδ_small hroot (effOracle x)
        hfail
    calc
      (1 : ℝ) = if ¬ PrefixOracleStepValid (NotBad x) (1 / (3 * ((n : ℝ) + 1)))
                  (effOracle x) t₀.val t₀.isLt then (1 : ℝ) else 0 := (ite_eq_left ht₀_err).symm
      _ ≤ ∑ t : Fin n,
            if ¬ PrefixOracleStepValid (NotBad x) (1 / (3 * ((n : ℝ) + 1)))
              (effOracle x) t.val t.isLt then (1 : ℝ) else 0 :=
            Finset.single_le_sum
              (f := fun t : Fin n =>
                if ¬ PrefixOracleStepValid (NotBad x) (1 / (3 * ((n : ℝ) + 1)))
                  (effOracle x) t.val t.isLt then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ t₀)
  · simp_rw [decide_eq_false hbrk, ite_eq_right Bool.false_ne_true]
    exact Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num

/-- `α`-average-case `< 1 / 6`-security of a targeted PRG `G` on target distribution `Dt`. -/
@[expose] def IsAvgTargetedPRGAt {tLen sLen m : ℕ} (α : ℝ) (Dt : PMF (BitString tLen))
    (G : BitString tLen → Generator (BitString sLen) (BitString m))
    (DAtt : BitString tLen → BooleanFunction m) : Prop :=
  pmfExpect Dt (fun xPad => by classical exact decide ((1 / 6 : ℝ) ≤
    targetedPRGAdv G DAtt xPad)) ≤ 1 - α

/-- **Average-case targeted PRGs yield effective derandomization.** If `G` is
`(1 - errBound)`-average-case secure on the zero-extended pushforward distribution
`Fm.map BitString.zeroExtend`, then `derandWithTargetedPRG G A` restricted to `P₁`'s promise is
`errBound`-effectively contained in `P₁`. -/
theorem avg_targetedPRG_implies_effective_derand {m tLen sLen : ℕ} (hm : m ≤ tLen)
    {P₁ : PromiseSlice m} (hvalid : IsValidPromiseSlice P₁)
    (A : BitString m → BooleanFunction m)
    (hA_yes : ∀ x : BitString m, P₁.inYes x = true → IsBoundedErrorYes m (A x))
    (hA_no : ∀ x : BitString m, P₁.inNo x = true → IsBoundedErrorNo m (A x))
    (G : BitString tLen → Generator (BitString sLen) (BitString m))
    (Fm : PMF (BitString m)) {errBound : ℝ}
    (havg_prg : IsAvgTargetedPRGAt (1 - errBound)
      (Fm.map (BitString.zeroExtend (d := m) (d' := tLen))) G
      (fun xPad r => A (BitString.zeroExtend xPad) r)) :
    IsEffectiveContainedAt P₁ (restrictDeciderToPromise P₁ (derandWithTargetedPRG G A))
      Fm errBound := by
  classical
  unfold IsAvgTargetedPRGAt at havg_prg
  rw [pmfExpect_map] at havg_prg
  unfold IsEffectiveContainedAt
  have hle :
      pmfExpect Fm
        (inPromiseSymmDiff P₁ (restrictDeciderToPromise P₁ (derandWithTargetedPRG G A))) ≤
      pmfExpect Fm (fun x =>
        decide ((1 / 6 : ℝ) ≤ targetedPRGAdv G (fun xPad r => A (BitString.zeroExtend xPad) r)
          (BitString.zeroExtend x))) := by
    unfold pmfExpect
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    dsimp only
    by_cases hmist :
        inPromiseSymmDiff P₁ (restrictDeciderToPromise P₁ (derandWithTargetedPRG G A)) x = true
    · rw [ite_eq_left hmist]
      have hsec_fail : (1 / 6 : ℝ) ≤
          targetedPRGAdv G (fun xPad r => A (BitString.zeroExtend xPad) r)
            (BitString.zeroExtend x) := by
        by_contra hlt
        push Not at hlt
        obtain ⟨hyes_ok, hno_ok⟩ := targetedPRG_derandomizes_boundedError hm G A x hlt
        rcases (inPromiseSymmDiff_restrict_iff hvalid (derandWithTargetedPRG G A) x).mp hmist with
          ⟨hy, hdec_f⟩ | ⟨hn, hdec_t⟩
        · have ht := hyes_ok (hA_yes x hy)
          rw [ht] at hdec_f; cases hdec_f
        · have hf := hno_ok (hA_no x hn)
          rw [hf] at hdec_t; cases hdec_t
      simp_rw [decide_eq_true hsec_fail]
      simp
    · rw [ite_eq_right hmist]
      split_ifs <;> norm_num
  linarith

/-- **Average-case local leakage hardness yields an average-case targeted PRG.** Because
list-decoded Nisan–Wigderson reconstruction acts pointwise on each target `x`, the insecure target
mass under any distribution `Dn` is bounded by the mass of inputs `x` on which some compact advice
reconstructs `f x`. -/
theorem avg_leakage_hard_implies_avg_targetedPRG
    {n r d a m L rDec : ℕ} (hm : 0 < m)
    {D : Design d r a m}
    {Enc : BitString n → BitString (2 ^ r)}
    {Dec : BitString (2 ^ r) → Fin n → Fin L → BitString rDec → Bool}
    {δ : ℝ} (hδ : δ ≤ (1 / 6 : ℝ) / (m : ℝ))
    (hecc : IsLocallyListDecodableECC n (2 ^ r) L rDec δ Enc Dec)
    (f : BitString n → BitString n)
    (DAtt : BitString n → BooleanFunction m)
    (Dn : PMF (BitString n)) {α : ℝ}
    (havg_hard : pmfExpect Dn (fun x =>
      by classical exact decide (∃ adv : ReconstructiveAdvice D rDec L,
        ∀ i : Fin n, evalReconstructiveAdvice Dec adv (DAtt x) i = f x i)) ≤ 1 - α) :
    IsAvgTargetedPRGAt α Dn (fun x => reconstructiveNWGenerator Enc D (f x)) DAtt := by
  classical
  unfold IsAvgTargetedPRGAt
  refine le_trans ?_ havg_hard
  unfold pmfExpect
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  dsimp only
  by_cases hge : (1 / 6 : ℝ) ≤
      targetedPRGAdv (fun x' => reconstructiveNWGenerator Enc D (f x')) DAtt x
  · simp_rw [decide_eq_true hge]
    have hex_adv : ∃ adv : ReconstructiveAdvice D rDec L,
        ∀ i : Fin n, evalReconstructiveAdvice Dec adv (DAtt x) i = f x i := by
      by_contra hnone
      push Not at hnone
      have hlt := localLeakageHard_implies_targetedPRG hm hδ hecc f DAtt x hnone
      linarith
    simp_rw [decide_eq_true hex_adv]
    exact le_rfl
  · simp_rw [decide_eq_false hge, ite_eq_right Bool.false_ne_true]
    split_ifs <;> norm_num

/-- **Refuter runtime closure.** If the sampler time `tS` and query count `qQueries` are
polynomial, then the query-guessing refuter time `n ↦ tS n + qQueries n * tOracle n` stays in
`PolyTimeBounds` (high-end) when `tOracle ∈ PolyTimeBounds`, and in `SubexpTimeBounds` (low-end)
when `tOracle ∈ SubexpTimeBounds`. -/
theorem refuter_runtime_closure {tS qQueries tOracle : ℕ → ℕ}
    (hS : tS ∈ PolyTimeBounds) (hq : qQueries ∈ PolyTimeBounds) :
    (tOracle ∈ PolyTimeBounds → (fun n => tS n + qQueries n * tOracle n) ∈ PolyTimeBounds) ∧
    (tOracle ∈ SubexpTimeBounds → (fun n => tS n + qQueries n * tOracle n) ∈ SubexpTimeBounds) := by
  rcases hS with ⟨pS, hpS⟩
  rcases hq with ⟨pq, hpq⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨po, hpo⟩
    refine ⟨pS + pq * po, fun n => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul]
    exact Nat.add_le_add (hpS n) (Nat.mul_le_mul (hpq n) (hpo n))
  · intro ho k hk
    have hS_sub := polyTimeBounds_subset_subexpTimeBounds ⟨pS, hpS⟩ (2 * k) (by omega)
    have hqo_sub := subexpTimeBounds_isNice tOracle ho pq Polynomial.X (2 * k) (by omega)
    rcases hS_sub with ⟨CS, hCS, hS_r⟩
    rcases hqo_sub with ⟨Cqo, _, hqo_r⟩
    let CTot := (CS + Cqo) * 2 ^ (2 * 2 ^ k)
    refine ⟨CTot, Nat.mul_pos (by omega) (by positivity), fun n => ?_⟩
    obtain ⟨r₁, hr₁, hb₁⟩ := hS_r n
    obtain ⟨r₂, hr₂, hb₂⟩ := hqo_r n
    simp only [Polynomial.eval_X] at hb₂
    have hb₂' : qQueries n * tOracle n ≤ Cqo * 2 ^ r₂ :=
      le_trans (Nat.mul_le_mul_right _ (hpq n)) hb₂
    let rm := max r₁ r₂
    have hrm_2k : rm ^ (2 * k) ≤ n + 1 := by
      dsimp [rm]
      rcases max_choice r₁ r₂ with hmax | hmax <;> rw [hmax]
      · exact hr₁
      · exact hr₂
    by_cases hsmall : rm < 2 ^ k
    · refine ⟨0, by rw [zero_pow (by omega)]; omega, ?_⟩
      have hr1_lt : r₁ ≤ 2 * 2 ^ k := by have := le_max_left r₁ r₂; omega
      have hr2_lt : r₂ ≤ 2 * 2 ^ k := by have := le_max_right r₁ r₂; omega
      have hp1 : 2 ^ r₁ ≤ 2 ^ (2 * 2 ^ k) := Nat.pow_le_pow_right (by omega) hr1_lt
      have hp2 : 2 ^ r₂ ≤ 2 ^ (2 * 2 ^ k) := Nat.pow_le_pow_right (by omega) hr2_lt
      simp only [pow_zero, mul_one, CTot]
      calc
        tS n + qQueries n * tOracle n
          ≤ CS * 2 ^ r₁ + Cqo * 2 ^ r₂ := Nat.add_le_add hb₁ hb₂'
        _ ≤ CS * 2 ^ (2 * 2 ^ k) + Cqo * 2 ^ (2 * 2 ^ k) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hp1) (Nat.mul_le_mul_left _ hp2)
        _ = (CS + Cqo) * 2 ^ (2 * 2 ^ k) := by ring
    · push Not at hsmall
      have hrm1 : 1 ≤ rm := lt_of_lt_of_le (by positivity : 0 < 2 ^ k) hsmall
      refine ⟨rm, le_trans (Nat.pow_le_pow_right hrm1 (by omega : k ≤ 2 * k)) hrm_2k, ?_⟩
      have hp1 : 2 ^ r₁ ≤ 2 ^ rm := Nat.pow_le_pow_right (by omega) (le_max_left r₁ r₂)
      have hp2 : 2 ^ r₂ ≤ 2 ^ rm := Nat.pow_le_pow_right (by omega) (le_max_right r₁ r₂)
      calc
        tS n + qQueries n * tOracle n
          ≤ CS * 2 ^ rm + Cqo * 2 ^ rm :=
            Nat.add_le_add (le_trans hb₁ (Nat.mul_le_mul_left _ hp1))
              (le_trans hb₂' (Nat.mul_le_mul_left _ hp2))
        _ = (CS + Cqo) * 1 * 2 ^ rm := by ring
        _ ≤ CTot * 2 ^ rm :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.one_le_two_pow)

/-! ### 8. Nondeterministic Derandomization of Promise-MA via Hard Relations -/

/-- Almost-all-input `ℓ`-leakage-resilient hard length-preserving relation family: every input `x`
admits at least one valid witness `y`, and every indexed `(leakFam α, attFam α)` succeeds with
probability at most `1 / 3` on all sufficiently large valid pairs `(x, y)`. -/
@[expose] def IsLeakageResilientHardRelation {Idx : Type} (rL rA : Idx → ℕ → ℕ)
    (leakFam : (α : Idx) → (n : ℕ) → BitString n → BitString n → BitString (rL α n) → List Bool)
    (attFam : (α : Idx) → (n : ℕ) → BitString n → List Bool → BitString (rA α n) → BitString n)
    (ℓ : ℕ → ℕ) (R : (n : ℕ) → BitString n → BitString n → Prop) : Prop :=
  (∀ (n : ℕ) (x : BitString n), ∃ y : BitString n, R n x y) ∧
  (∀ α : Idx, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x y : BitString n,
    R n x y → leakAttackSuccessProb (ℓ n) x y (leakFam α n) (attFam α n) ≤ 1 / 3)

/-- The graph of any almost-all-input leakage-resilient hard function is a leakage-resilient hard
relation. -/
theorem funcGraph_isLeakageResilientHardRelation
    {Idx : Type} (rL rA : Idx → ℕ → ℕ)
    (leakFam : (α : Idx) → (n : ℕ) → BitString n → BitString n → BitString (rL α n) → List Bool)
    (attFam : (α : Idx) → (n : ℕ) → BitString n → List Bool → BitString (rA α n) → BitString n)
    (ℓ : ℕ → ℕ) (f : (n : ℕ) → BitString n → BitString n)
    (hf : IsAlmostAllLeakageResilientHard rL rA leakFam attFam ℓ f) :
    IsLeakageResilientHardRelation rL rA leakFam attFam ℓ (fun n x y => y = f n x) := by
  refine ⟨fun n x => ⟨f n x, rfl⟩, fun α => ?_⟩
  rcases hf α with ⟨n₀, hn₀⟩
  refine ⟨n₀, fun n hn x y hy => ?_⟩
  subst hy
  exact hn₀ n hn x

/-- **Promise-`MA` derandomization yields a leakage-resilient hard relation directly.** Any
relation `L` separating the `searchYesWitnesses` set from catalog-breakable pairs on `n ≥ n_min`
yields an almost-all-input `(n - 3 * kLog n)`-leakage-resilient hard relation without needing
search-to-decision. -/
theorem prMA_derand_implies_leakageHardRelation
    {Idx : Type} (rL rA : Idx → ℕ → ℕ)
    (leakFam : (α : Idx) → (n : ℕ) → BitString n → BitString n → BitString (rL α n) → List Bool)
    (attFam : (α : Idx) → (n : ℕ) → BitString n → List Bool → BitString (rA α n) → BitString n)
    (M : ℕ → ℕ) (catEnum : (n : ℕ) → Fin (M n) → Idx)
    (hcat_cover : ∀ α : Idx, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ j : Fin (M n), catEnum n j = α)
    (kLog : ℕ → ℕ) (n_min : ℕ)
    (hk_ge : ∀ n : ℕ, n_min ≤ n → 3 ≤ kLog n ∧ 3 * kLog n ≤ n ∧ M n ≤ 2 ^ (kLog n))
    (L : (n : ℕ) → BitString n → BitString n → Bool)
    (hL_yes : ∀ (n : ℕ), n_min ≤ n → ∀ x y : BitString n,
      y ∈ searchYesWitnesses (n - 3 * kLog n) x
        (fun j => leakFam (catEnum n j) n) (fun j => attFam (catEnum n j) n) →
      L n x y = true)
    (hL_no : ∀ (n : ℕ), n_min ≤ n → ∀ x y : BitString n,
      L n x y = true → ∀ j : Fin (M n),
        leakAttackSuccessProb (n - 3 * kLog n) x y
          (leakFam (catEnum n j) n) (attFam (catEnum n j) n) ≤ 1 / 3) :
    IsLeakageResilientHardRelation rL rA leakFam attFam (fun n => n - 3 * kLog n)
      (fun n x y => if n_min ≤ n then L n x y = true else y = x) := by
  refine ⟨fun n x => ?_, fun α => ?_⟩
  · dsimp only
    by_cases hn : n_min ≤ n
    · simp_rw [ite_eq_left hn]
      obtain ⟨hk3, hkn, hM⟩ := hk_ge n hn
      have hbud := three_log_leakage_budget_bound hk3 hkn hM
      obtain ⟨y₀, hy₀⟩ := (searchYesWitnesses_density x
        (fun j => leakFam (catEnum n j) n) (fun j => attFam (catEnum n j) n) hbud).2
      exact ⟨y₀, hL_yes n hn x y₀ hy₀⟩
    · simp_rw [ite_eq_right hn]
      exact ⟨x, rfl⟩
  · rcases hcat_cover α with ⟨n₁, hn₁⟩
    refine ⟨max n_min n₁, fun n hn x y hR => ?_⟩
    have hn_min : n_min ≤ n := le_trans (le_max_left _ _) hn
    have hn_cat : n₁ ≤ n := le_trans (le_max_right _ _) hn
    dsimp only at hR ⊢
    rw [ite_eq_left hn_min] at hR
    rcases hn₁ n hn_cat with ⟨jα, hjα⟩
    have hle := hL_no n hn_min x y hR jα
    rwa [hjα] at hle

/-- Zero-pad an instance-witness pair `(x, w)` of `n`-bit strings into a `tLen`-bit target. -/
@[expose] def padPairTarget {n : ℕ} (tLen : ℕ) (x w : BitString n) : BitString tLen :=
  fun i =>
    if h1 : i.val < n then x ⟨i.val, h1⟩
    else if h2 : i.val < 2 * n then w ⟨i.val - n, by omega⟩
    else false

/-- Extract the left `n`-bit component of a padded target pair. -/
@[expose] def unpadPairLeft {tLen : ℕ} (n : ℕ) (z : BitString tLen) : BitString n :=
  BitString.zeroExtend (d' := n) z

/-- Extract the right `n`-bit component of a padded target pair. -/
@[expose] def unpadPairRight {tLen : ℕ} (n : ℕ) (z : BitString tLen) : BitString n :=
  fun i => if hi : n + i.val < tLen then z ⟨n + i.val, hi⟩ else false

/-- Unpadding recovers both components of `padPairTarget` whenever `2 * n ≤ tLen`. -/
@[simp] theorem unpadPair_padPairTarget {n tLen : ℕ} (ht : 2 * n ≤ tLen) (x w : BitString n) :
    unpadPairLeft n (padPairTarget tLen x w) = x ∧
    unpadPairRight n (padPairTarget tLen x w) = w := by
  refine ⟨?_, ?_⟩
  · funext i
    have hi : i.val < tLen := by omega
    simp [unpadPairLeft, BitString.zeroExtend, padPairTarget, hi, i.isLt]
  · funext i
    have hi2 : n + i.val < 2 * n := by omega
    have hi_t : n + i.val < tLen := by omega
    have hnlt : ¬(n + i.val < n) := by omega
    unfold unpadPairRight padPairTarget
    rw [dite_eq_left hi_t]
    dsimp only
    rw [dite_eq_right hnlt, dite_eq_left hi2]
    congr 1
    apply Fin.ext; simp

/-- **Leakage-resilient hard relations yield targeted nondeterministic PRGs.** For any complete
witness verifier `V_N`, if a valid witness `w_N` resists local list-decoded Nisan–Wigderson
reconstruction from `A x`, then `reconstructiveNWGenerator Enc D w_N` fools `A x` within advantage
`< 1 / 6`. -/
theorem hardRelation_implies_targetedNPRG
    {n r d a m L rDec : ℕ} (hm : 0 < m)
    {D : Design d r a m}
    {Enc : BitString n → BitString (2 ^ r)}
    {Dec : BitString (2 ^ r) → Fin n → Fin L → BitString rDec → Bool}
    {δ : ℝ} (hδ : δ ≤ (1 / 6 : ℝ) / (m : ℝ))
    (hecc : IsLocallyListDecodableECC n (2 ^ r) L rDec δ Enc Dec)
    (VN : BitString n → BitString n → Bool)
    (hnonempty : ∀ x : BitString n, ∃ wN : BitString n, VN x wN = true)
    (A : BitString n → BooleanFunction m) :
    (∀ x : BitString n, ∃ wN : BitString n, VN x wN = true) ∧
    (∀ x wN : BitString n, VN x wN = true →
      (∀ adv : ReconstructiveAdvice D rDec L,
        ∃ i : Fin n, evalReconstructiveAdvice Dec adv (A x) i ≠ wN i) →
      targetedPRGAdv (fun _ => reconstructiveNWGenerator Enc D wN) A x < 1 / 6) := by
  refine ⟨hnonempty, fun x wN _ hno_adv => ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨adv, _, hadv_ok⟩ :=
    reconstructiveNWGenerator_reconstruct hm hδ hecc wN (A x) hge
  obtain ⟨i, hi_ne⟩ := hno_adv adv
  exact hi_ne (hadv_ok i)

/-- Nondeterministic promise-`MA` derandomizer: the prover supplies both the original witness `w`
and a targeted `NPRG` witness `wN`; the deterministic verifier checks `VN (padPairTarget x w) wN`
and strict seed-majority acceptance of `VMA x w`. -/
@[expose] def derandPrMAWithNPRG {n tLen sLen rCoins : ℕ}
    (VN : BitString tLen → BitString tLen → Bool)
    (GN : BitString tLen → BitString tLen → Generator (BitString sLen) (BitString rCoins))
    (VMA : BitString n → BitString n → BooleanFunction rCoins)
    (x : BitString n) : Prop :=
  ∃ (w : BitString n) (wN : BitString tLen),
    VN (padPairTarget tLen x w) wN = true ∧
    2 ^ sLen < 2 * #{s : BitString sLen |
      VMA x w (GN (padPairTarget tLen x w) wN s) = true}

/-- **Targeted nondeterministic PRGs derandomize promise-`MA`.** Whenever `2 * n ≤ tLen` and
`(VN, GN)` is complete and `< 1 / 6`-secure on all valid `(xPad, wN)` against the unpadded
Merlin–Arthur verifier, `derandPrMAWithNPRG` preserves both YES completeness and NO soundness. -/
theorem targetedNPRG_derandomizes_prMA {n tLen sLen rCoins : ℕ} (ht : 2 * n ≤ tLen)
    (VN : BitString tLen → BitString tLen → Bool)
    (GN : BitString tLen → BitString tLen → Generator (BitString sLen) (BitString rCoins))
    (VMA : BitString n → BitString n → BooleanFunction rCoins)
    (x : BitString n)
    (hcomp : ∀ xPad : BitString tLen, ∃ wN : BitString tLen, VN xPad wN = true)
    (hsec : ∀ (w : BitString n) (wN : BitString tLen),
      let xPad := padPairTarget tLen x w
      VN xPad wN = true →
      targetedPRGAdv (fun z => GN z wN)
        (fun z r => VMA (unpadPairLeft n z) (unpadPairRight n z) r) xPad < 1 / 6) :
    ((∃ w : BitString n, IsBoundedErrorYes rCoins (VMA x w)) →
      derandPrMAWithNPRG VN GN VMA x) ∧
    ((∀ w : BitString n, IsBoundedErrorNo rCoins (VMA x w)) →
      ¬ derandPrMAWithNPRG VN GN VMA x) := by
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ rCoins := by positivity
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ sLen := by positivity
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hyes⟩
    let xPad := padPairTarget tLen x w
    obtain ⟨wN, hwN⟩ := hcomp xPad
    have hunpad := unpadPair_padPairTarget ht x w
    have hadv := hsec w wN hwN
    rw [targetedPRGAdv_eq] at hadv
    simp_rw [hunpad.1, hunpad.2] at hadv
    have habs := abs_lt.mp hadv
    set seedCnt := #{s : BitString sLen | VMA x w (GN xPad wN s) = true}
    set accCnt := #{y : BitString rCoins | VMA x w y = true}
    have hyes_r : (2 / 3 : ℝ) ≤ (accCnt : ℝ) / (2 : ℝ) ^ rCoins := by
      unfold IsBoundedErrorYes at hyes
      have hr : (2 : ℝ) * (2 : ℝ) ^ rCoins ≤ 3 * (accCnt : ℝ) := by exact_mod_cast hyes
      rw [div_le_div_iff₀ (by norm_num) h2r_pos]
      linarith
    have hgt : (1 / 2 : ℝ) < (seedCnt : ℝ) / (2 : ℝ) ^ sLen := by linarith [habs.1]
    rw [div_lt_div_iff₀ (by norm_num) h2s_pos] at hgt
    have hnat : (2 : ℝ) ^ sLen < 2 * (seedCnt : ℝ) := by linarith
    exact ⟨w, wN, hwN, by exact_mod_cast hnat⟩
  · intro hno_all ⟨w, wN, hwN, hmaj⟩
    let xPad := padPairTarget tLen x w
    have hunpad := unpadPair_padPairTarget ht x w
    have hadv := hsec w wN hwN
    rw [targetedPRGAdv_eq] at hadv
    simp_rw [hunpad.1, hunpad.2] at hadv
    have habs := abs_lt.mp hadv
    set seedCnt := #{s : BitString sLen | VMA x w (GN xPad wN s) = true}
    set accCnt := #{y : BitString rCoins | VMA x w y = true}
    have hno := hno_all w
    have hno_r : (accCnt : ℝ) / (2 : ℝ) ^ rCoins ≤ 1 / 3 := by
      unfold IsBoundedErrorNo at hno
      have hr : 3 * (accCnt : ℝ) ≤ (2 : ℝ) ^ rCoins := by exact_mod_cast hno
      rw [div_le_div_iff₀ h2r_pos (by norm_num)]
      linarith
    have hlt : (seedCnt : ℝ) / (2 : ℝ) ^ sLen < 1 / 2 := by linarith [habs.2]
    rw [div_lt_div_iff₀ h2s_pos (by norm_num)] at hlt
    have hmaj_r : (2 : ℝ) ^ sLen < 2 * (seedCnt : ℝ) := by exact_mod_cast hmaj
    linarith

/-- **Malicious-prover converse witness.** Checking `VN (padPairTarget x w) wN = true` in
`derandPrMAWithNPRG` is load-bearing: there exists a promise-`MA` NO-instance and a valid
`< 1 / 6`-secure targeted `NPRG` `(VN, GN)` where `derandPrMAWithNPRG` rejects, yet dropping the
`VN` check lets an invalid witness `wBad` make every seed accept. -/
theorem omitting_nprg_verifier_breaks_prMA_soundness :
    ∃ (VN : BitString 2 → BitString 2 → Bool)
      (GN : BitString 2 → BitString 2 → Generator (BitString 3) (BitString 3))
      (VMA : BitString 1 → BitString 1 → BooleanFunction 3)
      (x : BitString 1),
      (∀ xPad : BitString 2, ∃ wN : BitString 2, VN xPad wN = true) ∧
      (∀ w : BitString 1, IsBoundedErrorNo 3 (VMA x w)) ∧
      ¬ derandPrMAWithNPRG VN GN VMA x ∧
      (∃ (w : BitString 1) (wBad : BitString 2),
        2 ^ 3 < 2 * #{s : BitString 3 | VMA x w (GN (padPairTarget 2 x w) wBad s) = true}) := by
  let wGood : BitString 2 := fun _ => true
  let wBad : BitString 2 := fun _ => false
  let allOnes3 : BitString 3 := fun _ => true
  let VN : BitString 2 → BitString 2 → Bool := fun _ wN => decide (wN = wGood)
  let GN : BitString 2 → BitString 2 → Generator (BitString 3) (BitString 3) :=
    fun _ wN => ⟨fun s => if wN = wGood then s else allOnes3⟩
  let VMA : BitString 1 → BitString 1 → BooleanFunction 3 :=
    fun _ _ r => decide (r = allOnes3)
  let x₀ : BitString 1 := fun _ => false
  have hno : ∀ w : BitString 1, IsBoundedErrorNo 3 (VMA x₀ w) := by
    intro _
    unfold IsBoundedErrorNo
    have hf : (Finset.univ.filter fun r : BitString 3 => decide (r = allOnes3) = true) =
        {allOnes3} := by ext r; simp
    simp only [VMA, hf, Finset.card_singleton]
    norm_num
  refine ⟨VN, GN, VMA, x₀, fun _ => ⟨wGood, by simp [VN]⟩, hno, ?_, ?_⟩
  · refine (targetedNPRG_derandomizes_prMA (le_refl 2) VN GN VMA x₀
      (fun _ => ⟨wGood, by simp [VN]⟩) ?_).2 hno
    intro w wN _xPad hwN
    have hw_eq : wN = wGood := by simpa [VN] using hwN
    subst hw_eq
    rw [targetedPRGAdv_eq]
    simp [GN]
  · refine ⟨x₀, wBad, ?_⟩
    have hne : wBad ≠ wGood := by
      intro h
      have hv := congrFun h 0
      dsimp [wBad, wGood] at hv
      cases hv
    have hcard : #{s : BitString 3 | VMA x₀ x₀ (GN (padPairTarget 2 x₀ x₀) wBad s) = true} = 8 := by
      simp [GN, hne, VMA, Finset.card_univ]
    rw [hcard]
    norm_num

/-! ### 9. Concrete Finite-`n` Non-Vacuity Witnesses -/

/-- Concrete finite witness for `Design.polynomial` over `ZMod 3` (a `(9, 3, 1, 9)` design) and
its Nisan–Wigderson reconstruction bit bound `≤ 18`. -/
theorem witness_polynomialDesign_q3 :
    ∃ D : Design 9 3 1 9, ∀ i : Fin 9, reconstructionBits D i ≤ 18 := by
  have hpp : IsPrimePow 3 := (by decide : Nat.Prime 3).isPrimePow
  obtain ⟨D⟩ := Design.nonempty_of_isPrimePow hpp 2
  refine ⟨D, fun i => ?_⟩
  exact (reconstructionBits_le D i).trans (by norm_num)

/-- Concrete finite witness of leakage compression and flat-source min-entropy at `n = 12`, `k = 3`,
`ℓ = 3`, and `M = 8`. -/
theorem witness_compression_and_minEntropy_n12_k3 {rL rA : Fin 8 → ℕ} (x : BitString 12)
    (leakCat : (j : Fin 8) → BitString 12 → BitString 12 → BitString (rL j) → List Bool)
    (attCat : (j : Fin 8) → BitString 12 → List Bool → BitString (rA j) → BitString 12) :
    Fintype.card (ShortLeakage 3) = 15 ∧
    Fintype.card (ShortLeakage 0) = 1 ∧
    ∃ hne : (searchYesWitnesses 3 x leakCat attCat).Nonempty,
      2 * 2 ^ 12 ≤ 3 * (searchYesWitnesses 3 x leakCat attCat).card ∧
      (11 : ℝ) ≤
        PMF.minEntropy (PMF.uniformOfFinset (searchYesWitnesses 3 x leakCat attCat) hne) := by
  have hc3 := card_shortLeakage_add_one 3
  have hc0 := card_shortLeakage_zero
  have hbud : 18 * 8 * 2 ^ (3 + 1) ≤ 2 ^ 12 :=
    three_log_leakage_budget_bound (n := 12) (k := 3) (M := 8)
      (by omega) (by omega) (by norm_num)
  obtain ⟨hdens, hne⟩ := searchYesWitnesses_density x leakCat attCat hbud
  have hent := minEntropy_uniformOfFinset_of_two_thirds_density (by omega : 1 ≤ 12) hne hdens
  have h11 : ((12 - 1 : ℕ) : ℝ) = 11 := by norm_num
  rw [h11] at hent
  exact ⟨by omega, hc0, hne, hdens, hent⟩

/-- Concrete finite witness of Walsh–Hadamard list-decodability at `n = 4` and `δ = 1 / 4`
(radius `1 / 4`, list size `≤ 4`). -/
theorem witness_hadamard_listDecodable_n4 :
    Code.IsListDecodable (Set.range (BitString.hadamardCode (ι := Fin 4))) (1 / 4 : ℝ) 4 := by
  have h := hadamard_isListDecodable (n := 4) (by omega) (δ := 1 / 4) (by norm_num)
  have hr : (1 / 2 - 1 / 4 : ℝ) = 1 / 4 := by norm_num
  have hl : ⌊(1 : ℝ) / (4 * (1 / 4 : ℝ) ^ 2)⌋₊ = 4 := by norm_num
  rwa [hr, hl] at h

end Cslib.Derandomization
