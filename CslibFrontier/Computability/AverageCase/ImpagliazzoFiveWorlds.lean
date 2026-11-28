/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.AverageCase
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Distributional
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.WorstCase
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Completeness
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Crypto.Computational.KeyExchange
public import CslibFrontier.Crypto.Computational.KeyExchange.KeyGuessing
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.OneWay.Weak
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Computational.Signature
import CslibFrontier.Computability.Complexity.Classes.P.Countable
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.Paddable
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.OneWay.Amplification
import CslibFrontier.Crypto.Computational.OneWay.BPP
import CslibFrontier.Crypto.Computational.OneWay.LiuPass
import CslibFrontier.Crypto.Computational.OneWay.NP
import CslibFrontier.Crypto.Computational.OneWayToPRF
import CslibFrontier.Crypto.Computational.OneWayToPRG
import CslibFrontier.Crypto.Computational.OneWayToSignature
import CslibFrontier.Crypto.Computational.PRGToOneWay
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Average-Case Complexity and Impagliazzo's Five Worlds

This module develops the structural taxonomy of Impagliazzo's Five Worlds—``,
`Heuristica`, `Pessiland`, `Minicrypt`, and `Cryptomania`—on top of the library's native
multi-tape Turing machine complexity classes (`P`, `NP`, `BPP`, `DistNP`, `SampNP`, `AvgP`,
`HeurP`), one-way functions (`OneWay`), and key-exchange protocols (`KeyExchange`).

## Mathematical Overview

1. **Worst-case and average-case bridges**: Every worst-case polynomial-time collapse
   `P encBits = NP encBits` is equivalent to `SAT ∈ P encCNF` and to `P enc = NP enc` for every
   encoding `enc`, and forces `DistNP ⊆ AvgP ⊆ HeurP` and `SampNP ⊆ AvgP ⊆ HeurP`. Conversely,
   concrete diagonalization witnesses show that `AvgP` strictly separates from worst-case `P`
   even on computable and samplable ensembles (`pointMassZero`), while not every language under
   the uniform ensemble belongs to `HeurP`.
2. **One-way functions imply average-case hardness of `DistNP` and `SampNP`**: For any polynomial
   time bound `p(n) ≥ n + 1`, the fixed-length threshold language `ktThresholdLang p` asks whether
   the time-bounded Kolmogorov complexity of the payload suffix is at most the binary value of the
   logarithmic-width threshold prefix. Paired with the uniform ensemble (`Ensemble.uniform`), this
   distributional problem lies in both `DistNP` and `SampNP`. Any polynomial-time heuristic scheme
   for it yields, by scanning all thresholds up to `|x| + copyOverhead`, a deterministic
   polynomial-time heuristic for `timeBoundedNat (p.eval)` beating `1 - 1 / q(n)` for every
   positive polynomial `q`. Combining this reduction with the mild average-case hardness of
   time-bounded Kolmogorov complexity implied by one-way functions yields
   `ExistsOneWay → ¬ DistNP ⊆ HeurP` and `ExistsOneWay → ¬ SampNP ⊆ HeurP` (hence also for `AvgP`).
3. **Interactive key agreement implies one-way functions**: A polynomial-time two-party interactive
   key-agreement protocol (`TwoPartyKeyAgreement`) alternates deterministic message functions over
   independent local coin strings. By the two-party rectangle property, any preimage `(rA', rB')`
   producing the same transcript as `(rA, rB)` also agrees with `(rA', rB)`, so exact key
   correctness forces Alice's local key derivation on `rA'` to recover the shared key. Reindexing
   the transcript map across all input lengths therefore yields a one-way function whenever the
   protocol is either eavesdropper-secure (`EavSecureBits`) or key-guessing secure
   (`AnonKESecure`). A concrete three-round XOR protocol (`TwoPartyKeyAgreement.xorProtocol`)
   demonstrates non-vacuity on both sides: it is polynomial-time and correct, yet insecure.
4. **Exact five-world partition and implication hierarchy**: Assembling the proved implications
   `ExistsKeyAgreement → ExistsOneWay → ¬ DistNP ⊆ HeurP → P encBits ≠ NP encBits` establishes
   that the five worlds form an exact partition (`∃! w : ImpagliazzoWorld, w.Holds`), together
   with errorless (`AvgP`) and samplable (`SampNP`) partition variants, realizability models for
   all five worlds in an abstract monotone hierarchy, and concrete complexity/cryptographic
   consequences in each world.

## Main definitions

* `Cslib.Complexity.pointMassZero`: the computable and samplable ensemble concentrated on `0^n`.
* `Cslib.Complexity.ktThresholdLang`, `Cslib.Complexity.ktDistProblem`: the time-bounded
  Kolmogorov threshold language and its uniform distributional problem in `DistNP ∩ SampNP`.
* `Cslib.Complexity.TwoPartyKeyAgreement`, `Cslib.Complexity.TwoPartyKeyAgreement.IsPolyTime`,
  `Cslib.Complexity.TwoPartyKeyAgreement.IsSecure`: polynomial-time two-party interactive
  key-agreement protocols and their eavesdropper security.
* `Cslib.Complexity.TwoPartyKeyAgreement.toKeyExchange`,
  `Cslib.Complexity.TwoPartyKeyAgreement.transcriptOWF`,
  `Cslib.Complexity.TwoPartyKeyAgreement.xorProtocol`: bridge to `KeyExchange`, induced transcript
  one-way function candidate, and concrete insecure three-round XOR witness.
* `Cslib.Complexity.ExistsOneWay`, `Cslib.Complexity.ExistsKeyAgreement`: cryptographic existence
  predicates for the taxonomy.
* `Cslib.Complexity.ImpagliazzoWorld`, `Cslib.Complexity.fiveWorldHolds`,
  `Cslib.Complexity.Algorithmica`, `Cslib.Complexity.Heuristica`, `Cslib.Complexity.Pessiland`,
  `Cslib.Complexity.Minicrypt`, `Cslib.Complexity.Cryptomania`,
  `Cslib.Complexity.ImpagliazzoWorld.Holds`: Impagliazzo's Five Worlds taxonomy.

## Main results

* `Cslib.Complexity.P_eq_NP_encBits_iff_SAT_mem_P`, `Cslib.Complexity.P_eq_NP_encBits_iff_forall`:
  equivalence of `P = NP` on bit strings, on `SAT`, and across all encodings.
* `Cslib.Complexity.exists_notMem_P_and_mem_AvgP`, `Cslib.Complexity.exists_uniform_notMem_HeurP`:
  non-vacuity separations for `AvgP` and `HeurP`.
* `Cslib.Complexity.exists_distNP_inter_sampNP_not_mem_HeurP_of_exists_oneWay`,
  `Cslib.Complexity.not_DistNP_subset_HeurP_of_exists_oneWay`,
  `Cslib.Complexity.not_SampNP_subset_HeurP_of_exists_oneWay`: one-way functions imply average-case
  hardness of both `DistNP` and `SampNP` against heuristic and errorless schemes.
* `Cslib.Complexity.TwoPartyKeyAgreement.runTranscript_rectangle`,
  `Cslib.Complexity.TwoPartyKeyAgreement.IsSecure.oneWay_transcriptOWF`,
  `Cslib.Complexity.TwoPartyKeyAgreement.IsSecure.exists_oneWay`,
  `Cslib.Complexity.TwoPartyKeyAgreement.oneWay_transcriptOWF_of_anonKESecure`: the two-party
  rectangle property and existence of one-way functions from secure interactive key agreement.
* `Cslib.Complexity.existsUnique_fiveWorld`, `Cslib.Complexity.exists_model_fiveWorld`:
  exact partition and realizability of all five worlds in any four-stage monotone hierarchy.
* `Cslib.Complexity.impagliazzo_implication_chain`,
  `Cslib.Complexity.existsUnique_impagliazzoWorld`,
  `Cslib.Complexity.impagliazzo_five_worlds_exhaustive`,
  `Cslib.Complexity.existsUnique_impagliazzoWorld_avgP`,
  `Cslib.Complexity.existsUnique_impagliazzoWorld_sampNP`: the exact implication hierarchy and
  five-world partition theorems.
-/

public section

namespace Cslib.Complexity

open scoped ENNReal NNReal BigOperators
open Filter Turing.MultiTapeTM Cslib.Probability Cslib.Crypto

/-! ### : Worst-case and average-case complexity bridges -/

/-- `P = NP` on bit strings holds if and only if `SAT` is decidable in polynomial time. -/
theorem P_eq_NP_encBits_iff_SAT_mem_P : P encBits = NP encBits ↔ SAT ∈ P encCNF := by
  constructor
  · intro hP
    have hS := CookLevin.SAT_npComplete.preimage_decode cnfDecoder
    refine PolyTimeReducible.mem_P ⟨encCNF, ComputableInPolyTime.id'.of_enc_eq fun _ => rfl, ?_⟩
      (hP ▸ hS.1)
    intro φ
    simp only [Set.mem_preimage, cnfDecoder.decode_enc]
  · intro hSAT
    exact CookLevin.SAT_npComplete.P_eq_NP_of_mem_P hSAT encBits

/-- `P = NP` on bit strings holds if and only if `P enc = NP enc` for every instance encoding. -/
theorem P_eq_NP_encBits_iff_forall :
    P encBits = NP encBits ↔ ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc :=
  P_eq_NP_encBits_iff_SAT_mem_P.trans CookLevin.SAT_npComplete.mem_P_iff

/-- If `P = NP` on bit strings, then every problem in `DistNP` lies in `AvgP`. -/
theorem DistNP_subset_AvgP_of_P_eq_NP (h : P encBits = NP encBits) : DistNP ⊆ AvgP :=
  fun _ hL => mem_AvgP_of_mem_P (h ▸ hL.1)

/-- If `P = NP` on bit strings, then every problem in `SampNP` lies in `AvgP`. -/
theorem SampNP_subset_AvgP_of_P_eq_NP (h : P encBits = NP encBits) : SampNP ⊆ AvgP :=
  fun _ hL => mem_AvgP_of_mem_P (h ▸ hL.1)

/-- If `P = NP` on bit strings, then every problem in `DistNP` lies in `HeurP`. -/
theorem DistNP_subset_HeurP_of_P_eq_NP (h : P encBits = NP encBits) : DistNP ⊆ HeurP :=
  (DistNP_subset_AvgP_of_P_eq_NP h).trans AvgP_subset_HeurP

/-- If `P = NP` on bit strings, then every problem in `SampNP` lies in `HeurP`. -/
theorem SampNP_subset_HeurP_of_P_eq_NP (h : P encBits = NP encBits) : SampNP ⊆ HeurP :=
  (SampNP_subset_AvgP_of_P_eq_NP h).trans AvgP_subset_HeurP

/-- Average-case hardness of `DistNP` against heuristic schemes implies `P ≠ NP`. -/
theorem P_ne_NP_of_not_DistNP_subset_HeurP (h : ¬ DistNP ⊆ HeurP) : P encBits ≠ NP encBits :=
  fun hEq => h (DistNP_subset_HeurP_of_P_eq_NP hEq)

/-- Average-case hardness of `DistNP` against errorless schemes implies `P ≠ NP`. -/
theorem P_ne_NP_of_not_DistNP_subset_AvgP (h : ¬ DistNP ⊆ AvgP) : P encBits ≠ NP encBits :=
  fun hEq => h (DistNP_subset_AvgP_of_P_eq_NP hEq)

/-- Average-case hardness of `SampNP` against heuristic schemes implies `P ≠ NP`. -/
theorem P_ne_NP_of_not_SampNP_subset_HeurP (h : ¬ SampNP ⊆ HeurP) : P encBits ≠ NP encBits :=
  fun hEq => h (SampNP_subset_HeurP_of_P_eq_NP hEq)

/-- Average-case hardness of `SampNP` against errorless schemes implies `P ≠ NP`. -/
theorem P_ne_NP_of_not_SampNP_subset_AvgP (h : ¬ SampNP ⊆ AvgP) : P encBits ≠ NP encBits :=
  fun hEq => h (SampNP_subset_AvgP_of_P_eq_NP hEq)

/-! #### Concrete non-vacuity examples for ensembles and average-case classes -/

/-- The point-mass ensemble placing probability `1` on the all-zero word `0^n` at each length. -/
noncomputable def pointMassZero : Ensemble where
  dist n := PMF.pure (List.replicate n false)
  length_eq _ _ h := by
    rw [PMF.mem_support_pure_iff] at h
    simp [h]

/-- At every word `x`, the cumulative distribution of `pointMassZero` equals `1`. -/
theorem cdf_pointMassZero (x : List Bool) : pointMassZero.cdf x = 1 := by
  have hval : BitString.binaryValue (List.replicate x.length false) = 0 := by
    simpa [BitString.binaryValue] using
      BitString.binaryValue_replicate_false_append x.length []
  change (PMF.pure (List.replicate x.length false)).toOuterMeasure
    {y | BitString.binaryValue y ≤ BitString.binaryValue x} = 1
  rw [PMF.toOuterMeasure_apply, tsum_eq_single (List.replicate x.length false)]
  · simp [hval]
  · intro y hy
    simp [PMF.pure_apply, hy]

/-- `pointMassZero` is polynomial-time computable. -/
theorem pointMassZero_pComp : pointMassZero.PComp :=
  ⟨fun _ => 1, fun _ => 1, .const 1, .const 1, fun _ => one_ne_zero, fun x => by
    simp [cdf_pointMassZero]⟩

/-- `pointMassZero` is polynomial-time samplable. -/
theorem pointMassZero_pSamp : pointMassZero.PSamp :=
  ⟨fun n => pure (List.replicate n false),
    (ComputableInPolyTime.bitsReplicate false).isPPTOn, fun _ => rfl⟩

/-- The empty language paired with the uniform ensemble lies in `DistNP`, `SampNP`, `AvgP`,
and `HeurP`. -/
theorem empty_uniform_mem_all :
    let L : DistProblem := ⟨∅, Ensemble.uniform⟩
    L ∈ DistNP ∧ L ∈ SampNP ∧ L ∈ AvgP ∧ L ∈ HeurP := by
  refine ⟨⟨P_subset_NP empty_mem_P, Ensemble.uniform_pComp⟩,
    ⟨P_subset_NP empty_mem_P, Ensemble.uniform_pSamp⟩,
    mem_AvgP_of_mem_P empty_mem_P, AvgP_subset_HeurP (mem_AvgP_of_mem_P empty_mem_P)⟩

/-- `AvgP` strictly extends worst-case `P` even over computable and samplable ensembles:
there exists a language `L ∉ P encBits` whose distributional problem `(L, pointMassZero)`
lies in `AvgP` (and therefore in `HeurP`). -/
theorem exists_notMem_P_and_mem_AvgP :
    ∃ L : Set (List Bool), L ∉ P encBits ∧ (⟨L, pointMassZero⟩ : DistProblem) ∈ AvgP := by
  obtain ⟨enum, henum⟩ := (countable_P encBits).exists_eq_range ⟨∅, empty_mem_P⟩
  let diag : Set (List Bool) :=
    {x | ∃ n, x = List.replicate (n + 1) true ∧ x ∉ enum n}
  refine ⟨diag, ?_, ?_⟩
  · intro hmem
    have hr : diag ∈ Set.range enum := henum ▸ hmem
    obtain ⟨n, hn⟩ := hr
    have hiff : List.replicate (n + 1) true ∈ diag ↔ List.replicate (n + 1) true ∉ enum n := by
      constructor
      · rintro ⟨m, hm, hnot⟩
        have hlen : n + 1 = m + 1 := by
          simpa using congrArg List.length hm
        have hnm : n = m := by omega
        exact hnm ▸ hnot
      · intro hnot
        exact ⟨n, rfl, hnot⟩
    rw [hn] at hiff
    exact hiff.mp (by by_contra h; exact h (hiff.mpr h)) (by by_contra h; exact h (hiff.mpr h))
  · refine ⟨fun _ => some false, ⟨.const (some false), ?_, fun _ _ => by simp⟩⟩
    intro n x k b hx hb
    have hxf : x = List.replicate n false := by
      change x ∈ (PMF.pure (List.replicate n false)).support at hx
      rw [PMF.mem_support_pure_iff] at hx
      exact hx
    have hbf : b = false := Option.some.inj hb.symm
    subst hbf
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨m, hm, -⟩
    have hhead : (List.replicate n false).head? = (List.replicate (m + 1) true).head? :=
      congrArg List.head? (hxf.symm.trans hm)
    cases n with
    | zero => simp [List.replicate_succ] at hhead
    | succ n => simp [List.replicate_succ] at hhead

/-- Not every distributional problem under the uniform ensemble belongs to `HeurP`:
since every heuristic scheme on the uniform ensemble uniquely determines its language on all
words via heavy-instance correctness and there are only countably many computable schemes,
diagonalization produces a language outside `HeurP` under `Ensemble.uniform`. -/
theorem exists_uniform_notMem_HeurP :
    ∃ L : Set (List Bool), (⟨L, Ensemble.uniform⟩ : DistProblem) ∉ HeurP := by
  let S : Set (Set (List Bool)) := {L | (⟨L, Ensemble.uniform⟩ : DistProblem) ∈ HeurP}
  have hS_count : S.Countable := by
    let compSchemes : Set (List Bool × ℕ → Bool) :=
      {A | IsComputable A (encPair encBits encUnary) encBool}
    have hcomp : compSchemes.Countable :=
      countable_setOf_isComputable (encPair encBits encUnary) encBool
    refine (hcomp.image fun A => {x : List Bool | A (x, 2 ^ x.length) = true}).mono ?_
    rintro L ⟨A, hA⟩
    refine ⟨A, hA.polyTime.isComputable, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    refine hA.correct_of_lt (x := x) (k := 2 ^ x.length) ?_
    change _ < Ensemble.uniform.dist x.length x
    rw [Ensemble.uniform_apply]
    exact ENNReal.inv_lt_inv' (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨enum, henum⟩ := hS_count.exists_eq_range ⟨∅, empty_uniform_mem_all.2.2.2⟩
  let diag : Set (List Bool) := {x | ∃ n, x = List.replicate n true ∧ x ∉ enum n}
  refine ⟨diag, fun hmem => ?_⟩
  have hr : diag ∈ Set.range enum := henum ▸ hmem
  obtain ⟨n, hn⟩ := hr
  have hiff : List.replicate n true ∈ diag ↔ List.replicate n true ∉ enum n := by
    constructor
    · rintro ⟨m, hm, hnot⟩
      have hnm : n = m := by simpa using congrArg List.length hm
      exact hnm ▸ hnot
    · intro hnot
      exact ⟨n, rfl, hnot⟩
  rw [hn] at hiff
  exact hiff.mp (by by_contra h; exact h (hiff.mpr h)) (by by_contra h; exact h (hiff.mpr h))

/-! ### : One-way functions imply average-case hardness of `DistNP` and `SampNP` -/

section OneWayAverageCase

/-- Logarithmic prefix width encoding a threshold `s < 2 ^ ktPrefixLen N` on words of length `N`. -/
private noncomputable def ktPrefixLen (N : ℕ) : ℕ :=
  Nat.clog 2 (N + Kolmogorov.copyOverhead + 1)

/-- Payload length remaining after the threshold prefix on a word of total length `N`. -/
private noncomputable def ktPayloadLen (N : ℕ) : ℕ :=
  N - ktPrefixLen N

/-- Upper search bound guaranteeing that some total length `N` achieves payload length `m`. -/
private noncomputable def ktTotalLenBound (m : ℕ) : ℕ :=
  2 * m + 2 * Kolmogorov.copyOverhead + 8

/-- A polynomial-time unary total word length `N` whose payload length equals `m`. -/
private noncomputable def ktTotalLen (m : ℕ) : ℕ :=
  Nat.findGreatest (fun N => ktPayloadLen N = m) (ktTotalLenBound m)

private theorem two_mul_le_two_pow : ∀ n : ℕ, 1 ≤ n → 2 * n ≤ 2 ^ n
  | 0, h => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
    have ih := two_mul_le_two_pow (n + 1) (by omega)
    rw [pow_succ']
    omega

private theorem ktPrefixLen_mono : Monotone ktPrefixLen := fun _ _ hab =>
  Nat.clog_mono_right 2 (by omega)

private theorem ktPrefixLen_succ_le (N : ℕ) : ktPrefixLen (N + 1) ≤ ktPrefixLen N + 1 := by
  unfold ktPrefixLen
  rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2), pow_succ']
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (N + Kolmogorov.copyOverhead + 1)
  omega

private theorem ktPayloadLen_succ_le (N : ℕ) : ktPayloadLen (N + 1) ≤ ktPayloadLen N + 1 := by
  have hm : ktPrefixLen N ≤ ktPrefixLen (N + 1) := ktPrefixLen_mono (by omega)
  unfold ktPayloadLen
  omega

private theorem le_ktPayloadLen_bound (m : ℕ) : m ≤ ktPayloadLen (ktTotalLenBound m) := by
  have hclog : ktPrefixLen (ktTotalLenBound m) ≤ m + 2 * Kolmogorov.copyOverhead + 8 := by
    unfold ktPrefixLen ktTotalLenBound
    rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
    have h2 := two_mul_le_two_pow (m + 2 * Kolmogorov.copyOverhead + 8) (by omega)
    omega
  unfold ktPayloadLen ktTotalLenBound at hclog ⊢
  omega

private theorem discrete_ivt {f : ℕ → ℕ} (h0 : f 0 = 0) (hstep : ∀ n, f (n + 1) ≤ f n + 1)
    {m : ℕ} : ∀ B, m ≤ f B → ∃ N ≤ B, f N = m
  | 0, h => ⟨0, le_rfl, by omega⟩
  | B + 1, h => by
    by_cases hm : m ≤ f B
    · obtain ⟨N, hNB, hN⟩ := discrete_ivt h0 hstep B hm
      exact ⟨N, hNB.trans (Nat.le_succ B), hN⟩
    · have hs := hstep B
      exact ⟨B + 1, le_rfl, by omega⟩

private theorem ktPayloadLen_ktTotalLen (m : ℕ) : ktPayloadLen (ktTotalLen m) = m := by
  obtain ⟨N, hNB, hNm⟩ := discrete_ivt (by simp [ktPayloadLen]) ktPayloadLen_succ_le
    (ktTotalLenBound m) (le_ktPayloadLen_bound m)
  exact Nat.findGreatest_spec (P := fun N => ktPayloadLen N = m) hNB hNm

private theorem ktTotalLen_le_bound (m : ℕ) : ktTotalLen m ≤ ktTotalLenBound m :=
  Nat.findGreatest_le _

private theorem ktPrefixLen_add_eq_ktTotalLen {m : ℕ} (hm : 1 ≤ m) :
    ktPrefixLen (ktTotalLen m) + m = ktTotalLen m := by
  have hp := ktPayloadLen_ktTotalLen m
  unfold ktPayloadLen at hp
  omega

private theorem two_pow_ktPrefixLen_le (N : ℕ) :
    2 ^ ktPrefixLen N ≤ 2 * (N + Kolmogorov.copyOverhead + 1) := by
  unfold ktPrefixLen
  set a := N + Kolmogorov.copyOverhead + 1
  by_cases ha : a ≤ 1
  · have h0 : Nat.clog 2 a = 0 := Nat.clog_of_right_le_one ha 2
    rw [h0]; omega
  · have hpos : 0 < Nat.clog 2 a := Nat.clog_pos (by norm_num) (by omega)
    have hlt : 2 ^ (Nat.clog 2 a - 1) < a :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
    have hpow : 2 ^ Nat.clog 2 a = 2 * 2 ^ (Nat.clog 2 a - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    omega

private theorem lt_two_pow_ktPrefixLen (N : ℕ) :
    N + Kolmogorov.copyOverhead < 2 ^ ktPrefixLen N := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (N + Kolmogorov.copyOverhead + 1)
  unfold ktPrefixLen
  omega

private theorem computableInPolyTime_ktPrefixLen :
    ComputableInPolyTime ktPrefixLen encUnary encUnary := by
  unfold ktPrefixLen
  exact (ComputableInPolyTime.unary_clog_const 2).comp (by fun_prop)

private theorem computableInPolyTime_ktPayloadLen :
    ComputableInPolyTime ktPayloadLen encUnary encUnary := by
  have hk := computableInPolyTime_ktPrefixLen
  unfold ktPayloadLen
  fun_prop

private theorem computableInPolyTime_ktTotalLen :
    ComputableInPolyTime ktTotalLen encUnary encUnary := by
  have hp := computableInPolyTime_ktPayloadLen
  unfold ktTotalLen ktTotalLenBound
  refine ComputableInPolyTime.findGreatest (by fun_prop) ?_
  have hfst := ComputableInPolyTime.fst encUnary encUnary
  have hsnd := ComputableInPolyTime.snd encUnary encUnary
  exact ComputableInPolyTime.unary_eq' (hp.comp hsnd) hfst

/-- **Time-bounded Kolmogorov threshold decision language**: a word `z` belongs to
`ktThresholdLang p` if the `p`-time-bounded Kolmogorov complexity of its payload suffix
`z.drop (ktPrefixLen z.length)` is at most the binary value of its logarithmic-width prefix
`z.take (ktPrefixLen z.length)`. -/
noncomputable def ktThresholdLang (p : Polynomial ℕ) : Set (List Bool) :=
  {z : List Bool |
    Kolmogorov.timeBounded (fun n => p.eval n) (z.drop (ktPrefixLen z.length)) ≤
      (BitString.binaryValue (z.take (ktPrefixLen z.length)) : ℕ∞)}

/-- The distributional problem pairing `ktThresholdLang p` with the uniform ensemble. -/
noncomputable def ktDistProblem (p : Polynomial ℕ) : DistProblem :=
  ⟨ktThresholdLang p, Ensemble.uniform⟩

private noncomputable def ktVerifier (p : Polynomial ℕ) (zw : List Bool × List Bool) : Bool :=
  let k := ktPrefixLen zw.1.length
  let s := BitString.binaryValue (zw.1.take k)
  let x := zw.1.drop k
  let prog := unframe zw.2
  decide (prog.length ≤ s) &&
    decide (Kolmogorov.DescriptionMethod.universalTMRunFor prog (p.eval x.length) = some x)

/-- For every polynomial `p`, the time-bounded Kolmogorov threshold language lies in `NP`. -/
theorem ktThresholdLang_mem_NP (p : Polynomial ℕ) : ktThresholdLang p ∈ NP encBits := by
  let q : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C (4 * Kolmogorov.copyOverhead + 5)
  refine ⟨q, ktVerifier p, ?_, ?_⟩
  · have hk : ComputableInPolyTime (fun zw : List Bool × List Bool => ktPrefixLen zw.1.length)
        (encPair encBits encBits) encUnary :=
      computableInPolyTime_ktPrefixLen.comp
        (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits))
    have hpref : ComputableInPolyTime
        (fun zw : List Bool × List Bool => zw.1.take (ktPrefixLen zw.1.length))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.fst encBits encBits) hk
    have hdrop : ComputableInPolyTime
        (fun zw : List Bool × List Bool => zw.1.drop (ktPrefixLen zw.1.length))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.fst encBits encBits) hk
    have hs : ComputableInPolyTime
        (fun zw : List Bool × List Bool =>
          BitString.binaryValue (zw.1.take (ktPrefixLen zw.1.length)))
        (encPair encBits encBits) encNat :=
      ComputableInPolyTime.bitsBinaryValue.comp hpref
    have hprog : ComputableInPolyTime (fun zw : List Bool × List Bool => unframe zw.2)
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.unframe.comp (ComputableInPolyTime.snd encBits encBits)
    have hproglen : ComputableInPolyTime
        (fun zw : List Bool × List Bool => (unframe zw.2).length)
        (encPair encBits encBits) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hprog)
    have htime : ComputableInPolyTime
        (fun zw : List Bool × List Bool => p.eval (zw.1.drop (ktPrefixLen zw.1.length)).length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.length_bits.comp hdrop)
    have hrun :=
      Kolmogorov.DescriptionMethod.computableInPolyTime_universalTMRunFor.comp (hprog.prod htime)
    have hsome := (ComputableInPolyTime.optionSome encBits).comp hdrop
    have hcomb := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_le' hproglen hs)
      (ComputableInPolyTime.decide_eq' hrun hsome)
    exact hcomb.of_enc_eq fun _ => rfl
  · refine IsVerifier.of_padding (fun z w _ hV => ?_) (fun z hz => ?_)
    · simp only [ktVerifier, Bool.and_eq_true, decide_eq_true_eq] at hV
      exact Kolmogorov.timeBounded_le_natCast_iff.mpr ⟨unframe w, hV.1, hV.2⟩
    · obtain ⟨prog, hplen, hrun⟩ := Kolmogorov.timeBounded_le_natCast_iff.mp hz
      have hslt : BitString.binaryValue (z.take (ktPrefixLen z.length)) <
          2 ^ ktPrefixLen z.length := by
        calc BitString.binaryValue (z.take (ktPrefixLen z.length))
            < 2 ^ (z.take (ktPrefixLen z.length)).length := BitString.binaryValue_lt_two_pow _
          _ ≤ 2 ^ ktPrefixLen z.length :=
            Nat.pow_le_pow_right (by norm_num) (List.length_take_le _ _)
      have hsle : BitString.binaryValue (z.take (ktPrefixLen z.length)) ≤
          2 * (z.length + Kolmogorov.copyOverhead + 1) :=
        hslt.le.trans (two_pow_ktPrefixLen_le z.length)
      refine ⟨frame prog, ?_, fun r => ?_⟩
      · simp only [q, encBits_apply, length_frame, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
      · simp only [ktVerifier, unframe_frame_append, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hplen, hrun⟩

/-- `(ktThresholdLang p, Ensemble.uniform)` belongs to `DistNP`. -/
theorem ktDistProblem_mem_DistNP (p : Polynomial ℕ) : ktDistProblem p ∈ DistNP :=
  ⟨ktThresholdLang_mem_NP p, Ensemble.uniform_pComp⟩

/-- `(ktThresholdLang p, Ensemble.uniform)` belongs to `SampNP`. -/
theorem ktDistProblem_mem_SampNP (p : Polynomial ℕ) : ktDistProblem p ∈ SampNP :=
  ⟨ktThresholdLang_mem_NP p, Ensemble.uniform_pSamp⟩

private theorem toOuterMeasure_uniformList_add (k m : ℕ) (S : Set (List Bool)) :
    (BitString.uniformList (k + m)).toOuterMeasure S =
      ∑' u : List Bool, BitString.uniformList k u *
        (BitString.uniformList m).toOuterMeasure {x | u ++ x ∈ S} := by
  rw [BitString.uniformList_add, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun u => ?_
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-- If the uniform distributional problem `ktDistProblem p` admits a polynomial-time heuristic
scheme (for a polynomial clock `p(n) ≥ n + 1`), then `timeBoundedNat (p.eval)` is not mildly hard
on average against deterministic polynomial-time heuristics. -/
theorem not_mildlyHardOnAverageDet_of_mem_HeurP_ktDistProblem {p : Polynomial ℕ}
    (hp : ∀ n, n + 1 ≤ p.eval n) (hHeur : ktDistProblem p ∈ HeurP) :
    ¬ MildlyHardOnAverageDet (Kolmogorov.timeBoundedNat fun n => p.eval n) := by
  obtain ⟨A, hA⟩ := hHeur
  rw [MildlyHardOnAverageDet, MildlyHardOnAverageDetWith, mildlyHardOnAverageFor_isDetPolyTime_iff]
  rintro ⟨q, hq_pos, hhard⟩
  let c := Kolmogorov.copyOverhead
  let R (m : ℕ) : ℕ := 2 * (2 * ktTotalLen m + 2 * c + 2) * q.eval m
  let H (x : List Bool) : ℕ :=
    ((List.range (x.length + c + 1)).find? fun s =>
      A (BitString.binaryWord (ktPrefixLen (ktTotalLen x.length)) s ++ x, R x.length)).getD 0
  have hH_poly : ComputableInPolyTime H encBits encNat := by
    have htot : ComputableInPolyTime (fun x : List Bool => ktTotalLen x.length) encBits encUnary :=
      computableInPolyTime_ktTotalLen.comp ComputableInPolyTime.length_bits
    have hprefLen : ComputableInPolyTime
        (fun x : List Bool => ktPrefixLen (ktTotalLen x.length)) encBits encUnary :=
      computableInPolyTime_ktPrefixLen.comp htot
    have hR : ComputableInPolyTime (fun x : List Bool => R x.length) encBits encUnary := by
      have hq' : ComputableInPolyTime (fun x : List Bool => q.eval x.length) encBits encUnary :=
        (ComputableInPolyTime.unary_eval q).comp ComputableInPolyTime.length_bits
      have hlin : ComputableInPolyTime
          (fun x : List Bool => 2 * ktTotalLen x.length + 2 * c + 2) encBits encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (.const 2) htot)
            (.const (2 * c)))
          (.const 2)
      exact ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (.const 2) hlin) hq'
    have hlist : ComputableInPolyTime (fun x : List Bool => List.range (x.length + c + 1))
        encBits (encList encUnary) :=
      ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' ComputableInPolyTime.length_bits (.const c))
          (.const 1))
    have htest : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          A (BitString.binaryWord (ktPrefixLen (ktTotalLen p.1.length)) p.2 ++ p.1, R p.1.length))
        (encPair encBits encUnary) encBool := by
      have hfst := ComputableInPolyTime.fst encBits encUnary
      have hsnd := ComputableInPolyTime.snd encBits encUnary
      have hbw : ComputableInPolyTime
          (fun p : List Bool × ℕ =>
            BitString.binaryWord (ktPrefixLen (ktTotalLen p.1.length)) p.2)
          (encPair encBits encUnary) encBits :=
        binaryWord_polyTime (hprefLen.comp hfst)
          (ComputableInPolyTime.unary_to_binary.comp hsnd)
      exact hA.polyTime.comp
        ((ComputableInPolyTime.bitsAppend hbw hfst).prod (hR.comp hfst))
    have hfind : ComputableInPolyTime H encBits encUnary :=
      ComputableInPolyTime.optionGetDWithInput
        (ComputableInPolyTime.findWithInput hlist htest)
        (ComputableInPolyTime.const 0)
    exact ComputableInPolyTime.unary_to_binary.comp hfind
  have hsucc_gt : ∀ m : ℕ, 1 ≤ m →
      1 - 1 / ((q.eval m : ℕ) : ℝ) <
        (((BitString.uniformList m).map fun x =>
          decide (H x = Kolmogorov.timeBoundedNat (fun n => p.eval n) x)) true).toReal := by
    intro m hm
    let N := ktTotalLen m
    let k := ktPrefixLen N
    have hkm : k + m = N := ktPrefixLen_add_eq_ktTotalLen hm
    have hN_ge_m : m ≤ N := by omega
    have hrange_lt : m + c < 2 ^ k := (Nat.add_le_add_right hN_ge_m c).trans_lt
      (lt_two_pow_ktPrefixLen N)
    let errZ : Set (List Bool) :=
      {z | ¬ (A (z, R m) = true ↔ z ∈ ktThresholdLang p)}
    have hbad_sub :
        {x : List Bool | x.length = m ∧
          H x ≠ Kolmogorov.timeBoundedNat (fun n => p.eval n) x} ⊆
        ⋃ s ∈ Finset.range (m + c + 1), {x : List Bool | BitString.binaryWord k s ++ x ∈ errZ} := by
      rintro x ⟨hxm, hne⟩
      by_contra hnot
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, not_exists] at hnot
      have hcorr : ∀ s < m + c + 1,
          A (BitString.binaryWord k s ++ x, R m) = true ↔
            Kolmogorov.timeBoundedNat (fun n => p.eval n) x ≤ s := by
        intro s hs
        have hslt : s < 2 ^ k := by omega
        have hbw_len : (BitString.binaryWord k s).length = k := BitString.length_binaryWord hslt
        have hlen_z : (BitString.binaryWord k s ++ x).length = N := by
          rw [List.length_append, hbw_len, hxm, hkm]
        have htake : (BitString.binaryWord k s ++ x).take k = BitString.binaryWord k s :=
          List.take_left' hbw_len
        have hdrop : (BitString.binaryWord k s ++ x).drop k = x :=
          List.drop_left' hbw_len
        have hmem_iff : BitString.binaryWord k s ++ x ∈ ktThresholdLang p ↔
            Kolmogorov.timeBoundedNat (fun n => p.eval n) x ≤ s := by
          simp only [ktThresholdLang, Set.mem_ofPred_eq, hlen_z, k, htake, hdrop,
            BitString.binaryValue_binaryWord]
          exact (Kolmogorov.timeBoundedNat_le_iff
            (Kolmogorov.timeBounded_ne_top (hp x.length))).symm
        have hgood : A (BitString.binaryWord k s ++ x, R m) = true ↔
            BitString.binaryWord k s ++ x ∈ ktThresholdLang p := not_not.mp (hnot s hs)
        exact hgood.trans hmem_iff
      let K := Kolmogorov.timeBoundedNat (fun n => p.eval n) x
      have hK_le : K ≤ m + c := hxm ▸ Kolmogorov.timeBoundedNat_le_length_add (hp x.length)
      let test (s : ℕ) : Bool := A (BitString.binaryWord k s ++ x, R m)
      have htest_K : test K = true := (hcorr K (by omega)).mpr le_rfl
      have hfind_eq : (List.range (m + c + 1)).find? test = some K := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨htest_K, K, by simp; omega, by simp, fun j hj => ?_⟩
        simp only [List.getElem_range]
        by_contra htrue
        simp only [Bool.not_eq_true'] at htrue
        have hle := (hcorr j (by omega)).mp (Bool.eq_true_of_not_eq_false htrue)
        omega
      have hHx : H x = K := by
        simp only [H, hxm]
        change ((List.range (m + c + 1)).find? test).getD 0 = K
        rw [hfind_eq]
        rfl
      exact hne hHx
    have hfalse_le :
        ((BitString.uniformList m).map fun x =>
          decide (H x = Kolmogorov.timeBoundedNat (fun n => p.eval n) x)) false ≤
        (2 ^ k : ℝ≥0∞) * ((R m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      let failSet : Set (List Bool) :=
        (fun x => decide (H x = Kolmogorov.timeBoundedNat (fun n => p.eval n) x)) ⁻¹' {false}
      have hpre :
          failSet ∩ (BitString.uniformList m).support ⊆
          ⋃ s ∈ Finset.range (m + c + 1),
            {x : List Bool | BitString.binaryWord k s ++ x ∈ errZ} := by
        rintro x ⟨hx, hsupp⟩
        apply hbad_sub
        refine ⟨BitString.length_of_mem_support_uniformList hsupp, ?_⟩
        simpa [failSet, Set.mem_preimage, Set.mem_singleton_iff] using hx
      have hstep1 :
          (BitString.uniformList m).toOuterMeasure failSet ≤
          ∑ s ∈ Finset.range (m + c + 1),
            (BitString.uniformList m).toOuterMeasure
              {x : List Bool | BitString.binaryWord k s ++ x ∈ errZ} :=
        (PMF.toOuterMeasure_mono _ hpre).trans (MeasureTheory.measure_biUnion_finset_le _ _)
      have hstep2 :
          (2 ^ k : ℝ≥0∞)⁻¹ *
            ∑ s ∈ Finset.range (m + c + 1),
              (BitString.uniformList m).toOuterMeasure
                {x : List Bool | BitString.binaryWord k s ++ x ∈ errZ} ≤
          (BitString.uniformList N).toOuterMeasure errZ := by
        rw [Finset.mul_sum, ← hkm, toOuterMeasure_uniformList_add k m errZ]
        have hsum_eq :
            ∑ s ∈ Finset.range (m + c + 1),
              (2 ^ k : ℝ≥0∞)⁻¹ *
                (BitString.uniformList m).toOuterMeasure
                  {x : List Bool | BitString.binaryWord k s ++ x ∈ errZ} =
            ∑ s ∈ Finset.range (m + c + 1),
              BitString.uniformList k (BitString.binaryWord k s) *
                (BitString.uniformList m).toOuterMeasure
                  {x : List Bool | BitString.binaryWord k s ++ x ∈ errZ} := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hslt : s < 2 ^ k := by
            have := Finset.mem_range.mp hs; omega
          have hlen : (BitString.binaryWord k s).length = k := BitString.length_binaryWord hslt
          have hprob : BitString.uniformList k (BitString.binaryWord k s) = (2 ^ k : ℝ≥0∞)⁻¹ := by
            simpa [Ensemble.uniform_dist, hlen] using
              Ensemble.uniform_apply (BitString.binaryWord k s)
          rw [hprob]
        rw [hsum_eq]
        have hinj : Set.InjOn (BitString.binaryWord k) (Finset.range (m + c + 1) : Set ℕ) := by
          intro a _ b _ hab
          simpa using congrArg BitString.binaryValue hab
        rw [← Finset.sum_image (f := fun u => BitString.uniformList k u *
            (BitString.uniformList m).toOuterMeasure {x | u ++ x ∈ errZ}) hinj]
        exact sum_le_tsum _
      have hstep3 :
          ∑ s ∈ Finset.range (m + c + 1),
            (BitString.uniformList m).toOuterMeasure
              {x : List Bool | BitString.binaryWord k s ++ x ∈ errZ} ≤
          (2 ^ k : ℝ≥0∞) * (BitString.uniformList N).toOuterMeasure errZ := by
        calc ∑ s ∈ Finset.range (m + c + 1),
              (BitString.uniformList m).toOuterMeasure
                {x : List Bool | BitString.binaryWord k s ++ x ∈ errZ}
            = (2 ^ k : ℝ≥0∞) * ((2 ^ k : ℝ≥0∞)⁻¹ *
                ∑ s ∈ Finset.range (m + c + 1),
                  (BitString.uniformList m).toOuterMeasure
                    {x : List Bool | BitString.binaryWord k s ++ x ∈ errZ}) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
                (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]
          _ ≤ (2 ^ k : ℝ≥0∞) * (BitString.uniformList N).toOuterMeasure errZ :=
              mul_le_mul_of_nonneg_left hstep2 zero_le
      have herr_le : (BitString.uniformList N).toOuterMeasure errZ ≤ ((R m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        simpa only [ktDistProblem, Ensemble.uniform_dist] using hA.error_le N (R m)
      exact hstep1.trans (hstep3.trans (mul_le_mul_of_nonneg_left herr_le zero_le))
    have hfalse_real :
        (((BitString.uniformList m).map fun x =>
          decide (H x = Kolmogorov.timeBoundedNat (fun n => p.eval n) x)) false).toReal ≤
        ((2 ^ k : ℕ) : ℝ) / ((R m + 1 : ℕ) : ℝ) := by
      have hne_top : (2 ^ k : ℝ≥0∞) * ((R m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
          (ENNReal.inv_ne_top.mpr ((Nat.cast_ne_zero (R := ℝ≥0∞)).mpr (Nat.succ_ne_zero _)))
      have h := ENNReal.toReal_mono hne_top hfalse_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ← div_eq_mul_inv] at h
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    have hlt_inv : ((2 ^ k : ℕ) : ℝ) / ((R m + 1 : ℕ) : ℝ) < 1 / ((q.eval m : ℕ) : ℝ) := by
      have hqR : (0 : ℝ) < (q.eval m : ℕ) := Nat.cast_pos.mpr (hq_pos m)
      have hRpos : (0 : ℝ) < (R m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      rw [div_lt_div_iff₀ hRpos hqR, one_mul]
      have h2k : 2 ^ k ≤ 2 * (N + c + 1) := two_pow_ktPrefixLen_le N
      have hnat : 2 ^ k * q.eval m < R m + 1 := by
        have hle_mul : 2 ^ k * q.eval m ≤ (2 * N + 2 * c + 2) * q.eval m :=
          Nat.mul_le_mul_right _ (by omega)
        have hR_eq : R m = 2 * ((2 * N + 2 * c + 2) * q.eval m) := by
          dsimp only [R, N]; ring
        have hpos_rhs : 0 < (2 * N + 2 * c + 2) * q.eval m :=
          Nat.mul_pos (by omega) (hq_pos m)
        omega
      exact_mod_cast hnat
    rw [Probability.PMF.toReal_true_eq_one_sub]
    linarith
  obtain ⟨m, hm1, hm_le⟩ := ((eventually_ge_atTop 1).and (hhard H hH_poly)).exists
  exact not_lt_of_ge hm_le (hsucc_gt m hm1)

/-- If a one-way function exists, then there exists a distributional problem lying in both
`DistNP` and `SampNP` (under the uniform ensemble) that has no polynomial-time heuristic scheme. -/
theorem exists_distNP_inter_sampNP_not_mem_HeurP_of_exists_oneWay
    (h : ∃ f : List Bool → List Bool, OneWay f) :
    ∃ L : DistProblem, L ∈ DistNP ∧ L ∈ SampNP ∧ L ∉ HeurP := by
  obtain ⟨p, hp, hhard⟩ := exists_mildlyHardOnAverage_of_exists_oneWay h
  refine ⟨ktDistProblem p, ktDistProblem_mem_DistNP p, ktDistProblem_mem_SampNP p, fun hHeur => ?_⟩
  exact not_mildlyHardOnAverageDet_of_mem_HeurP_ktDistProblem hp hHeur
    (hhard (fun _ => le_rfl)).mildlyHardOnAverageDet

/-- Existence of one-way functions refutes `DistNP ⊆ HeurP`. -/
theorem not_DistNP_subset_HeurP_of_exists_oneWay
    (h : ∃ f : List Bool → List Bool, OneWay f) : ¬ DistNP ⊆ HeurP := fun hsub => by
  obtain ⟨L, hDist, -, hnot⟩ := exists_distNP_inter_sampNP_not_mem_HeurP_of_exists_oneWay h
  exact hnot (hsub hDist)

/-- Existence of one-way functions refutes `SampNP ⊆ HeurP`. -/
theorem not_SampNP_subset_HeurP_of_exists_oneWay
    (h : ∃ f : List Bool → List Bool, OneWay f) : ¬ SampNP ⊆ HeurP := fun hsub => by
  obtain ⟨L, -, hSamp, hnot⟩ := exists_distNP_inter_sampNP_not_mem_HeurP_of_exists_oneWay h
  exact hnot (hsub hSamp)

/-- Existence of one-way functions refutes `DistNP ⊆ AvgP`. -/
theorem not_DistNP_subset_AvgP_of_exists_oneWay
    (h : ∃ f : List Bool → List Bool, OneWay f) : ¬ DistNP ⊆ AvgP :=
  fun hsub => not_DistNP_subset_HeurP_of_exists_oneWay h (hsub.trans AvgP_subset_HeurP)

/-- Existence of one-way functions refutes `SampNP ⊆ AvgP`. -/
theorem not_SampNP_subset_AvgP_of_exists_oneWay
    (h : ∃ f : List Bool → List Bool, OneWay f) : ¬ SampNP ⊆ AvgP :=
  fun hsub => not_SampNP_subset_HeurP_of_exists_oneWay h (hsub.trans AvgP_subset_HeurP)

end OneWayAverageCase

/-! ### : Two-party interactive key agreement and one-way functions -/

/-- Encoding of an interactive key-agreement transcript: a framed list of binary message words. -/
abbrev encTranscript : List (List Bool) ↪ List Bool :=
  encList encBits

/-- Encoding of `(1ⁿ, coins, history)` for local party computations: unary security parameter
(framed), local coin string as bits (framed), and message transcript via `encTranscript`. -/
abbrev encRoundInput : ℕ × List Bool × List (List Bool) ↪ List Bool :=
  encPair encUnary (encPair encBits encTranscript)

/-- Encoding of `(1ⁿ, rA, rB)` for joint transcript execution: unary security parameter (framed),
Alice's coin string (framed), and Bob's coin string. -/
abbrev encTranscriptInput : ℕ × List Bool × List Bool ↪ List Bool :=
  encPair encUnary (encPair encBits encBits)

/-- A two-party interactive key-agreement protocol over bit strings.
At security parameter `n`, Alice draws `aliceCoinLen n` fair coins `rA` and Bob draws
`bobCoinLen n` fair coins `rB`; they alternate sending messages for `rounds n` rounds
(Alice on even rounds, Bob on odd rounds) with each message of length at most `msgLenBound n`,
and then locally derive keys from their own coins and the resulting public transcript. -/
structure TwoPartyKeyAgreement where
  /-- Number of random coins drawn by Alice at security parameter `n`. -/
  aliceCoinLen : ℕ → ℕ
  /-- Number of random coins drawn by Bob at security parameter `n`. -/
  bobCoinLen : ℕ → ℕ
  /-- Number of interactive communication rounds at security parameter `n`. -/
  rounds : ℕ → ℕ
  /-- Alice's deterministic next-message function given `(n, rA, history)`. -/
  aliceMsg : ℕ → List Bool → List (List Bool) → List Bool
  /-- Bob's deterministic next-message function given `(n, rB, history)`. -/
  bobMsg : ℕ → List Bool → List (List Bool) → List Bool
  /-- Alice's deterministic key derivation given `(n, rA, transcript)`. -/
  aliceKey : ℕ → List Bool → List (List Bool) → List Bool
  /-- Bob's deterministic key derivation given `(n, rB, transcript)`. -/
  bobKey : ℕ → List Bool → List (List Bool) → List Bool
  /-- Uniform upper bound on each individual message length at security parameter `n`. -/
  msgLenBound : ℕ → ℕ
  /-- Every message sent by Alice has length at most `msgLenBound n`. -/
  length_aliceMsg_le : ∀ n rA hist, (aliceMsg n rA hist).length ≤ msgLenBound n
  /-- Every message sent by Bob has length at most `msgLenBound n`. -/
  length_bobMsg_le : ∀ n rB hist, (bobMsg n rB hist).length ≤ msgLenBound n

namespace TwoPartyKeyAgreement

/-- Uniform polynomial-time efficiency of all schedules, next-message functions, and key
derivations of a two-party interactive key-agreement protocol. -/
structure IsPolyTime (P : TwoPartyKeyAgreement) : Prop where
  /-- Alice's coin length is computable in unary polynomial time. -/
  aliceCoinLen_poly : ComputableInPolyTime P.aliceCoinLen encUnary encUnary
  /-- Bob's coin length is computable in unary polynomial time. -/
  bobCoinLen_poly : ComputableInPolyTime P.bobCoinLen encUnary encUnary
  /-- The round count is computable in unary polynomial time. -/
  rounds_poly : ComputableInPolyTime P.rounds encUnary encUnary
  /-- The per-message length bound is computable in unary polynomial time. -/
  msgLenBound_poly : ComputableInPolyTime P.msgLenBound encUnary encUnary
  /-- Alice's next-message function is computable in polynomial time. -/
  aliceMsg_poly : ComputableInPolyTime
    (fun q : ℕ × List Bool × List (List Bool) => P.aliceMsg q.1 q.2.1 q.2.2)
    encRoundInput encBits
  /-- Bob's next-message function is computable in polynomial time. -/
  bobMsg_poly : ComputableInPolyTime
    (fun q : ℕ × List Bool × List (List Bool) => P.bobMsg q.1 q.2.1 q.2.2)
    encRoundInput encBits
  /-- Alice's key derivation is computable in polynomial time. -/
  aliceKey_poly : ComputableInPolyTime
    (fun q : ℕ × List Bool × List (List Bool) => P.aliceKey q.1 q.2.1 q.2.2)
    encRoundInput encBits
  /-- Bob's key derivation is computable in polynomial time. -/
  bobKey_poly : ComputableInPolyTime
    (fun q : ℕ × List Bool × List (List Bool) => P.bobKey q.1 q.2.1 q.2.2)
    encRoundInput encBits

/-- One round of interaction: Alice speaks on even round indices, Bob on odd round indices. -/
def roundStep (P : TwoPartyKeyAgreement) (n : ℕ) (rA rB : List Bool)
    (hist : List (List Bool)) (i : ℕ) : List (List Bool) :=
  hist ++ [if i % 2 = 0 then P.aliceMsg n rA hist else P.bobMsg n rB hist]

/-- The transcript produced after the first `k` rounds on local coin strings `rA` and `rB`. -/
def runTranscriptPrefix (P : TwoPartyKeyAgreement) (n : ℕ) (rA rB : List Bool) (k : ℕ) :
    List (List Bool) :=
  (List.range k).foldl (P.roundStep n rA rB) []

/-- The full transcript produced by running all `P.rounds n` rounds on `(rA, rB)`. -/
def runTranscript (P : TwoPartyKeyAgreement) (n : ℕ) (rA rB : List Bool) : List (List Bool) :=
  P.runTranscriptPrefix n rA rB (P.rounds n)

theorem runTranscriptPrefix_zero (P : TwoPartyKeyAgreement) (n : ℕ) (rA rB : List Bool) :
    P.runTranscriptPrefix n rA rB 0 = [] := by
  unfold runTranscriptPrefix
  rfl

theorem runTranscriptPrefix_succ (P : TwoPartyKeyAgreement) (n : ℕ) (rA rB : List Bool) (k : ℕ) :
    P.runTranscriptPrefix n rA rB (k + 1) =
      P.roundStep n rA rB (P.runTranscriptPrefix n rA rB k) k := by
  simp only [runTranscriptPrefix, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

private theorem length_runTranscriptPrefix (P : TwoPartyKeyAgreement) (n : ℕ)
    (rA rB : List Bool) (k : ℕ) : (P.runTranscriptPrefix n rA rB k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runTranscriptPrefix_succ, roundStep, List.length_append, List.length_singleton, ih]

private theorem mem_runTranscriptPrefix_length_le (P : TwoPartyKeyAgreement) (n : ℕ)
    (rA rB : List Bool) : ∀ k, ∀ m ∈ P.runTranscriptPrefix n rA rB k, m.length ≤ P.msgLenBound n
  | 0, _, hm => by simp [runTranscriptPrefix] at hm
  | k + 1, m, hm => by
    rw [runTranscriptPrefix_succ, roundStep, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact mem_runTranscriptPrefix_length_le P n rA rB k m hm
    · split_ifs
      · exact P.length_aliceMsg_le n rA _
      · exact P.length_bobMsg_le n rB _

/-- **Interactive rectangle property (prefix form)**: if two coin pairs `(rA, rB)` and
`(rA', rB')` produce the same `k`-round transcript prefix, then the cross-pair `(rA', rB)`
produces the exact same `k`-round transcript prefix. -/
theorem runTranscriptPrefix_rectangle (P : TwoPartyKeyAgreement) (n : ℕ)
    (rA rB rA' rB' : List Bool) : ∀ k,
    P.runTranscriptPrefix n rA rB k = P.runTranscriptPrefix n rA' rB' k →
    P.runTranscriptPrefix n rA' rB k = P.runTranscriptPrefix n rA rB k
  | 0, _ => rfl
  | k + 1, h => by
    rw [runTranscriptPrefix_succ, runTranscriptPrefix_succ, roundStep, roundStep] at h
    have hlen : (P.runTranscriptPrefix n rA rB k).length =
        (P.runTranscriptPrefix n rA' rB' k).length := by
      rw [length_runTranscriptPrefix, length_runTranscriptPrefix]
    obtain ⟨hpref, hlast⟩ := List.append_inj h hlen
    have hmsg : (if k % 2 = 0 then P.aliceMsg n rA (P.runTranscriptPrefix n rA rB k)
          else P.bobMsg n rB (P.runTranscriptPrefix n rA rB k)) =
        (if k % 2 = 0 then P.aliceMsg n rA' (P.runTranscriptPrefix n rA' rB' k)
          else P.bobMsg n rB' (P.runTranscriptPrefix n rA' rB' k)) :=
      List.cons.inj hlast |>.1
    have ih := runTranscriptPrefix_rectangle P n rA rB rA' rB' k hpref
    rw [runTranscriptPrefix_succ, runTranscriptPrefix_succ, roundStep, roundStep]
    congr 1
    by_cases heven : k % 2 = 0
    · simp only [heven, ↓reduceIte] at hmsg ⊢
      congr 1
      calc P.aliceMsg n rA' (P.runTranscriptPrefix n rA' rB k)
          = P.aliceMsg n rA' (P.runTranscriptPrefix n rA' rB' k) := by rw [ih, hpref]
        _ = P.aliceMsg n rA (P.runTranscriptPrefix n rA rB k) := hmsg.symm
    · simp only [heven, ↓reduceIte] at hmsg ⊢
      rw [ih]

/-- **Interactive rectangle property**: if `(rA, rB)` and `(rA', rB')` produce the same full
transcript, then `(rA', rB)` produces that exact same transcript. -/
theorem runTranscript_rectangle (P : TwoPartyKeyAgreement) (n : ℕ) (rA rB rA' rB' : List Bool)
    (h : P.runTranscript n rA rB = P.runTranscript n rA' rB') :
    P.runTranscript n rA' rB = P.runTranscript n rA rB :=
  P.runTranscriptPrefix_rectangle n rA rB rA' rB' (P.rounds n) h

/-- Running all rounds of a polynomial-time two-party protocol computes the transcript in
polynomial time. -/
theorem IsPolyTime.computableInPolyTime_runTranscript {P : TwoPartyKeyAgreement}
    (hP : P.IsPolyTime) :
    ComputableInPolyTime
      (fun q : ℕ × List Bool × List Bool => P.runTranscript q.1 q.2.1 q.2.2)
      encTranscriptInput encTranscript := by
  have hrounds : ComputableInPolyTime (fun q : ℕ × List Bool × List Bool => P.rounds q.1)
      encTranscriptInput encUnary :=
    hP.rounds_poly.comp (ComputableInPolyTime.fst encUnary (encPair encBits encBits))
  have hbound : ComputableInPolyTime
      (fun q : ℕ × List Bool × List Bool => P.rounds q.1 * (2 * P.msgLenBound q.1 + 1))
      encTranscriptInput encUnary := by
    have hm := hP.msgLenBound_poly.comp
      (ComputableInPolyTime.fst encUnary (encPair encBits encBits))
    fun_prop
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ =>
        P.roundStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair (encPair encTranscriptInput encTranscript) encUnary) encTranscript := by
    let E := encPair (encPair encTranscriptInput encTranscript) encUnary
    have hpar : ComputableInPolyTime
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ => p.1.1)
        E encTranscriptInput :=
      (ComputableInPolyTime.fst encTranscriptInput encTranscript).comp
        (ComputableInPolyTime.fst (encPair encTranscriptInput encTranscript) encUnary)
    have hhist : ComputableInPolyTime
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ => p.1.2)
        E encTranscript :=
      (ComputableInPolyTime.snd encTranscriptInput encTranscript).comp
        (ComputableInPolyTime.fst (encPair encTranscriptInput encTranscript) encUnary)
    have hi : ComputableInPolyTime
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ => p.2) E encUnary :=
      ComputableInPolyTime.snd (encPair encTranscriptInput encTranscript) encUnary
    have hn : ComputableInPolyTime
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ => p.1.1.1) E encUnary :=
      (ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hpar
    have hrA : ComputableInPolyTime
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ => p.1.1.2.1) E encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp
        ((ComputableInPolyTime.snd encUnary (encPair encBits encBits)).comp hpar)
    have hrB : ComputableInPolyTime
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ => p.1.1.2.2) E encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp
        ((ComputableInPolyTime.snd encUnary (encPair encBits encBits)).comp hpar)
    have hAmsg : ComputableInPolyTime
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ =>
          P.aliceMsg p.1.1.1 p.1.1.2.1 p.1.2) E encBits :=
      hP.aliceMsg_poly.comp (hn.prod (hrA.prod hhist))
    have hBmsg : ComputableInPolyTime
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ =>
          P.bobMsg p.1.1.1 p.1.1.2.2 p.1.2) E encBits :=
      hP.bobMsg_poly.comp (hn.prod (hrB.prod hhist))
    have hcond : ComputableInPolyTime
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ => decide (p.2 % 2 = 0))
        E encBool := by
      have hmod : ComputableInPolyTime
          (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ => p.2 % 2) E encUnary :=
        ComputableInPolyTime.unary_mod.comp (hi.prod (ComputableInPolyTime.const 2))
      exact ComputableInPolyTime.unary_eq' hmod (ComputableInPolyTime.const 0)
    have hmsg : ComputableInPolyTime
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ =>
          if p.2 % 2 = 0 then P.aliceMsg p.1.1.1 p.1.1.2.1 p.1.2
          else P.bobMsg p.1.1.1 p.1.1.2.2 p.1.2) E encBits :=
      ComputableInPolyTime.ite_decide hcond hAmsg hBmsg
    have hsingle : ComputableInPolyTime
        (fun p : ((ℕ × List Bool × List Bool) × List (List Bool)) × ℕ =>
          [if p.2 % 2 = 0 then P.aliceMsg p.1.1.1 p.1.1.2.1 p.1.2
           else P.bobMsg p.1.1.1 p.1.1.2.2 p.1.2]) E encTranscript :=
      (ComputableInPolyTime.cons encBits).comp (hmsg.prod (ComputableInPolyTime.const []))
    exact (ComputableInPolyTime.listAppend encBits).comp (hhist.prod hsingle)
  exact ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encTranscript)
    (encL := encList encUnary) (encP := encTranscriptInput)
    ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hrounds)
    (ComputableInPolyTime.const [])
    hstep
    hbound.polyBounded
    (fun q i hi => by
      have hi' : i ≤ P.rounds q.1 := by simpa using hi
      have htake : (List.range (P.rounds q.1)).take i = List.range i := by
        apply List.ext_getElem (by simp [Nat.min_eq_left hi'])
        intro j hj _
        simp
      rw [htake]
      have hle := Turing.MultiTapeTM.length_encList_le encBits
        (P.runTranscriptPrefix q.1 q.2.1 q.2.2 i) (b := P.msgLenBound q.1)
        (fun m hm => P.mem_runTranscriptPrefix_length_le q.1 q.2.1 q.2.2 i m hm)
      rw [length_runTranscriptPrefix] at hle
      exact hle.trans (Nat.mul_le_mul_right _ hi'))

/-- The honest `KeyExchange` execution law induced by a two-party interactive protocol. -/
noncomputable def toKeyExchange (P : TwoPartyKeyAgreement) :
    KeyExchange (List (List Bool)) (fun _ => List Bool) where
  execute n := do
    let rA ← BitString.uniformList (P.aliceCoinLen n)
    let rB ← BitString.uniformList (P.bobCoinLen n)
    let t := P.runTranscript n rA rB
    return { transcript := t, aliceKey := P.aliceKey n rA t, bobKey := P.bobKey n rB t }

/-- Fair-coin `ProbComp` honest execution of a two-party interactive protocol. -/
noncomputable def executeProb (P : TwoPartyKeyAgreement) (n : ℕ) :
    ProbComp (KeyExchange.Outcome (List (List Bool)) (fun _ => List Bool)) := do
  let rA ← BitString.sampleList (P.aliceCoinLen n)
  let rB ← BitString.sampleList (P.bobCoinLen n)
  let t := P.runTranscript n rA rB
  return { transcript := t, aliceKey := P.aliceKey n rA t, bobKey := P.bobKey n rB t }

/-- The fair-coin honest execution `executeProb` has exact law `toKeyExchange.execute`. -/
theorem eval_executeProb (P : TwoPartyKeyAgreement) (n : ℕ) :
    ProbComp.eval (P.executeProb n) = P.toKeyExchange.execute n := by
  simp only [executeProb, toKeyExchange, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList]
  rfl

open scoped KeyExchange in
/-- Honest execution of a polynomial-time two-party protocol is uniform strict PPT. -/
theorem IsPolyTime.isPPTOn_executeProb {P : TwoPartyKeyAgreement} (hP : P.IsPolyTime) :
    IsPPTOn encUnary (KeyExchange.encOutcome encTranscript (fun _ => encBits)) P.executeProb := by
  have hrun := hP.computableInPolyTime_runTranscript
  have hA := hP.aliceKey_poly
  have hB := hP.bobKey_poly
  have hfst1 : ComputableInPolyTime Prod.fst (encPair encUnary encBits) encUnary := .fst _ _
  have hpost : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        let t := P.runTranscript q.1.1 q.1.2 q.2
        ({ transcript := t
           aliceKey := P.aliceKey q.1.1 q.1.2 t
           bobKey := P.bobKey q.1.1 q.2 t } :
          KeyExchange.Outcome (List (List Bool)) (fun _ => List Bool)))
      (encPair (encPair encUnary encBits) encBits)
      (KeyExchange.encOutcome encTranscript (fun _ => encBits)) := by
    let E := encPair (encPair encUnary encBits) encBits
    have hn : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.1.1) E encUnary :=
      hfst1.comp (.fst _ _)
    have hrA : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.1.2) E encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _)
    have hrB : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.2) E encBits :=
      .snd _ _
    have ht : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool => P.runTranscript q.1.1 q.1.2 q.2) E encTranscript :=
      hrun.comp (hn.prod (hrA.prod hrB))
    have hkA : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool =>
          P.aliceKey q.1.1 q.1.2 (P.runTranscript q.1.1 q.1.2 q.2)) E encBits :=
      hA.comp (hn.prod (hrA.prod ht))
    have hkB : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool =>
          P.bobKey q.1.1 q.2 (P.runTranscript q.1.1 q.1.2 q.2)) E encBits :=
      hB.comp (hn.prod (hrB.prod ht))
    exact KeyExchange.encOutcome_mk_polyTime encTranscript (fun _ => encBits) ht hkA hkB
  exact hP.aliceCoinLen_poly.sampleList.bind_with
    ((hP.bobCoinLen_poly.comp hfst1).sampleList.bind_with hpost.isPPTOn)

/-- **Key recovery from transcript preimage**: for a correct two-party key-agreement protocol,
if `(rA', rB')` produces the same transcript as `(rA, rB)` (with valid coin lengths), then
Alice's key derivation on `(rA', t)` recovers Alice's actual shared key on `(rA, t)`. -/
theorem aliceKey_eq_of_runTranscript_eq {P : TwoPartyKeyAgreement}
    (hcorr : P.toKeyExchange.Correct) {n : ℕ} {rA rB rA' rB' : List Bool}
    (hrA : rA.length = P.aliceCoinLen n) (hrB : rB.length = P.bobCoinLen n)
    (hrA' : rA'.length = P.aliceCoinLen n)
    (heq : P.runTranscript n rA' rB' = P.runTranscript n rA rB) :
    P.aliceKey n rA' (P.runTranscript n rA rB) = P.aliceKey n rA (P.runTranscript n rA rB) := by
  have hrect : P.runTranscript n rA' rB = P.runTranscript n rA rB :=
    P.runTranscript_rectangle n rA rB rA' rB' heq.symm
  have hmem₁ : ({ transcript := P.runTranscript n rA rB
                  aliceKey := P.aliceKey n rA (P.runTranscript n rA rB)
                  bobKey := P.bobKey n rB (P.runTranscript n rA rB) } :
      KeyExchange.Outcome (List (List Bool)) (fun _ => List Bool)) ∈
      (P.toKeyExchange.execute n).support := by
    simp only [toKeyExchange, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, BitString.mem_support_uniformList_iff]
    exact ⟨rA, hrA, rB, hrB, rfl⟩
  have hmem₂ : ({ transcript := P.runTranscript n rA' rB
                  aliceKey := P.aliceKey n rA' (P.runTranscript n rA' rB)
                  bobKey := P.bobKey n rB (P.runTranscript n rA' rB) } :
      KeyExchange.Outcome (List (List Bool)) (fun _ => List Bool)) ∈
      (P.toKeyExchange.execute n).support := by
    simp only [toKeyExchange, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, BitString.mem_support_uniformList_iff]
    exact ⟨rA', hrA', rB, hrB, rfl⟩
  have h1 : P.aliceKey n rA (P.runTranscript n rA rB) = P.bobKey n rB (P.runTranscript n rA rB) :=
    hcorr n _ hmem₁
  have h2 : P.aliceKey n rA' (P.runTranscript n rA' rB) =
      P.bobKey n rB (P.runTranscript n rA' rB) :=
    hcorr n _ hmem₂
  rw [hrect] at h2
  exact h2.trans h1.symm

/-- A two-party interactive key-agreement protocol is secure when its algorithms run in uniform
polynomial time, Alice and Bob always agree on the derived key, and the key is computationally
indistinguishable from a uniform `n`-bit string given the transcript. -/
structure IsSecure (P : TwoPartyKeyAgreement) : Prop where
  /-- All protocol algorithms and schedules are computable in polynomial time. -/
  polyTime : P.IsPolyTime
  /-- Alice and Bob derive identical keys on every honest execution. -/
  correct : P.toKeyExchange.Correct
  /-- The derived key is indistinguishable from a uniform `n`-bit key to every PPT eavesdropper. -/
  eavSecure : P.toKeyExchange.EavSecureBits encTranscript

/-! #### Transcript one-way function construction -/

private def padTo (k : ℕ) (w : List Bool) : List Bool :=
  (w ++ List.replicate k false).take k

private theorem length_padTo (k : ℕ) (w : List Bool) : (padTo k w).length = k := by
  simp only [padTo, List.length_take, List.length_append, List.length_replicate]
  omega

private theorem padTo_of_length_eq {k : ℕ} {w : List Bool} (h : w.length = k) :
    padTo k w = w := by
  simp only [padTo, ← h, List.take_left]

/-- Input-length schedule `m(n) = aliceCoinLen n + bobCoinLen n + n + 1 ≥ n + 1` for reindexing
the transcript map into a one-way function on all bit strings. -/
def coinSchedule (P : TwoPartyKeyAgreement) (n : ℕ) : ℕ :=
  P.aliceCoinLen n + P.bobCoinLen n + n + 1

private def extractAlice (P : TwoPartyKeyAgreement) (n : ℕ) (x : List Bool) : List Bool :=
  padTo (P.aliceCoinLen n) (x.take (P.aliceCoinLen n))

private def extractBob (P : TwoPartyKeyAgreement) (n : ℕ) (x : List Bool) : List Bool :=
  padTo (P.bobCoinLen n) ((x.drop (P.aliceCoinLen n)).take (P.bobCoinLen n))

/-- The parameter-indexed transcript map sending a coin tape of length `coinSchedule n` to the
encoded public transcript. -/
def transcriptCore (P : TwoPartyKeyAgreement) (n : ℕ) (x : List Bool) : List Bool :=
  encTranscript (P.runTranscript n (P.extractAlice n x) (P.extractBob n x))

/-- The candidate one-way function built by reindexing the transcript map of `P` across all
input lengths. -/
def transcriptOWF (P : TwoPartyKeyAgreement) : List Bool → List Bool :=
  OneWayReindex.reindex P.coinSchedule P.transcriptCore

private theorem IsPolyTime.computableInPolyTime_coinSchedule {P : TwoPartyKeyAgreement}
    (hP : P.IsPolyTime) : ComputableInPolyTime P.coinSchedule encUnary encUnary := by
  have ha := hP.aliceCoinLen_poly
  have hb := hP.bobCoinLen_poly
  unfold coinSchedule
  fun_prop

private theorem IsPolyTime.computableInPolyTime_extractAlice {P : TwoPartyKeyAgreement}
    (hP : P.IsPolyTime) :
    ComputableInPolyTime (fun p : ℕ × List Bool => P.extractAlice p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have ha := hP.aliceCoinLen_poly.comp (ComputableInPolyTime.fst encUnary encBits)
  have hx := ComputableInPolyTime.snd encUnary encBits
  unfold extractAlice padTo
  exact ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsTakeWithInput hx ha)
      ((ComputableInPolyTime.bitsReplicate false).comp ha)) ha

private theorem IsPolyTime.computableInPolyTime_extractBob {P : TwoPartyKeyAgreement}
    (hP : P.IsPolyTime) :
    ComputableInPolyTime (fun p : ℕ × List Bool => P.extractBob p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have ha := hP.aliceCoinLen_poly.comp (ComputableInPolyTime.fst encUnary encBits)
  have hb := hP.bobCoinLen_poly.comp (ComputableInPolyTime.fst encUnary encBits)
  have hx := ComputableInPolyTime.snd encUnary encBits
  unfold extractBob padTo
  exact ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hx ha) hb)
      ((ComputableInPolyTime.bitsReplicate false).comp hb)) hb

private theorem IsPolyTime.computableInPolyTime_transcriptCore {P : TwoPartyKeyAgreement}
    (hP : P.IsPolyTime) :
    ComputableInPolyTime (fun p : ℕ × List Bool => P.transcriptCore p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hrun := hP.computableInPolyTime_runTranscript
  have hrA := hP.computableInPolyTime_extractAlice
  have hrB := hP.computableInPolyTime_extractBob
  have ht : ComputableInPolyTime
      (fun p : ℕ × List Bool => P.runTranscript p.1 (P.extractAlice p.1 p.2) (P.extractBob p.1 p.2))
      (encPair encUnary encBits) encTranscript :=
    hrun.comp ((ComputableInPolyTime.fst encUnary encBits).prod (hrA.prod hrB))
  exact ht.encoding_comp

/-- Key-guessing adversary built from a transcript inverter `A`: invert the encoded transcript and
run Alice's local key derivation on the recovered Alice coin string. -/
private noncomputable def inverterToKeyGuesser (P : TwoPartyKeyAgreement) (A : Inverter) :
    KeyExchange.KeyGuesser (List (List Bool)) (fun _ => List Bool) :=
  fun n t => do
    let cand ← A n (encTranscript t)
    return P.aliceKey n (P.extractAlice n (cand.take (P.coinSchedule n))) t

/-- Eavesdropper built from a transcript inverter `A`: recover a candidate key via
`inverterToKeyGuesser` and compare it with the challenge key. -/
private noncomputable def inverterToEavesdropper (P : TwoPartyKeyAgreement) (A : Inverter) :
    KeyExchange.Eavesdropper (List (List Bool)) (fun _ => List Bool) :=
  fun n view => do
    let guess ← P.inverterToKeyGuesser A n view.transcript
    return guess == view.key

private theorem isPPT_inverterToKeyGuesser {P : TwoPartyKeyAgreement} (hP : P.IsPolyTime)
    {A : Inverter} (hA : IsPPT encBits A) :
    (P.inverterToKeyGuesser A).IsPPT encTranscript (fun _ => encBits) := by
  have hprep : ComputableInPolyTime
      (fun q : ℕ × List (List Bool) => (q.1, encTranscript q.2))
      (encPair encUnary encTranscript) (encPair encUnary encBits) :=
    (ComputableInPolyTime.fst encUnary encTranscript).prod
      (ComputableInPolyTime.snd encUnary encTranscript).encoding_comp
  have hcand : IsPPTOn (encPair encUnary encTranscript) encBits
      (fun q : ℕ × List (List Bool) => A q.1 (encTranscript q.2)) :=
    hA.on.preprocess hprep
  have hsched := hP.computableInPolyTime_coinSchedule
  have hexA := hP.computableInPolyTime_extractAlice
  have hkey := hP.aliceKey_poly
  let E := encPair (encPair encUnary encTranscript) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool => p.1.1) E encUnary :=
    (ComputableInPolyTime.fst encUnary encTranscript).comp (.fst _ _)
  have ht : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool => p.1.2) E encTranscript :=
    (ComputableInPolyTime.snd encUnary encTranscript).comp (.fst _ _)
  have hc : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool => p.2) E encBits :=
    .snd _ _
  have htake : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool => p.2.take (P.coinSchedule p.1.1)) E encBits :=
    ComputableInPolyTime.bitsTakeWithInput hc (hsched.comp hn)
  have hrA : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool =>
        P.extractAlice p.1.1 (p.2.take (P.coinSchedule p.1.1))) E encBits :=
    hexA.comp (hn.prod htake)
  have hout : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool =>
        encBits (P.aliceKey p.1.1 (P.extractAlice p.1.1 (p.2.take (P.coinSchedule p.1.1))) p.1.2))
      (encPair (encPair encUnary encTranscript) encBits) encBits :=
    hkey.comp (hn.prod (hrA.prod ht))
  have hbind : IsPPTOn (encPair encUnary encTranscript) encBits
      (fun q : ℕ × List (List Bool) => do
        let cand ← A q.1 (encTranscript q.2)
        pure (encBits
          (P.aliceKey q.1 (P.extractAlice q.1 (cand.take (P.coinSchedule q.1))) q.2))) :=
    hcand.bind_with hout.isPPTOn
  exact hbind.congr fun q => by
    simp only [inverterToKeyGuesser, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]

open scoped KeyExchange in
private theorem isPPT_inverterToEavesdropper {P : TwoPartyKeyAgreement} (hP : P.IsPolyTime)
    {A : Inverter} (hA : IsPPT encBits A) :
    (P.inverterToEavesdropper A).IsPPT encTranscript (fun _ => encBits) := by
  have hguesser := isPPT_inverterToKeyGuesser hP hA
  have hprep : ComputableInPolyTime
      (fun q : ℕ × KeyExchange.View (List (List Bool)) (fun _ => List Bool) =>
        (q.1, q.2.transcript))
      (KeyExchange.encEavInput encTranscript (fun _ => encBits))
      (encPair encUnary encTranscript) :=
    (ComputableInPolyTime.fst encUnary _).prod
      (KeyExchange.encView_transcript_polyTime encTranscript (fun _ => encBits) (.snd _ _))
  have hguess : IsPPTOn (KeyExchange.encEavInput encTranscript (fun _ => encBits)) encBits
      (fun q => P.inverterToKeyGuesser A q.1 q.2.transcript) :=
    (hguesser.preprocess hprep).congr fun q => by
      simp only [ProbComp.eval_map]
      exact PMF.map_id _
  let E := encPair (KeyExchange.encEavInput encTranscript (fun _ => encBits)) encBits
  have hkey : ComputableInPolyTime
      (fun p : (ℕ × KeyExchange.View (List (List Bool)) (fun _ => List Bool)) × List Bool =>
        p.1.2.key) E encBits :=
    KeyExchange.encView_key_polyTime encTranscript (fun _ => encBits)
      ((ComputableInPolyTime.snd encUnary _).comp (.fst _ _))
  have hcmp : ComputableInPolyTime
      (fun p : (ℕ × KeyExchange.View (List (List Bool)) (fun _ => List Bool)) × List Bool =>
        p.2 == p.1.2.key) E encBool :=
    ComputableInPolyTime.beq (.snd _ _) hkey
  exact hguess.bind_with hcmp.isPPTOn

private theorem familyInversionGame_le_anonKEGame {P : TwoPartyKeyAgreement}
    (hcorr : P.toKeyExchange.Correct) (A : Inverter) (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame P.coinSchedule P.transcriptCore A n)) ≤
    Game.succProbability (P.toKeyExchange.anonKEGame (P.inverterToKeyGuesser A) n) := by
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  unfold OneWayReindex.familyInversionGame KeyExchange.anonKEGame Game.withSetup toKeyExchange
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  have hsplit : P.coinSchedule n = P.aliceCoinLen n + (P.bobCoinLen n + (n + 1)) := by
    unfold coinSchedule; omega
  conv_lhs => rw [hsplit]
  rw [BitString.uniformList_add, PMF.bind_bind]
  refine PMF.bind_apply_mono_on_support _ true fun rA hrA => ?_
  have hrA_len : rA.length = P.aliceCoinLen n := BitString.length_of_mem_support_uniformList hrA
  rw [PMF.bind_map, BitString.uniformList_add, PMF.bind_bind]
  refine PMF.bind_apply_mono_on_support _ true fun rB hrB => ?_
  have hrB_len : rB.length = P.bobCoinLen n := BitString.length_of_mem_support_uniformList hrB
  rw [PMF.bind_map]
  simp only [Function.comp_def, ← hsplit]
  have hconst :
      (BitString.uniformList (n + 1)).bind (fun rest =>
        (ProbComp.eval (A n (P.transcriptCore n (rA ++ (rB ++ rest))))).bind fun cand =>
          PMF.pure (P.transcriptCore n (cand.take (P.coinSchedule n)) ==
            P.transcriptCore n (rA ++ (rB ++ rest)))) =
      (ProbComp.eval (A n (encTranscript (P.runTranscript n rA rB)))).bind fun cand =>
        PMF.pure (P.transcriptCore n (cand.take (P.coinSchedule n)) ==
          encTranscript (P.runTranscript n rA rB)) := by
    refine (PMF.bind_congr_on_support _ _ _ fun rest _ => ?_).trans (PMF.bind_const _ _)
    have hA_eq : P.extractAlice n (rA ++ (rB ++ rest)) = rA := by
      simp only [extractAlice, ← hrA_len, List.take_left]
      exact padTo_of_length_eq rfl
    have hB_eq : P.extractBob n (rA ++ (rB ++ rest)) = rB := by
      simp only [extractBob, ← hrA_len, List.drop_left, ← hrB_len, List.take_left]
      exact padTo_of_length_eq rfl
    simp only [transcriptCore, hA_eq, hB_eq]
  rw [hconst]
  simp only [inverterToKeyGuesser, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine PMF.bind_apply_mono_on_support _ true fun cand _ => ?_
  simp only [PMF.pure_apply]
  by_cases hwin :
      P.transcriptCore n (cand.take (P.coinSchedule n)) ==
        encTranscript (P.runTranscript n rA rB)
  · have heq_enc : P.transcriptCore n (cand.take (P.coinSchedule n)) =
        encTranscript (P.runTranscript n rA rB) := beq_iff_eq.mp hwin
    have heq_t : P.runTranscript n (P.extractAlice n (cand.take (P.coinSchedule n)))
        (P.extractBob n (cand.take (P.coinSchedule n))) = P.runTranscript n rA rB :=
      encTranscript.injective heq_enc
    have hkey_eq := aliceKey_eq_of_runTranscript_eq hcorr hrA_len hrB_len
      (length_padTo _ _) heq_t
    simp [hwin, extractAlice, hkey_eq]
  · simp [Bool.eq_false_iff.mpr hwin]

private theorem realGame_inverterToEavesdropper_eq_anonKEGame (P : TwoPartyKeyAgreement)
    (A : Inverter) (n : ℕ) :
    P.toKeyExchange.realGame (P.inverterToEavesdropper A) n =
      P.toKeyExchange.anonKEGame (P.inverterToKeyGuesser A) n := by
  simp only [KeyExchange.realGame, KeyExchange.anonKEGame, KeyExchange.realView,
    Game.withSetup, inverterToEavesdropper, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  congr 1; funext outcome
  congr 1; funext guess
  congr 1
  cases h : (guess == outcome.aliceKey)
  · simp [beq_eq_false_iff_ne.mp h]
  · simp [beq_iff_eq.mp h]

private theorem idealGame_inverterToEavesdropper_true_le (P : TwoPartyKeyAgreement)
    (A : Inverter) (n : ℕ) :
    P.toKeyExchange.idealGame (fun n _ => BitString.uniformList n)
      (P.inverterToEavesdropper A) n true ≤ 1 / 2 ^ n := by
  simp only [KeyExchange.idealGame, KeyExchange.idealView, Game.withSetup,
    inverterToEavesdropper, ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_le_on_support _ fun outcome _ => ?_
  rw [PMF.bind_comm]
  refine PMF.bind_apply_le_on_support _ fun guess _ => ?_
  simp only [PMF.bind_apply, PMF.pure_apply, eq_comm (a := true), beq_iff_eq, mul_ite, mul_one,
    mul_zero, tsum_ite_eq']
  exact BitString.uniformList_apply_le n guess

/-- **Key-guessing-secure interactive key agreement implies one-way functions**:
if a polynomial-time correct two-party protocol satisfies `AnonKESecure`, its reindexed
transcript map `P.transcriptOWF` is a strong one-way function. -/
theorem oneWay_transcriptOWF_of_anonKESecure {P : TwoPartyKeyAgreement}
    (hP : P.IsPolyTime) (hcorr : P.toKeyExchange.Correct)
    (hsec : P.toKeyExchange.AnonKESecure encTranscript (fun _ => encBits)) :
    OneWay P.transcriptOWF := by
  refine OneWayReindex.oneWay hP.computableInPolyTime_coinSchedule
    (fun n => by unfold coinSchedule; omega)
    hP.computableInPolyTime_transcriptCore fun A hA => ?_
  exact negligible_of_le (hsec (P.inverterToKeyGuesser A) (isPPT_inverterToKeyGuesser hP hA))
    (fun n => familyInversionGame_le_anonKEGame hcorr A n)

/-- **Eavesdropper-secure interactive key agreement implies one-way functions**:
for any secure two-party interactive key-agreement protocol `P`, its reindexed transcript map
`P.transcriptOWF` is a strong one-way function. -/
theorem IsSecure.oneWay_transcriptOWF {P : TwoPartyKeyAgreement} (hP : P.IsSecure) :
    OneWay P.transcriptOWF := by
  refine OneWayReindex.oneWay hP.polyTime.computableInPolyTime_coinSchedule
    (fun n => by unfold coinSchedule; omega)
    hP.polyTime.computableInPolyTime_transcriptCore fun A hA => ?_
  have hadv := hP.eavSecure (P.inverterToEavesdropper A)
    (isPPT_inverterToEavesdropper hP.polyTime hA)
  refine negligible_of_le (hadv.add (negligible_const_div_two_pow 1)) fun n => ?_
  have hstep1 := familyInversionGame_le_anonKEGame hP.correct A n
  rw [← realGame_inverterToEavesdropper_eq_anonKEGame] at hstep1
  have hideal :
      Game.succProbability (P.toKeyExchange.idealGame (fun n _ => BitString.uniformList n)
        (P.inverterToEavesdropper A) n) ≤ 1 / 2 ^ n := by
    rw [Game.succProbability]
    have hle := idealGame_inverterToEavesdropper_true_le P A n
    have heq_nn : ((1 / (2 : ℝ≥0∞) ^ n)).toNNReal = 1 / (2 : ℝ≥0) ^ n := by
      simp [ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]
    exact (ENNReal.toNNReal_mono (by finiteness) hle).trans_eq heq_nn
  have htri :
      Game.succProbability (P.toKeyExchange.realGame (P.inverterToEavesdropper A) n) ≤
        Game.advantage (P.toKeyExchange.realGame (P.inverterToEavesdropper A) n)
          (P.toKeyExchange.idealGame (fun n _ => BitString.uniformList n)
            (P.inverterToEavesdropper A) n) +
        Game.succProbability (P.toKeyExchange.idealGame (fun n _ => BitString.uniformList n)
          (P.inverterToEavesdropper A) n) := by
    rw [add_comm]
    exact Game.succProbability_le_add_of_advantage_le le_rfl
  simpa only [Pi.add_apply, Nat.cast_one] using
    hstep1.trans (htri.trans (add_le_add le_rfl hideal))

/-- Existential form: every secure two-party interactive key-agreement protocol yields a
strong one-way function. -/
theorem IsSecure.exists_oneWay {P : TwoPartyKeyAgreement} (hP : P.IsSecure) :
    ∃ f : List Bool → List Bool, OneWay f :=
  ⟨P.transcriptOWF, hP.oneWay_transcriptOWF⟩

/-! #### Concrete non-vacuity witness: three-round XOR protocol -/

/-- A concrete three-round two-party protocol using XOR masks:
Alice samples `(k, r) ∈ {0,1}^{2n}` and sends `s = k ⊕ r`; Bob samples `t ∈ {0,1}^n` and
replies `u = s ⊕ t`; Alice sends `w = u ⊕ r`. Alice outputs `k` and Bob outputs `w ⊕ t`.
The protocol is polynomial-time and always agrees on the key, yet fails eavesdropper security
because `w ⊕ (s ⊕ u) = k`. -/
def xorProtocol : TwoPartyKeyAgreement where
  aliceCoinLen n := 2 * n
  bobCoinLen n := n
  rounds _ := 3
  msgLenBound n := n
  aliceMsg n rA hist :=
    if hist.isEmpty then
      (List.zipWith Bool.xor (rA.take n) (rA.drop n)).take n
    else
      (List.zipWith Bool.xor (hist.tail.headD []) (rA.drop n)).take n
  bobMsg n rB hist :=
    (List.zipWith Bool.xor (hist.headD []) rB).take n
  aliceKey n rA _ := rA.take n
  bobKey n rB hist :=
    (List.zipWith Bool.xor (hist.tail.tail.headD []) rB).take n
  length_aliceMsg_le n rA hist := by split_ifs <;> exact List.length_take_le _ _
  length_bobMsg_le n rB hist := List.length_take_le _ _

/-- `xorProtocol` runs in uniform polynomial time. -/
theorem xorProtocol_isPolyTime : xorProtocol.IsPolyTime where
  aliceCoinLen_poly := by unfold xorProtocol; fun_prop
  bobCoinLen_poly := by unfold xorProtocol; fun_prop
  rounds_poly := ComputableInPolyTime.const 3
  msgLenBound_poly := ComputableInPolyTime.id'
  aliceMsg_poly := by
    unfold xorProtocol
    dsimp only
    let hhist : ComputableInPolyTime (fun q : ℕ × List Bool × List (List Bool) => q.2.2)
        encRoundInput encTranscript :=
      (ComputableInPolyTime.snd encBits encTranscript).comp
        (ComputableInPolyTime.snd encUnary (encPair encBits encTranscript))
    have hcond : ComputableInPolyTime
        (fun q : ℕ × List Bool × List (List Bool) => q.2.2.isEmpty) encRoundInput encBool :=
      (ComputableInPolyTime.listIsEmpty' encBits).comp hhist
    have h1 : ComputableInPolyTime
        (fun q : ℕ × List Bool × List (List Bool) =>
          (List.zipWith Bool.xor (q.2.1.take q.1) (q.2.1.drop q.1)).take q.1)
        encRoundInput encBits := by fun_prop
    have h2 : ComputableInPolyTime
        (fun q : ℕ × List Bool × List (List Bool) =>
          (List.zipWith Bool.xor (q.2.2.tail.headD []) (q.2.1.drop q.1)).take q.1)
        encRoundInput encBits := by
      have hmsg1 : ComputableInPolyTime
          (fun q : ℕ × List Bool × List (List Bool) => q.2.2.tail.headD [])
          encRoundInput encBits :=
        ComputableInPolyTime.listHeadDWithInput
          ((ComputableInPolyTime.listTail encBits).comp hhist) (ComputableInPolyTime.const [])
      fun_prop
    exact ComputableInPolyTime.ite' hcond h1 h2
  bobMsg_poly := by
    unfold xorProtocol
    dsimp only
    have hhist : ComputableInPolyTime (fun q : ℕ × List Bool × List (List Bool) => q.2.2)
        encRoundInput encTranscript :=
      (ComputableInPolyTime.snd encBits encTranscript).comp
        (ComputableInPolyTime.snd encUnary (encPair encBits encTranscript))
    have hmsg0 : ComputableInPolyTime
        (fun q : ℕ × List Bool × List (List Bool) => q.2.2.headD []) encRoundInput encBits :=
      ComputableInPolyTime.listHeadDWithInput hhist (ComputableInPolyTime.const [])
    fun_prop
  aliceKey_poly := by unfold xorProtocol; dsimp only; fun_prop
  bobKey_poly := by
    unfold xorProtocol
    dsimp only
    have hhist : ComputableInPolyTime (fun q : ℕ × List Bool × List (List Bool) => q.2.2)
        encRoundInput encTranscript :=
      (ComputableInPolyTime.snd encBits encTranscript).comp
        (ComputableInPolyTime.snd encUnary (encPair encBits encTranscript))
    have hmsg2 : ComputableInPolyTime
        (fun q : ℕ × List Bool × List (List Bool) => q.2.2.tail.tail.headD [])
        encRoundInput encBits :=
      ComputableInPolyTime.listHeadDWithInput
        ((ComputableInPolyTime.listTail encBits).comp
          ((ComputableInPolyTime.listTail encBits).comp hhist))
        (ComputableInPolyTime.const [])
    fun_prop

private theorem xor_three_identities : ∀ k r t : List Bool, r.length = k.length →
    t.length = k.length →
    let s := List.zipWith Bool.xor k r
    let u := List.zipWith Bool.xor s t
    let w := List.zipWith Bool.xor u r
    List.zipWith Bool.xor w t = k ∧ List.zipWith Bool.xor w (List.zipWith Bool.xor s u) = k
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, hr, _ => by simp at hr
  | _ :: _, _ :: _, [], _, ht => by simp at ht
  | a :: k, b :: r, c :: t, hr, ht => by
    obtain ⟨h₁, h₂⟩ := xor_three_identities k r t (Nat.succ.inj hr) (Nat.succ.inj ht)
    simp only [List.zipWith_cons_cons, h₁, h₂, List.cons.injEq, and_true]
    clear hr ht
    revert a b c
    decide

private theorem runTranscript_xorProtocol {n : ℕ} {rA rB : List Bool}
    (hrA : rA.length = 2 * n) (hrB : rB.length = n) :
    let k := rA.take n
    let r := rA.drop n
    let s := List.zipWith Bool.xor k r
    let u := List.zipWith Bool.xor s rB
    let w := List.zipWith Bool.xor u r
    xorProtocol.runTranscript n rA rB = [s, u, w] ∧
      xorProtocol.aliceKey n rA [s, u, w] = k ∧
      xorProtocol.bobKey n rB [s, u, w] = k ∧
      List.zipWith Bool.xor w (List.zipWith Bool.xor s u) = k := by
  have hk_len : (rA.take n).length = n := by simp [hrA]; omega
  have hr_len : (rA.drop n).length = n := by simp [hrA]; omega
  have hs_len : (List.zipWith Bool.xor (rA.take n) (rA.drop n)).length = n := by
    simp [hk_len, hr_len]
  have hu_len :
      (List.zipWith Bool.xor (List.zipWith Bool.xor (rA.take n) (rA.drop n)) rB).length = n := by
    simp [hs_len, hrB]
  have hw_len :
      (List.zipWith Bool.xor
        (List.zipWith Bool.xor (List.zipWith Bool.xor (rA.take n) (rA.drop n)) rB)
        (rA.drop n)).length = n := by
    simp [hu_len, hr_len]
  obtain ⟨h1, h2⟩ := xor_three_identities (rA.take n) (rA.drop n) rB
    (hr_len.trans hk_len.symm) (hrB.trans hk_len.symm)
  have htr : xorProtocol.runTranscript n rA rB =
      [List.zipWith Bool.xor (rA.take n) (rA.drop n),
       List.zipWith Bool.xor (List.zipWith Bool.xor (rA.take n) (rA.drop n)) rB,
       List.zipWith Bool.xor
         (List.zipWith Bool.xor (List.zipWith Bool.xor (rA.take n) (rA.drop n)) rB)
         (rA.drop n)] := by
    have h1mod : ¬ (1 % 2 = 0) := by decide
    simp only [runTranscript, runTranscriptPrefix, roundStep, xorProtocol, List.range_succ,
      List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.isEmpty_nil,
      ↓reduceIte, h1mod, List.headD_cons, List.isEmpty_cons, Bool.false_eq_true, List.tail_cons,
      List.cons_append]
    rw [List.take_of_length_le hs_len.le, List.take_of_length_le hu_len.le,
      List.take_of_length_le hw_len.le]
  refine ⟨htr, rfl, ?_, h2⟩
  simp only [xorProtocol, List.tail_cons, List.headD_cons, h1]
  exact List.take_of_length_le hk_len.le

/-- Alice and Bob always agree on the shared key in `xorProtocol`. -/
theorem xorProtocol_correct : xorProtocol.toKeyExchange.Correct := by
  intro n outcome h
  supp_cases h [toKeyExchange] with ⟨rA, hrA, rB, hrB, rfl⟩
  have hrA_len : rA.length = 2 * n := BitString.length_of_mem_support_uniformList hrA
  have hrB_len : rB.length = n := BitString.length_of_mem_support_uniformList hrB
  obtain ⟨htr, hA, hB, -⟩ := runTranscript_xorProtocol hrA_len hrB_len
  simp only [htr, hA, hB]

private def xorProtocolEavesdropper :
    KeyExchange.Eavesdropper (List (List Bool)) (fun _ => List Bool) :=
  fun _ view =>
    let s := view.transcript.headD []
    let u := view.transcript.tail.headD []
    let w := view.transcript.tail.tail.headD []
    return decide (view.key = List.zipWith Bool.xor w (List.zipWith Bool.xor s u))

open scoped KeyExchange in
private theorem isPPT_xorProtocolEavesdropper :
    xorProtocolEavesdropper.IsPPT encTranscript (fun _ => encBits) := by
  have htr : ComputableInPolyTime
      (fun q : ℕ × KeyExchange.View (List (List Bool)) (fun _ => List Bool) => q.2.transcript)
      (KeyExchange.encEavInput encTranscript (fun _ => encBits)) encTranscript :=
    KeyExchange.encView_transcript_polyTime encTranscript (fun _ => encBits) (.snd _ _)
  have hkey : ComputableInPolyTime
      (fun q : ℕ × KeyExchange.View (List (List Bool)) (fun _ => List Bool) => q.2.key)
      (KeyExchange.encEavInput encTranscript (fun _ => encBits)) encBits :=
    KeyExchange.encView_key_polyTime encTranscript (fun _ => encBits) (.snd _ _)
  have hs : ComputableInPolyTime
      (fun q : ℕ × KeyExchange.View (List (List Bool)) (fun _ => List Bool) =>
        q.2.transcript.headD [])
      (KeyExchange.encEavInput encTranscript (fun _ => encBits)) encBits :=
    ComputableInPolyTime.listHeadDWithInput htr (ComputableInPolyTime.const [])
  have hu : ComputableInPolyTime
      (fun q : ℕ × KeyExchange.View (List (List Bool)) (fun _ => List Bool) =>
        q.2.transcript.tail.headD [])
      (KeyExchange.encEavInput encTranscript (fun _ => encBits)) encBits :=
    ComputableInPolyTime.listHeadDWithInput
      ((ComputableInPolyTime.listTail encBits).comp htr) (ComputableInPolyTime.const [])
  have hw : ComputableInPolyTime
      (fun q : ℕ × KeyExchange.View (List (List Bool)) (fun _ => List Bool) =>
        q.2.transcript.tail.tail.headD [])
      (KeyExchange.encEavInput encTranscript (fun _ => encBits)) encBits :=
    ComputableInPolyTime.listHeadDWithInput
      ((ComputableInPolyTime.listTail encBits).comp
        ((ComputableInPolyTime.listTail encBits).comp htr))
      (ComputableInPolyTime.const [])
  refine (ComputableInPolyTime.decide_eq' hkey (by fun_prop)).isPPTOn

/-- `xorProtocol` is not eavesdropper-secure: XORing its three transcript messages recovers the
key with probability `1` against at most `2^{-n}` on an ideal uniform key. -/
theorem not_xorProtocol_isSecure : ¬ xorProtocol.IsSecure := by
  intro hsec
  have hreal (n : ℕ) :
      xorProtocol.toKeyExchange.realGame xorProtocolEavesdropper n = PMF.pure true := by
    simp only [KeyExchange.realGame, KeyExchange.realView, Game.withSetup, toKeyExchange,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun rA hrA => ?_).trans
      (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun rB hrB => ?_).trans
      (PMF.bind_const _ _)
    have hrA_len : rA.length = 2 * n := BitString.length_of_mem_support_uniformList hrA
    have hrB_len : rB.length = n := BitString.length_of_mem_support_uniformList hrB
    obtain ⟨htr, hA, -, hxor⟩ := runTranscript_xorProtocol hrA_len hrB_len
    simp only [xorProtocolEavesdropper, ProbComp.eval_pure, htr, hA, List.headD_cons,
      List.tail_cons, hxor, decide_true]
  have hideal (n : ℕ) :
      xorProtocol.toKeyExchange.idealGame (fun n _ => BitString.uniformList n)
        xorProtocolEavesdropper n true ≤ 1 / 2 ^ n := by
    simp only [KeyExchange.idealGame, KeyExchange.idealView, Game.withSetup,
      xorProtocolEavesdropper, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_apply_le_on_support _ fun outcome _ => ?_
    simp only [PMF.bind_apply, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, mul_ite,
      mul_one, mul_zero, tsum_ite_eq]
    exact BitString.uniformList_apply_le n _
  have hhalf {n : ℕ} (hn : n ≠ 0) :
      (1 / 2 : ℝ≥0) ≤ Game.advantage
        (xorProtocol.toKeyExchange.realGame xorProtocolEavesdropper n)
        (xorProtocol.toKeyExchange.idealGame (fun n _ => BitString.uniformList n)
          xorProtocolEavesdropper n) := by
    have hle : xorProtocol.toKeyExchange.idealGame (fun n _ => BitString.uniformList n)
        xorProtocolEavesdropper n true ≤ 2⁻¹ :=
      (hideal n).trans
        (one_div ((2 : ℝ≥0∞) ^ n) ▸ ENNReal.inv_le_inv.mpr (le_self_pow₀ (by norm_num) hn))
    have hreal_bound := ENNReal.toReal_mono (by simp) hle
    rw [← NNReal.coe_le_coe, Game.coe_advantage, hreal]
    simp only [Game.coe_succProbability, PMF.pure_apply, ite_true, ENNReal.toReal_one,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hreal_bound ⊢
    rw [abs_of_nonneg (by linarith)]
    push_cast; linarith
  exact not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num) <|
    negligible_of_le
      ((hsec.eavSecure xorProtocolEavesdropper isPPT_xorProtocolEavesdropper).shift 1)
      fun n => hhalf n.succ_ne_zero

end TwoPartyKeyAgreement

/-! ### : Impagliazzo's Five Worlds structural taxonomy -/

/-- Existence of a uniform strong one-way function on bit strings. -/
def ExistsOneWay : Prop :=
  ∃ f : List Bool → List Bool, OneWay f

/-- Existence of a uniform polynomial-time, correct, eavesdropper-secure two-party interactive
key-agreement protocol. -/
def ExistsKeyAgreement : Prop :=
  ∃ P : TwoPartyKeyAgreement, P.IsSecure

/-- The five worlds in Impagliazzo's complexity-theoretic and cryptographic taxonomy. -/
inductive ImpagliazzoWorld : Type
  /-- Worst-case polynomial-time solvability of `NP`. -/
  | algorithmica
  /-- Worst-case hardness of `NP`, yet every problem in `DistNP` is easy on average. -/
  | heuristica
  /-- Average-case hardness in `DistNP`, yet no one-way functions exist. -/
  | pessiland
  /-- One-way functions exist, yet no secure two-party key-agreement protocol exists. -/
  | minicrypt
  /-- Secure two-party key-agreement protocols exist. -/
  | cryptomania
  deriving DecidableEq, Repr

/-- Ordinal rank of each world along the monotone hardness hierarchy (`0` for `algorithmica`
through `4` for `cryptomania`). -/
def ImpagliazzoWorld.rank : ImpagliazzoWorld → Fin 5
  | .algorithmica => 0
  | .heuristica => 1
  | .pessiland => 2
  | .minicrypt => 3
  | .cryptomania => 4

/-- The generic five-world classification predicate for any four propositions `(P₁, P₂, P₃, P₄)`
ordered by hardness (`P₄ → P₃ → P₂ → P₁`). -/
def fiveWorldHolds (P₁ P₂ P₃ P₄ : Prop) : ImpagliazzoWorld → Prop
  | .algorithmica => ¬ P₁
  | .heuristica => P₁ ∧ ¬ P₂
  | .pessiland => P₂ ∧ ¬ P₃
  | .minicrypt => P₃ ∧ ¬ P₄
  | .cryptomania => P₄

/-- **Abstract five-world partition theorem**: for any four-stage monotone hierarchy
`P₄ → P₃ → P₂ → P₁`, there exists a unique world `w : ImpagliazzoWorld` satisfying
`fiveWorldHolds P₁ P₂ P₃ P₄ w`. -/
theorem existsUnique_fiveWorld {P₁ P₂ P₃ P₄ : Prop}
    (h43 : P₄ → P₃) (h32 : P₃ → P₂) (h21 : P₂ → P₁) :
    ∃! w : ImpagliazzoWorld, fiveWorldHolds P₁ P₂ P₃ P₄ w := by
  by_cases h4 : P₄
  · refine ⟨.cryptomania, h4, fun w hw => ?_⟩
    cases w with
    | algorithmica => exact absurd (h21 (h32 (h43 h4))) hw
    | heuristica => exact absurd (h32 (h43 h4)) hw.2
    | pessiland => exact absurd (h43 h4) hw.2
    | minicrypt => exact absurd h4 hw.2
    | cryptomania => rfl
  · by_cases h3 : P₃
    · refine ⟨.minicrypt, ⟨h3, h4⟩, fun w hw => ?_⟩
      cases w with
      | algorithmica => exact absurd (h21 (h32 h3)) hw
      | heuristica => exact absurd (h32 h3) hw.2
      | pessiland => exact absurd h3 hw.2
      | minicrypt => rfl
      | cryptomania => exact absurd hw h4
    · by_cases h2 : P₂
      · refine ⟨.pessiland, ⟨h2, h3⟩, fun w hw => ?_⟩
        cases w with
        | algorithmica => exact absurd (h21 h2) hw
        | heuristica => exact absurd h2 hw.2
        | pessiland => rfl
        | minicrypt => exact absurd hw.1 h3
        | cryptomania => exact absurd hw h4
      · by_cases h1 : P₁
        · refine ⟨.heuristica, ⟨h1, h2⟩, fun w hw => ?_⟩
          cases w with
          | algorithmica => exact absurd h1 hw
          | heuristica => rfl
          | pessiland => exact absurd hw.1 h2
          | minicrypt => exact absurd hw.1 h3
          | cryptomania => exact absurd hw h4
        · refine ⟨.algorithmica, h1, fun w hw => ?_⟩
          cases w with
          | algorithmica => rfl
          | heuristica => exact absurd hw.1 h1
          | pessiland => exact absurd (h21 hw.1) h1
          | minicrypt => exact absurd (h21 (h32 hw.1)) h1
          | cryptomania => exact absurd (h21 (h32 (h43 hw))) h1

/-- **Realizability of all five worlds**: every constructor `w : ImpagliazzoWorld` is realized by
a concrete monotone four-stage hierarchy `(P₁, P₂, P₃, P₄)` with `P₄ → P₃ → P₂ → P₁`. -/
theorem exists_model_fiveWorld (w : ImpagliazzoWorld) :
    ∃ P₁ P₂ P₃ P₄ : Prop, (P₄ → P₃) ∧ (P₃ → P₂) ∧ (P₂ → P₁) ∧
      fiveWorldHolds P₁ P₂ P₃ P₄ w := by
  cases w with
  | algorithmica => exact ⟨False, False, False, False, id, id, id, not_false⟩
  | heuristica => exact ⟨True, False, False, False, id, id, fun _ => trivial, ⟨trivial, not_false⟩⟩
  | pessiland => exact ⟨True, True, False, False, id, fun _ => trivial, id, ⟨trivial, not_false⟩⟩
  | minicrypt => exact ⟨True, True, True, False, fun _ => trivial, id, id, ⟨trivial, not_false⟩⟩
  | cryptomania => exact ⟨True, True, True, True, id, id, id, trivial⟩

/-! #### Concrete world predicates and proved implication chain -/

/-- Auxiliary declaration. -/
def Algorithmica : Prop := P encBits = NP encBits

/-- **Heuristica**: `P ≠ NP`, yet every distributional problem in `DistNP` admits a
polynomial-time heuristic scheme (`DistNP ⊆ HeurP`). -/
def Heuristica : Prop := P encBits ≠ NP encBits ∧ DistNP ⊆ HeurP

/-- **Pessiland**: some problem in `DistNP` has no polynomial-time heuristic scheme, yet no
one-way functions exist. -/
def Pessiland : Prop := ¬ DistNP ⊆ HeurP ∧ ¬ ExistsOneWay

/-- **Minicrypt**: one-way functions exist, yet no secure two-party key-agreement protocol
exists. -/
def Minicrypt : Prop := ExistsOneWay ∧ ¬ ExistsKeyAgreement

/-- **Cryptomania**: a secure two-party interactive key-agreement protocol exists. -/
def Cryptomania : Prop := ExistsKeyAgreement

/-- The concrete mathematical statement corresponding to each world in Impagliazzo's taxonomy. -/
def ImpagliazzoWorld.Holds : ImpagliazzoWorld → Prop
  | .algorithmica => Algorithmica
  | .heuristica => Heuristica
  | .pessiland => Pessiland
  | .minicrypt => Minicrypt
  | .cryptomania => Cryptomania

/-- Secure two-party key agreement implies the existence of one-way functions. -/
theorem ExistsKeyAgreement.existsOneWay (h : ExistsKeyAgreement) : ExistsOneWay :=
  let ⟨_, hP⟩ := h
  hP.exists_oneWay

/-- One-way functions imply average-case hardness of `DistNP` against heuristic schemes. -/
theorem ExistsOneWay.not_DistNP_subset_HeurP (h : ExistsOneWay) : ¬ DistNP ⊆ HeurP :=
  not_DistNP_subset_HeurP_of_exists_oneWay h

/-- One-way functions imply average-case hardness of `SampNP` against heuristic schemes. -/
theorem ExistsOneWay.not_SampNP_subset_HeurP (h : ExistsOneWay) : ¬ SampNP ⊆ HeurP :=
  not_SampNP_subset_HeurP_of_exists_oneWay h

/-- One-way functions imply average-case hardness of `DistNP` against errorless schemes. -/
theorem ExistsOneWay.not_DistNP_subset_AvgP (h : ExistsOneWay) : ¬ DistNP ⊆ AvgP :=
  not_DistNP_subset_AvgP_of_exists_oneWay h

/-- One-way functions imply average-case hardness of `SampNP` against errorless schemes. -/
theorem ExistsOneWay.not_SampNP_subset_AvgP (h : ExistsOneWay) : ¬ SampNP ⊆ AvgP :=
  not_SampNP_subset_AvgP_of_exists_oneWay h

/-- **Complete implication chain of Impagliazzo's Five Worlds**:
`ExistsKeyAgreement → ExistsOneWay → (¬ DistNP ⊆ HeurP ∧ ¬ SampNP ⊆ HeurP) → P ≠ NP`. -/
theorem impagliazzo_implication_chain :
    (ExistsKeyAgreement → ExistsOneWay) ∧
    (ExistsOneWay → ¬ DistNP ⊆ HeurP ∧ ¬ SampNP ⊆ HeurP) ∧
    (¬ DistNP ⊆ HeurP → P encBits ≠ NP encBits) ∧
    (¬ SampNP ⊆ HeurP → P encBits ≠ NP encBits) :=
  ⟨ExistsKeyAgreement.existsOneWay,
   fun h => ⟨h.not_DistNP_subset_HeurP, h.not_SampNP_subset_HeurP⟩,
   P_ne_NP_of_not_DistNP_subset_HeurP,
   P_ne_NP_of_not_SampNP_subset_HeurP⟩

private theorem impagliazzoWorld_holds_iff (w : ImpagliazzoWorld) :
    w.Holds ↔ fiveWorldHolds (P encBits ≠ NP encBits) (¬ DistNP ⊆ HeurP)
      ExistsOneWay ExistsKeyAgreement w := by
  cases w with
  | algorithmica => exact not_not.symm
  | heuristica => simp only [ImpagliazzoWorld.Holds, Heuristica, fiveWorldHolds, not_not]
  | pessiland => rfl
  | minicrypt => rfl
  | cryptomania => rfl

/-- **Exact partition of Impagliazzo's Five Worlds**:
exactly one of ``, `Heuristica`, `Pessiland`, `Minicrypt`, or `Cryptomania` holds.
-/
theorem existsUnique_impagliazzoWorld : ∃! w : ImpagliazzoWorld, w.Holds := by
  obtain ⟨w, hw, huniq⟩ := existsUnique_fiveWorld
    ExistsKeyAgreement.existsOneWay
    ExistsOneWay.not_DistNP_subset_HeurP
    P_ne_NP_of_not_DistNP_subset_HeurP
  exact ⟨w, (impagliazzoWorld_holds_iff w).mpr hw,
    fun w' hw' => huniq w' ((impagliazzoWorld_holds_iff w').mp hw')⟩

/-- **Exhaustiveness**: at least one of the five worlds holds. -/
theorem impagliazzo_five_worlds_exhaustive :
    Algorithmica ∨ Heuristica ∨ Pessiland ∨ Minicrypt ∨ Cryptomania := by
  obtain ⟨w, hw, -⟩ := existsUnique_impagliazzoWorld
  cases w with
  | algorithmica => exact Or.inl hw
  | heuristica => exact Or.inr (Or.inl hw)
  | pessiland => exact Or.inr (Or.inr (Or.inl hw))
  | minicrypt => exact Or.inr (Or.inr (Or.inr (Or.inl hw)))
  | cryptomania => exact Or.inr (Or.inr (Or.inr (Or.inr hw)))

/-- **Mutual exclusion**: any two worlds that hold are identical. -/
theorem ImpagliazzoWorld.Holds.eq_of_holds {w₁ w₂ : ImpagliazzoWorld}
    (h₁ : w₁.Holds) (h₂ : w₂.Holds) : w₁ = w₂ := by
  obtain ⟨_, -, huniq⟩ := existsUnique_impagliazzoWorld
  exact (huniq w₁ h₁).trans (huniq w₂ h₂).symm

/-- **Errorless (`AvgP`) five-world partition**: replacing `HeurP` by `AvgP` in the second stage
still yields an exact partition into five mutually exclusive, exhaustive worlds. -/
theorem existsUnique_impagliazzoWorld_avgP :
    ∃! w : ImpagliazzoWorld,
      fiveWorldHolds (P encBits ≠ NP encBits) (¬ DistNP ⊆ AvgP)
        ExistsOneWay ExistsKeyAgreement w :=
  existsUnique_fiveWorld
    ExistsKeyAgreement.existsOneWay
    ExistsOneWay.not_DistNP_subset_AvgP
    P_ne_NP_of_not_DistNP_subset_AvgP

/-- **Samplable (`SampNP`) five-world partition**: replacing `DistNP` by `SampNP` in the second
stage still yields an exact partition into five mutually exclusive, exhaustive worlds. -/
theorem existsUnique_impagliazzoWorld_sampNP :
    ∃! w : ImpagliazzoWorld,
      fiveWorldHolds (P encBits ≠ NP encBits) (¬ SampNP ⊆ HeurP)
        ExistsOneWay ExistsKeyAgreement w :=
  existsUnique_fiveWorld
    ExistsKeyAgreement.existsOneWay
    ExistsOneWay.not_SampNP_subset_HeurP
    P_ne_NP_of_not_SampNP_subset_HeurP

/-! #### Structural consequences in each of the five worlds -/

/-- Structural consequences of ``. -/
theorem Algorithmica.consequences (h : Algorithmica) :
    SAT ∈ P encCNF ∧ DistNP ⊆ AvgP ∧ SampNP ⊆ AvgP ∧
      BoundedHalting.problem ∈ AvgP ∧ ¬ ExistsOneWay ∧ ¬ ExistsKeyAgreement := by
  have hDist : DistNP ⊆ AvgP := DistNP_subset_AvgP_of_P_eq_NP h
  have hSamp : SampNP ⊆ AvgP := SampNP_subset_AvgP_of_P_eq_NP h
  have hNoOWF : ¬ ExistsOneWay := fun hO => hO.not_DistNP_subset_AvgP hDist
  exact ⟨P_eq_NP_encBits_iff_SAT_mem_P.mp h, hDist, hSamp,
    BoundedHalting.problem_mem_AvgP_iff.mpr hDist, hNoOWF,
    fun hKA => hNoOWF hKA.existsOneWay⟩

/-- Structural consequences of `Heuristica`. -/
theorem Heuristica.consequences (h : Heuristica) :
    SAT ∉ P encCNF ∧ DistNP ⊆ HeurP ∧ BoundedHalting.problem ∈ HeurP ∧
      E encBits = NE encBits ∧ EXP encBits = NEXP encBits ∧
      ¬ ExistsOneWay ∧ ¬ ExistsKeyAgreement := by
  have hNoOWF : ¬ ExistsOneWay := fun hO => hO.not_DistNP_subset_HeurP h.2
  exact ⟨fun hSAT => h.1 (P_eq_NP_encBits_iff_SAT_mem_P.mpr hSAT), h.2,
    BoundedHalting.problem_mem_HeurP_iff.mpr h.2,
    E_eq_NE_of_DistNP_subset_HeurP h.2,
    EXP_eq_NEXP_of_DistNP_subset_HeurP h.2,
    hNoOWF, fun hKA => hNoOWF hKA.existsOneWay⟩

/-- Structural consequences of `Pessiland`. -/
theorem Pessiland.consequences (h : Pessiland) :
    SAT ∉ P encCNF ∧ BoundedHalting.problem ∉ HeurP ∧ ¬ DistNP ⊆ AvgP ∧
      ¬ ExistsOneWay ∧ ¬ (∃ G, PseudorandomGenerator G (fun n => n + 1)) ∧
      ¬ (∃ S : SignatureScheme, S.OneTimeEUFCMA) ∧ ¬ ExistsKeyAgreement := by
  refine ⟨fun hSAT => P_ne_NP_of_not_DistNP_subset_HeurP h.1
      (P_eq_NP_encBits_iff_SAT_mem_P.mpr hSAT),
    fun hBH => h.1 (BoundedHalting.problem_mem_HeurP_iff.mp hBH),
    fun hAvg => h.1 (hAvg.trans AvgP_subset_HeurP),
    h.2,
    fun ⟨G, hG⟩ => h.2 (exists_oneWay_iff_exists_pseudorandomGenerator.mpr ⟨G, _, hG⟩),
    fun hSig => h.2 (exists_oneWay_iff_exists_oneTimeSignature.mpr hSig),
    fun hKA => h.2 hKA.existsOneWay⟩

/-- Structural consequences of `Minicrypt`. -/
theorem Minicrypt.consequences (h : Minicrypt) :
    SAT ∉ P encCNF ∧ SAT ∉ BPP encCNF ∧ ¬ DistNP ⊆ HeurP ∧ ¬ SampNP ⊆ HeurP ∧
      ExistsOneWay ∧ (∃ f, WeakOneWay f) ∧
      (∃ G, PseudorandomGenerator G (fun n => n + 1)) ∧
      (∃ F, PseudorandomFunction F) ∧
      (∃ S : SignatureScheme, S.OneTimeEUFCMA) ∧
      ¬ ExistsKeyAgreement := by
  obtain ⟨f, hf⟩ := h.1
  exact ⟨hf.SAT_notMem_P, hf.SAT_notMem_BPP,
    h.1.not_DistNP_subset_HeurP, h.1.not_SampNP_subset_HeurP,
    h.1, ⟨f, hf.weakOneWay⟩, hf.exists_pseudorandomGenerator,
    hf.exists_pseudorandomFunction, hf.exists_oneTimeSignature, h.2⟩

/-- Structural consequences of `Cryptomania`. -/
theorem Cryptomania.consequences (h : Cryptomania) :
    SAT ∉ P encCNF ∧ SAT ∉ BPP encCNF ∧ ¬ DistNP ⊆ HeurP ∧ ¬ SampNP ⊆ HeurP ∧
      ExistsOneWay ∧ (∃ G, PseudorandomGenerator G (fun n => n + 1)) ∧
      (∃ F, PseudorandomFunction F) ∧
      (∃ S : SignatureScheme, S.OneTimeEUFCMA) ∧
      ExistsKeyAgreement := by
  have hOWF : ExistsOneWay := h.existsOneWay
  have ⟨f, hf⟩ := hOWF
  exact ⟨hf.SAT_notMem_P, hf.SAT_notMem_BPP,
    hOWF.not_DistNP_subset_HeurP, hOWF.not_SampNP_subset_HeurP,
    hOWF, hf.exists_pseudorandomGenerator,
    hf.exists_pseudorandomFunction, hf.exists_oneTimeSignature, h⟩

end Cslib.Complexity
