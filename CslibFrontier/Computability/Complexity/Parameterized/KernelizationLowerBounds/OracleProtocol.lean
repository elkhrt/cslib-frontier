/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.CrossComposition
public import CslibFrontier.Computability.Complexity.Parameterized.KernelizationLowerBounds.PackingCover
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-communication oracle protocols and packing collapse theorems

An *oracle communication protocol* for a decision problem `B` consists of two players:

* **Player 1** holds the input `b` and executes a deterministic polynomial-time step function
  `step : β × List (List Bool) → Bool ⊕ Bool`. Given `b` and the list of oracle replies received so
  far, `step` either halts and outputs a verdict `Sum.inl v` or transmits one bit `Sum.inr bit` to
  the oracle.
* **Player 2 (the oracle)** is an arbitrary, computationally unbounded function
  `oracle : List Bool → List Bool` depending only on the sequence of bits sent by Player 1 so far,
  whose replies along executions have lengths polynomially bounded in the encoded input length.

The *communication cost* is the number of bits transmitted from Player 1 to Player 2 before halting.
Every kernelization and every compression whose parameter is polynomially bounded in the input
length induces a one-bit-reply oracle communication protocol with communication cost at most the
compressed bit-length (`Cslib.Complexity.IsOracleProtocol.of_polyTime_compression`,
`Cslib.Complexity.IsKernelization.isOracleProtocol`).

## Packing collapse theorems

Because the oracle's replies depend solely on the sequence of bits sent by Player 1, every realized
transcript `(msgs, hist)` is uniquely determined by `msgs`. When a polynomial-time OR-combining map
`P : List α → β` combines `t n` pairwise equivalent instances of `A` of length `n` into an instance
of `B` whose oracle protocol has cost at most `c n` with `2 ^ (c n + 1) ≤ (s n) ^ (t n)` for
polynomially bounded `t` and `s` (covering both `< t n` bits at `s = 2` and `O(t n * log (s n))`
bits for general polynomial `s`), the packing cover theorem
(`Finset.exists_packing_tupleCover_bits`) produces a polynomial-size advice set of realized
transcripts covering all no-instances. A
nondeterministic polynomial-time verifier guesses a tuple containing the input and checks via
`OracleProtocol.verifyTranscript` that Player 1 follows an advice transcript to rejection, placing
`Aᶜ ∈ NP/poly` (`Cslib.Complexity.compl_mem_NPPoly_of_oracleProtocol_packing`). For `NP`-hard `A`,
this yields `coNP ⊆ NP/poly` and `PH = Σ₃`
(`Cslib.Complexity.coNP_subset_NPPoly_of_oracleProtocol_packing`,
`Cslib.Complexity.PH_eq_SigmaP_three_of_oracleProtocol_packing`).

We also formalize exponent-bounded kernelizations, compressions, and oracle protocols of bit-size
`O(k ^ e)` (`HasExpKernel`, `HasExpCompression`, `HasExpOracleProtocol`), extend cross-composition
lower bounds to polynomial-cost oracle protocols
(`Cslib.Complexity.coNP_subset_NPPoly_of_orCrossComposes_oracleProtocol`), and prove the general
real-exponent packing threshold (`Cslib.Complexity.exists_poly_packing_threshold`) turning any
degree-`d` packing into an `O(k ^ e)` lower bound for every real `e < d`.

## Main definitions

* `Cslib.Complexity.OracleProtocol.exec`, `Cslib.Complexity.OracleProtocol.reconstructHist`,
  `Cslib.Complexity.OracleProtocol.verifyTranscript`.
* `Cslib.Complexity.IsOracleProtocol`, `Cslib.Complexity.HasOracleProtocol`,
  `Cslib.Complexity.HasPolyOracleProtocol`, `Cslib.Complexity.HasExpOracleProtocol`.
* `Cslib.Complexity.HasExpCompression`, `Cslib.Complexity.HasExpKernel`.

## Main results

* `Cslib.Complexity.OracleProtocol.verifyTranscript_of_exec`,
  `Cslib.Complexity.OracleProtocol.exec_of_verifyTranscript`: completeness and soundness of
  transcript simulation.
* `Cslib.Complexity.IsOracleProtocol.of_polyTime_compression`,
  `Cslib.Complexity.IsKernelization.isOracleProtocol`: compressions and kernelizations yield
  oracle communication protocols of the same bit-cost.
* `Cslib.Complexity.compl_mem_NPPoly_of_oracleProtocol_packing`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_oracleProtocol_packing`,
  `Cslib.Complexity.PH_eq_SigmaP_three_of_oracleProtocol_packing`: bounded-communication oracle
  protocols for OR-packed instances collapse `coNP ⊆ NP/poly` and `PH = Σ₃`.
* `Cslib.Complexity.coNP_subset_NPPoly_of_orCrossComposes_oracleProtocol`,
  `Cslib.Complexity.not_hasPolyOracleProtocol_of_orCrossComposes`: cross-composition lower bounds
  for polynomial-cost oracle protocols.
* `Cslib.Complexity.exists_poly_packing_threshold`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_packing`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expCompression_packing`: general sub-degree `O(k ^ e)`
  lower bounds (`e < d`) from degree-`d` OR-packings.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime Finset

/-! ### Oracle communication protocol execution and transcript verification -/

namespace OracleProtocol

variable {β : Type*}

/-- Step-by-step execution of a deterministic oracle communication protocol for `fuel` rounds.
Returns `(msgs, hist, verdict)`, where `msgs` is the sequence of bits sent by Player 1, `hist` is
the corresponding sequence of oracle replies, and `verdict` is `some v` once Player 1 halts. -/
@[expose] def exec (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) :
    ℕ → List Bool × List (List Bool) × Option Bool
  | 0 => ([], [], none)
  | fuel + 1 =>
    let r := exec step oracle b fuel
    match r.2.2 with
    | some _ => r
    | none =>
      match step (b, r.2.1) with
      | Sum.inl v => (r.1, r.2.1, some v)
      | Sum.inr bit =>
        let msgs' := r.1 ++ [bit]
        (msgs', r.2.1 ++ [oracle msgs'], none)

/-- Reconstruct the sequence of oracle replies uniquely determined by Player 1's bit stream. -/
@[expose] def reconstructHist (oracle : List Bool → List Bool) (msgs : List Bool) :
    List (List Bool) :=
  (List.range msgs.length).map fun i => oracle (msgs.take (i + 1))

@[simp]
theorem length_reconstructHist (oracle : List Bool → List Bool) (msgs : List Bool) :
    (reconstructHist oracle msgs).length = msgs.length := by
  simp [reconstructHist]

@[simp]
theorem reconstructHist_nil (oracle : List Bool → List Bool) :
    reconstructHist oracle [] = [] := by
  simp [reconstructHist]

theorem reconstructHist_append_singleton (oracle : List Bool → List Bool) (msgs : List Bool)
    (bit : Bool) :
    reconstructHist oracle (msgs ++ [bit]) =
      reconstructHist oracle msgs ++ [oracle (msgs ++ [bit])] := by
  simp only [reconstructHist, List.length_append, List.length_singleton, List.range_succ,
    List.map_append, List.map_singleton]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [List.take_append_of_le_length (by omega)]
  · congr 1
    rw [List.take_of_length_le (by simp)]

theorem take_reconstructHist (oracle : List Bool → List Bool) (msgs : List Bool) {k : ℕ}
    (hk : k ≤ msgs.length) :
    (reconstructHist oracle msgs).take k = reconstructHist oracle (msgs.take k) := by
  apply List.ext_getElem
  · simp [hk]
  · intro i h1 h2
    simp only [List.getElem_take, reconstructHist, List.getElem_map, List.getElem_range]
    have hi : i < k := by
      simp only [List.length_take, length_reconstructHist] at h1
      omega
    rw [List.take_take, Nat.min_eq_left (by omega)]

/-- The oracle reply history produced by `exec` is always `reconstructHist oracle msgs`. -/
theorem exec_hist_eq_reconstructHist (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) :
    ∀ fuel, (exec step oracle b fuel).2.1 = reconstructHist oracle (exec step oracle b fuel).1
  | 0 => rfl
  | fuel + 1 => by
    have ih := exec_hist_eq_reconstructHist step oracle b fuel
    simp only [exec]
    cases hres : (exec step oracle b fuel).2.2 with
    | some v => exact ih
    | none =>
      cases hstep : step (b, (exec step oracle b fuel).2.1) with
      | inl v => exact ih
      | inr bit =>
        dsimp only
        rw [ih, reconstructHist_append_singleton]

/-- Player 1's message length never exceeds the fuel, and once halted is strictly less than the
fuel. -/
theorem exec_msgs_length_le (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) :
    ∀ fuel, (exec step oracle b fuel).1.length ≤ fuel ∧
      ∀ v, (exec step oracle b fuel).2.2 = some v → (exec step oracle b fuel).1.length + 1 ≤ fuel
  | 0 => ⟨Nat.zero_le _, fun _ h => by simp [exec] at h⟩
  | fuel + 1 => by
    obtain ⟨hlen, hhalt⟩ := exec_msgs_length_le step oracle b fuel
    simp only [exec]
    cases hres : (exec step oracle b fuel).2.2 with
    | some v =>
      exact ⟨hlen.trans (Nat.le_succ _), fun v' _ => (hhalt v hres).trans (Nat.le_succ _)⟩
    | none =>
      cases hstep : step (b, (exec step oracle b fuel).2.1) with
      | inl v =>
        exact ⟨hlen.trans (Nat.le_succ _), fun _ _ => Nat.add_le_add_right hlen 1⟩
      | inr bit =>
        refine ⟨by simp; omega, fun _ h => by simp at h⟩

/-- Once `exec` has halted, additional fuel leaves its state unchanged. -/
theorem exec_stable (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) {fuel : ℕ} {v : Bool}
    (h : (exec step oracle b fuel).2.2 = some v) :
    ∀ {fuel' : ℕ}, fuel ≤ fuel' → exec step oracle b fuel' = exec step oracle b fuel := by
  intro fuel' hle
  induction hle with
  | refl => rfl
  | @step m _ ih =>
    simp only [exec, ih, h]

/-- Two halted executions of the same protocol on the same input agree on their verdict. -/
theorem exec_verdict_unique (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) {f₁ f₂ : ℕ} {v₁ v₂ : Bool}
    (h₁ : (exec step oracle b f₁).2.2 = some v₁)
    (h₂ : (exec step oracle b f₂).2.2 = some v₂) : v₁ = v₂ := by
  have e₁ := exec_stable step oracle b h₁ (Nat.le_max_left f₁ f₂)
  have e₂ := exec_stable step oracle b h₂ (Nat.le_max_right f₁ f₂)
  have hEq : (exec step oracle b f₁).2.2 = (exec step oracle b f₂).2.2 := by
    rw [← e₁, e₂]
  rw [h₁, h₂] at hEq
  exact Option.some_injective Bool hEq

/-- Stepwise consistency: every intermediate step before halting matches `msgs[i]`. -/
private theorem exec_steps_spec (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) :
    ∀ fuel,
      (∀ i, (hi : i < (exec step oracle b fuel).1.length) →
        step (b, (exec step oracle b fuel).2.1.take i) =
          Sum.inr ((exec step oracle b fuel).1.getD i false)) ∧
      (∀ v, (exec step oracle b fuel).2.2 = some v →
        step (b, (exec step oracle b fuel).2.1) = Sum.inl v)
  | 0 => ⟨fun _ hi => by simp [exec] at hi, fun _ h => by simp [exec] at h⟩
  | fuel + 1 => by
    obtain ⟨ihs, ihv⟩ := exec_steps_spec step oracle b fuel
    simp only [exec]
    cases hres : (exec step oracle b fuel).2.2 with
    | some v =>
      exact ⟨ihs, fun v' hv' => ihv v' (by simpa [hres] using hv')⟩
    | none =>
      cases hstep : step (b, (exec step oracle b fuel).2.1) with
      | inl v =>
        exact ⟨ihs, fun v' hv' => by
          have : v = v' := Option.some_injective Bool hv'
          simpa [this] using hstep⟩
      | inr bit =>
        refine ⟨fun i hi => ?_, fun _ h => by simp at h⟩
        have hlenEq :
            (exec step oracle b fuel).2.1.length = (exec step oracle b fuel).1.length := by
          rw [exec_hist_eq_reconstructHist, length_reconstructHist]
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < (exec step oracle b fuel).1.length
        · rw [List.take_append_of_le_length (by omega),
            List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_left hlt]
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using ihs i hlt
        · have heq : i = (exec step oracle b fuel).1.length := by omega
          subst heq
          rw [← hlenEq, List.take_left, hlenEq,
            List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
          simpa using hstep

/-- Polynomial-time transcript verifier: checks that Player 1, given `b` and oracle replies `hist`,
emits exactly `msgs` bit by bit and then halts with verdict `v`. -/
@[expose] def verifyTranscript (step : β × List (List Bool) → Bool ⊕ Bool)
    (b : β) (msgs : List Bool) (hist : List (List Bool)) (v : Bool) : Bool :=
  decide (msgs.length = hist.length) &&
    ((List.range msgs.length).all fun i =>
      Sum.elim (fun _ => false) (fun bit => decide (bit = msgs.getD i false))
        (step (b, hist.take i))) &&
    Sum.elim (fun v' => decide (v' = v)) (fun _ => false) (step (b, hist))

/-- **Completeness of transcript verification.** Any halted execution passes `verifyTranscript`. -/
theorem verifyTranscript_of_exec (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) {fuel : ℕ} {v : Bool}
    (h : (exec step oracle b fuel).2.2 = some v) :
    verifyTranscript step b (exec step oracle b fuel).1 (exec step oracle b fuel).2.1 v = true := by
  obtain ⟨hsteps, hterm⟩ := exec_steps_spec step oracle b fuel
  have hlen : (exec step oracle b fuel).1.length = (exec step oracle b fuel).2.1.length := by
    rw [exec_hist_eq_reconstructHist, length_reconstructHist]
  simp only [verifyTranscript, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨hlen, fun i hi => ?_⟩, ?_⟩
  · rw [hsteps i hi]
    simp
  · rw [hterm v h]
    simp

/-- **Soundness of transcript verification.** If `(msgs, reconstructHist oracle msgs)` passes
`verifyTranscript` for verdict `v`, then the real protocol on `b` reaches `(msgs, hist, some v)`
in `msgs.length + 1` steps. -/
theorem exec_of_verifyTranscript (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) (msgs : List Bool) (v : Bool)
    (h : verifyTranscript step b msgs (reconstructHist oracle msgs) v = true) :
    exec step oracle b (msgs.length + 1) = (msgs, reconstructHist oracle msgs, some v) := by
  simp only [verifyTranscript, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨_, hsteps⟩, hterm⟩ := h
  have hprefix : ∀ k ≤ msgs.length,
      exec step oracle b k = (msgs.take k, reconstructHist oracle (msgs.take k), none) := by
    intro k hk
    induction k with
    | zero => simp [exec]
    | succ k ih =>
      have hk' : k < msgs.length := by omega
      have hprev := ih (by omega)
      have hstepk := hsteps k hk'
      rw [take_reconstructHist oracle msgs (by omega)] at hstepk
      cases hval : step (b, reconstructHist oracle (msgs.take k)) with
      | inl _ => simp [hval] at hstepk
      | inr bit =>
        simp only [hval, Sum.elim_inr, decide_eq_true_eq, List.getD_eq_getElem _ _ hk'] at hstepk
        subst hstepk
        simp only [exec, hprev, hval, reconstructHist_append_singleton,
          List.take_succ_eq_append_getElem hk']
  have hpre := hprefix msgs.length le_rfl
  rw [List.take_length] at hpre
  cases hval : step (b, reconstructHist oracle msgs) with
  | inr _ => simp [hval] at hterm
  | inl v' =>
    simp only [hval, Sum.elim_inl, decide_eq_true_eq] at hterm
    subst hterm
    simp [exec, hpre, hval]

/-- Verifying a transcript for a fixed verdict `v` is computable in polynomial time whenever
Player 1's step function is computable in polynomial time. -/
theorem computableInPolyTime_verifyTranscript {β : Type} {encB : β ↪ List Bool}
    {step : β × List (List Bool) → Bool ⊕ Bool}
    (hstep : ComputableInPolyTime step (encPair encB (encList encBits)) (encSum encBool encBool))
    (v : Bool) :
    ComputableInPolyTime
      (fun p : β × (List Bool × List (List Bool)) => verifyTranscript step p.1 p.2.1 p.2.2 v)
      (encPair encB (encPair encBits (encList encBits))) encBool := by
  let encP := encPair encB (encPair encBits (encList encBits))
  have hb : ComputableInPolyTime (fun p : β × (List Bool × List (List Bool)) => p.1) encP encB :=
    fst _ _
  have hm : ComputableInPolyTime (fun p : β × (List Bool × List (List Bool)) => p.2.1)
      encP encBits := (snd _ _).fst'
  have hh : ComputableInPolyTime (fun p : β × (List Bool × List (List Bool)) => p.2.2)
      encP (encList encBits) := (snd _ _).snd'
  have hlen1 : ComputableInPolyTime (fun p : β × (List Bool × List (List Bool)) => p.2.1.length)
      encP encUnary := (encoding_length encBits).comp hm
  have hlen2 : ComputableInPolyTime (fun p : β × (List Bool × List (List Bool)) => p.2.2.length)
      encP encUnary := (length_list encBits).comp hh
  have hlenEq : ComputableInPolyTime
      (fun p : β × (List Bool × List (List Bool)) => decide (p.2.1.length = p.2.2.length))
      encP encBool := decide_eq' hlen1 hlen2
  have hrange : ComputableInPolyTime
      (fun p : β × (List Bool × List (List Bool)) => List.range p.2.1.length)
      encP (encList encUnary) := range.comp hlen1
  have hstepAt : ComputableInPolyTime
      (fun q : (β × (List Bool × List (List Bool))) × ℕ =>
        step (q.1.1, q.1.2.2.take q.2))
      (encPair encP encUnary) (encSum encBool encBool) :=
    hstep.comp ((hb.comp (fst _ _)).prod (listTakeWithInput (hh.comp (fst _ _)) (snd _ _)))
  have hbitAt : ComputableInPolyTime
      (fun q : (β × (List Bool × List (List Bool))) × ℕ => q.1.2.1.getD q.2 false)
      (encPair encP encUnary) encBool :=
    bitsGetDWithInput (hm.comp (fst _ _)) (snd _ _) false
  have hloopBody : ComputableInPolyTime
      (fun q : (β × (List Bool × List (List Bool))) × ℕ =>
        Sum.elim (fun _ => false) (fun bit => decide (bit = q.1.2.1.getD q.2 false))
          (step (q.1.1, q.1.2.2.take q.2)))
      (encPair encP encUnary) encBool :=
    sumElimWithInput hstepAt (const false)
      (decide_eq' (snd _ _) (hbitAt.comp (fst _ _)))
  have hall : ComputableInPolyTime
      (fun p : β × (List Bool × List (List Bool)) =>
        (List.range p.2.1.length).all fun i =>
          Sum.elim (fun _ => false) (fun bit => decide (bit = p.2.1.getD i false))
            (step (p.1, p.2.2.take i)))
      encP encBool :=
    allWithInput hrange hloopBody
  have hfinalStep : ComputableInPolyTime
      (fun p : β × (List Bool × List (List Bool)) => step (p.1, p.2.2))
      encP (encSum encBool encBool) :=
    hstep.comp (hb.prod hh)
  have hfinal : ComputableInPolyTime
      (fun p : β × (List Bool × List (List Bool)) =>
        Sum.elim (fun v' => decide (v' = v)) (fun _ => false) (step (p.1, p.2.2)))
      encP encBool :=
    sumElimWithInput hfinalStep (decide_eq' (snd _ _) (const v)) (const false)
  exact bool_and' (bool_and' hlenEq hall) hfinal

end OracleProtocol

/-! ### Protocol predicates and exponent-bounded compression/kernel classes -/

section Defs

variable {α β : Type}

/-- `(step, oracle)` is an *oracle communication protocol* deciding `B` within communication cost
`cost b` bits from Player 1 to Player 2: Player 1 runs in polynomial time, oracle replies along
executions have lengths polynomially bounded in `|encB b|`, and the protocol halts within `cost b`
Player-1 bits with the exact membership verdict for `B`. -/
structure IsOracleProtocol (encB : β ↪ List Bool) (B : Set β)
    (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (cost : β → ℕ) : Prop where
  /-- Player 1's step function is computable in polynomial time. -/
  step_polyTime : ComputableInPolyTime step (encPair encB (encList encBits))
    (encSum encBool encBool)
  /-- Oracle replies read along each run have lengths polynomially bounded in the input length. -/
  reply_polyBounded : ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧
    ∀ b, ∀ ans ∈ (OracleProtocol.exec step oracle b (cost b + 1)).2.1,
      ans.length ≤ q (encB b).length
  /-- The protocol halts within `cost b` transmitted bits and decides `B`. -/
  decides : ∀ b, ∃ v : Bool,
    (OracleProtocol.exec step oracle b (cost b + 1)).2.2 = some v ∧ (v = true ↔ b ∈ B)

/-- The parameterized problem `(B, κ)` has an oracle communication protocol of cost at most
`h (κ b)`. -/
@[expose] def HasOracleProtocol (encB : β ↪ List Bool) (κ : β → ℕ) (B : Set β)
    (h : ℕ → ℕ) : Prop :=
  ∃ (step : β × List (List Bool) → Bool ⊕ Bool) (oracle : List Bool → List Bool)
    (cost : β → ℕ), IsOracleProtocol encB B step oracle cost ∧ ∀ b, cost b ≤ h (κ b)

/-- The parameterized problem `(B, κ)` has an oracle communication protocol of cost polynomially
bounded in `κ b`. -/
@[expose] def HasPolyOracleProtocol (encB : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop :=
  ∃ h : ℕ → ℕ, PolynomiallyBounded h ∧ HasOracleProtocol encB κ B h

/-- The parameterized problem `(B, κ)` has an oracle communication protocol of communication cost
`O((κ b + 1) ^ e)` bits for a real exponent `e`. -/
@[expose] def HasExpOracleProtocol (encB : β ↪ List Bool) (κ : β → ℕ) (B : Set β)
    (e : ℝ) : Prop :=
  ∃ (h : ℕ → ℕ) (C : ℝ), HasOracleProtocol encB κ B h ∧ ∀ k, (h k : ℝ) ≤ C * ((k : ℝ) + 1) ^ e

/-- The parameterized problem `(A, κ)` has a compression of bit-size `O((κ a + 1) ^ e)` for a real
exponent `e`. -/
@[expose] def HasExpCompression (enc : α ↪ List Bool) (κ : α → ℕ) (A : Set α) (e : ℝ) : Prop :=
  ∃ (B : Set (List Bool)) (K : α → List Bool) (h : ℕ → ℕ) (C : ℝ),
    IsCompression enc κ A encBits B K h ∧ ∀ k, (h k : ℝ) ≤ C * ((k : ℝ) + 1) ^ e

/-- The parameterized problem `(A, κ)` has a kernelization of bit-size and parameter bound
`O((κ a + 1) ^ e)` for a real exponent `e`. -/
@[expose] def HasExpKernel (enc : α ↪ List Bool) (κ : α → ℕ) (A : Set α) (e : ℝ) : Prop :=
  ∃ (K : α → α) (g : ℕ → ℕ) (C : ℝ),
    IsKernelization enc κ A K g ∧ ∀ k, (g k : ℝ) ≤ C * ((k : ℝ) + 1) ^ e

end Defs

/-! ### Bridges between compressions, kernelizations, and oracle protocols -/

section Bridges

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {κ : α → ℕ} {A : Set α}
  {B : Set β}

/-- Any function whose real cast is bounded by `C * (k + 1) ^ e` is polynomially bounded. -/
theorem polynomiallyBounded_of_rpow_le {h : ℕ → ℕ} {C e : ℝ}
    (hh : ∀ k, (h k : ℝ) ≤ C * ((k : ℝ) + 1) ^ e) : PolynomiallyBounded h := by
  refine polynomiallyBounded_iff_le.mpr ⟨⌈max C 1⌉₊, ⌈max e 0⌉₊, fun k => ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 : (h k : ℝ) ≤ (⌈max C 1⌉₊ : ℝ) * (((k : ℝ) + 1) ^ (⌈max e 0⌉₊ : ℕ)) := by
    calc (h k : ℝ)
        ≤ C * ((k : ℝ) + 1) ^ e := hh k
      _ ≤ max C 1 * ((k : ℝ) + 1) ^ e :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
      _ ≤ (⌈max C 1⌉₊ : ℝ) * ((k : ℝ) + 1) ^ e :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.rpow_nonneg (by positivity) _)
      _ ≤ (⌈max C 1⌉₊ : ℝ) * ((k : ℝ) + 1) ^ (max e 0) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk1 (le_max_left _ _))
            (Nat.cast_nonneg _)
      _ ≤ (⌈max C 1⌉₊ : ℝ) * ((k : ℝ) + 1) ^ (⌈max e 0⌉₊ : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk1 (Nat.le_ceil _))
            (Nat.cast_nonneg _)
      _ = (⌈max C 1⌉₊ : ℝ) * (((k : ℝ) + 1) ^ (⌈max e 0⌉₊ : ℕ)) := by rw [Real.rpow_natCast]
  exact_mod_cast h1

theorem HasExpCompression.hasPolyCompression {e : ℝ} (h : HasExpCompression enc κ A e) :
    HasPolyCompression enc κ A :=
  let ⟨B, K, f, _, hK, hf⟩ := h
  ⟨B, K, f, polynomiallyBounded_of_rpow_le hf, hK⟩

theorem HasExpKernel.hasPolyKernel {e : ℝ} (h : HasExpKernel enc κ A e) : HasPolyKernel enc κ A :=
  let ⟨_, g, _, hK, hg⟩ := h
  ⟨_, g, polynomiallyBounded_of_rpow_le hg, hK⟩

theorem HasExpKernel.hasExpCompression {e : ℝ} (h : HasExpKernel enc κ A e) :
    HasExpCompression enc κ A e :=
  let ⟨_, g, C, hK, hg⟩ := h
  ⟨_, _, g, C, hK.isCompression.encode, hg⟩

theorem HasExpOracleProtocol.hasPolyOracleProtocol {e : ℝ}
    (h : HasExpOracleProtocol enc κ A e) : HasPolyOracleProtocol enc κ A :=
  let ⟨f, _, hf, hbound⟩ := h
  ⟨f, polynomiallyBounded_of_rpow_le hbound, hf⟩

/-- **One-bit-reply oracle protocol from a polynomial-time compression.** Sending `f b` bit by bit
to the indicator oracle `m ↦ [decide (m ∈ Z)]` decides `B` with communication cost exactly
`(f b).length`. -/
theorem IsOracleProtocol.of_polyTime_compression {f : β → List Bool} {Z : Set (List Bool)}
    {cost : β → ℕ} (hf : ComputableInPolyTime f encB encBits)
    (hmem : ∀ b, f b ∈ Z ↔ b ∈ B) (hlen : ∀ b, (f b).length ≤ cost b) :
    ∃ (step : β × List (List Bool) → Bool ⊕ Bool) (oracle : List Bool → List Bool),
      IsOracleProtocol encB B step oracle cost := by
  classical
  let emptyVerdict : Bool := decide ([] ∈ Z)
  let step : β × List (List Bool) → Bool ⊕ Bool := fun p =>
    let w := f p.1
    if p.2.length < w.length then Sum.inr (w.getD p.2.length false)
    else if w.length = 0 then Sum.inl emptyVerdict
    else Sum.inl ((p.2.getLastD []).headD false)
  let oracle : List Bool → List Bool := fun m => [decide (m ∈ Z)]
  have hstep : ComputableInPolyTime step (encPair encB (encList encBits))
      (encSum encBool encBool) := by
    let encP := encPair encB (encList encBits)
    have hw : ComputableInPolyTime (fun p : β × List (List Bool) => f p.1) encP encBits :=
      hf.comp (fst _ _)
    have hhist : ComputableInPolyTime (fun p : β × List (List Bool) => p.2) encP
        (encList encBits) := snd _ _
    have hwlen : ComputableInPolyTime (fun p : β × List (List Bool) => (f p.1).length)
        encP encUnary := (encoding_length encBits).comp hw
    have hhlen : ComputableInPolyTime (fun p : β × List (List Bool) => p.2.length)
        encP encUnary := (length_list encBits).comp hhist
    have hbit : ComputableInPolyTime
        (fun p : β × List (List Bool) => Sum.inr ((f p.1).getD p.2.length false) :
          β × List (List Bool) → Bool ⊕ Bool)
        encP (encSum encBool encBool) :=
      (sumInr encBool encBool).comp (bitsGetDWithInput hw hhlen false)
    have hlast : ComputableInPolyTime
        (fun p : β × List (List Bool) => (p.2.reverse.headD []).getD 0 false)
        encP encBool :=
      bitsGetDWithInput
        ((headD (encA := encBits) []).comp ((listReverse encBits).comp hhist))
        (const 0) false
    have hstepEq : step = fun p =>
        if decide (p.2.length < (f p.1).length) then Sum.inr ((f p.1).getD p.2.length false)
        else if decide ((f p.1).length = 0) then Sum.inl emptyVerdict
        else Sum.inl ((p.2.reverse.headD []).getD 0 false) := by
      funext p
      simp only [step, decide_eq_true_eq, List.getLastD_eq_getLast?, List.getLast?_eq_head?_reverse]
      cases p.2.reverse with
      | nil => simp
      | cons a _ => cases a <;> simp
    rw [hstepEq]
    exact ite' (unary_lt' hhlen hwlen) hbit
      (ite' (decide_eq' hwlen (const 0)) (const (Sum.inl emptyVerdict))
        ((sumInl encBool encBool).comp hlast))
  have hprefix : ∀ b k, k ≤ (f b).length →
      OracleProtocol.exec step oracle b k =
        ((f b).take k, OracleProtocol.reconstructHist oracle ((f b).take k), none) := by
    intro b k hk
    induction k with
    | zero => simp [OracleProtocol.exec]
    | succ k ih =>
      have hk' : k < (f b).length := by omega
      have hprev := ih (by omega)
      have hhl : (OracleProtocol.reconstructHist oracle ((f b).take k)).length = k := by
        simp [hk'.le]
      have hst : step (b, OracleProtocol.reconstructHist oracle ((f b).take k)) =
          Sum.inr ((f b)[k]) := by
        simp only [step, hhl, hk', ↓reduceIte, List.getD_eq_getElem _ _ hk']
      simp only [OracleProtocol.exec, hprev, hst, OracleProtocol.reconstructHist_append_singleton,
        List.take_succ_eq_append_getElem hk']
  have hfinal : ∀ b, OracleProtocol.exec step oracle b ((f b).length + 1) =
      (f b, OracleProtocol.reconstructHist oracle (f b), some (decide (f b ∈ Z))) := by
    intro b
    have hpre := hprefix b (f b).length le_rfl
    rw [List.take_length] at hpre
    have hhl : (OracleProtocol.reconstructHist oracle (f b)).length = (f b).length :=
      OracleProtocol.length_reconstructHist _ _
    have hst : step (b, OracleProtocol.reconstructHist oracle (f b)) =
        Sum.inl (decide (f b ∈ Z)) := by
      simp only [step, hhl, lt_self_iff_false, ↓reduceIte]
      cases hw : f b with
      | nil => simp [emptyVerdict]
      | cons x xs =>
        have hne : (x :: xs).length ≠ 0 := by simp
        simp only [hne, ↓reduceIte]
        have hlast : (OracleProtocol.reconstructHist oracle (x :: xs)).getLastD [] =
            oracle (x :: xs) := by
          have : ∃ init, x :: xs = init ++ [(x :: xs).getLast (by simp)] :=
            ⟨(x :: xs).dropLast, (List.dropLast_append_getLast (by simp)).symm⟩
          obtain ⟨init, hinit⟩ := this
          conv_lhs => rw [hinit]
          rw [OracleProtocol.reconstructHist_append_singleton, ← hinit]
          simp
        rw [hlast]
        simp [oracle]
    simp [OracleProtocol.exec, hpre, hst]
  refine ⟨step, oracle, hstep, ⟨fun _ => 1, by fun_prop, fun b ans hans => ?_⟩, fun b => ?_⟩
  · have hstab := OracleProtocol.exec_stable step oracle b (v := decide (f b ∈ Z))
      (by rw [hfinal b]) (Nat.add_le_add_right (hlen b) 1)
    rw [hstab, hfinal b] at hans
    simp only [OracleProtocol.reconstructHist, List.mem_map, List.mem_range] at hans
    obtain ⟨_, _, rfl⟩ := hans
    simp [oracle]
  · have hstab := OracleProtocol.exec_stable step oracle b (v := decide (f b ∈ Z))
      (by rw [hfinal b]) (Nat.add_le_add_right (hlen b) 1)
    refine ⟨decide (f b ∈ Z), by rw [hstab, hfinal b], ?_⟩
    simp [hmem b]

/-- Every kernelization yields an oracle communication protocol with the same bit-size bound. -/
theorem IsKernelization.isOracleProtocol {K : α → α} {g : ℕ → ℕ}
    (hK : IsKernelization enc κ A K g) : HasOracleProtocol enc κ A g := by
  obtain ⟨step, oracle, hProt⟩ := IsOracleProtocol.of_polyTime_compression (B := A) (encB := enc)
    (f := fun a => enc (K a)) (Z := enc '' A) (cost := fun a => (enc (K a)).length)
    ((ComputableInPolyTime.of_eq (f := enc) (encIn := enc) (encOut := encBits) fun _ => rfl).comp
      hK.polyTime)
    (fun a => by rw [enc.injective.mem_set_image]; exact hK.mem_iff a)
    (fun _ => le_rfl)
  exact ⟨step, oracle, fun a => (enc (K a)).length, hProt, hK.length_le⟩

theorem HasPolyKernel.hasPolyOracleProtocol (h : HasPolyKernel enc κ A) :
    HasPolyOracleProtocol enc κ A :=
  let ⟨_, g, hg, hK⟩ := h
  ⟨g, hg, hK.isOracleProtocol⟩

theorem HasExpKernel.hasExpOracleProtocol {e : ℝ} (h : HasExpKernel enc κ A e) :
    HasExpOracleProtocol enc κ A e :=
  let ⟨_, g, C, hK, hg⟩ := h
  ⟨g, C, hK.isOracleProtocol, hg⟩

/-- A compression whose parameter is polynomially bounded in the encoded input length yields an
oracle communication protocol with the same bit-size bound. -/
theorem IsCompression.hasOracleProtocol_of_polyBounded_param {K : α → β} {h : ℕ → ℕ}
    (hK : IsCompression enc κ A encB B K h)
    (hκ : PolyBounded (fun a => (enc a).length) κ) :
    HasOracleProtocol enc κ A h := by
  have hcomp : ComputableInPolyTime (fun a => encB (K a)) enc encBits :=
    (ComputableInPolyTime.of_eq (f := encB) (encIn := encB) (encOut := encBits) fun _ => rfl).comp
      (hK.computableInPolyTime_comp (ComputableInPolyTime.id' (encIn := enc)) hκ)
  obtain ⟨step, oracle, hProt⟩ := IsOracleProtocol.of_polyTime_compression (B := A) (encB := enc)
    (f := fun a => encB (K a)) (Z := encB '' B) (cost := fun a => (encB (K a)).length)
    hcomp (fun a => by rw [encB.injective.mem_set_image]; exact hK.mem_iff a) (fun _ => le_rfl)
  exact ⟨step, oracle, fun a => (encB (K a)).length, hProt, hK.length_le⟩

theorem HasExpCompression.hasExpOracleProtocol_of_polyBounded_param {e : ℝ}
    (h : HasExpCompression enc κ A e) (hκ : PolyBounded (fun a => (enc a).length) κ) :
    HasExpOracleProtocol enc κ A e :=
  let ⟨_, _, f, C, hK, hf⟩ := h
  ⟨f, C, hK.hasOracleProtocol_of_polyBounded_param hκ, hf⟩

/-- Pulling back an oracle communication protocol along a polynomial-time map `g`. -/
theorem IsOracleProtocol.comap {step : β × List (List Bool) → Bool ⊕ Bool}
    {oracle : List Bool → List Bool} {cost : β → ℕ}
    (hProt : IsOracleProtocol encB B step oracle cost) {g : α → β}
    (hg : ComputableInPolyTime g enc encB) (hmem : ∀ a, g a ∈ B ↔ a ∈ A) :
    IsOracleProtocol enc A (fun p => step (g p.1, p.2)) oracle (fun a => cost (g a)) := by
  obtain ⟨q, hq, hrep⟩ := hProt.reply_polyBounded
  obtain ⟨Q, hQ⟩ := hg.polyBounded_length.exists_polynomial
  obtain ⟨cq, dq, hcq⟩ := polynomiallyBounded_iff_le.1 hq
  have hexec : ∀ a fuel,
      OracleProtocol.exec (fun p => step (g p.1, p.2)) oracle a fuel =
        OracleProtocol.exec step oracle (g a) fuel := by
    intro a fuel
    induction fuel with
    | zero => rfl
    | succ fuel ih => simp [OracleProtocol.exec, ih]
  refine ⟨hProt.step_polyTime.comp ((hg.comp (fst _ _)).prod (snd _ _)),
    ⟨fun n => cq * (Q.eval n + 1) ^ dq, by fun_prop, fun a ans hans => ?_⟩, fun a => ?_⟩
  · rw [hexec] at hans
    exact (hrep (g a) ans hans).trans ((hcq _).trans
      (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (Nat.add_le_add_right (hQ a) 1) dq)))
  · rw [hexec]
    obtain ⟨v, hv, hiff⟩ := hProt.decides (g a)
    exact ⟨v, hv, hiff.trans (hmem a)⟩

end Bridges

/-! ### Oracle communication protocol packing collapse theorems -/

section Collapse

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}

/-- Arithmetic helper: if `2 ^ (c + 1) ≤ s ^ t` and `1 ≤ s`, then `c + 1 ≤ s * t`. -/
private theorem add_one_le_mul_of_two_pow_le_pow {c s t : ℕ}
    (h : 2 ^ (c + 1) ≤ s ^ t) : c + 1 ≤ s * t := by
  have hs2 : s ≤ 2 ^ s := Nat.le_of_lt Nat.lt_two_pow_self
  have h1 : 2 ^ (c + 1) ≤ 2 ^ (s * t) := by
    calc 2 ^ (c + 1) ≤ s ^ t := h
      _ ≤ (2 ^ s) ^ t := Nat.pow_le_pow_left hs2 t
      _ = 2 ^ (s * t) := (pow_mul 2 s t).symm
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 h1

/-- **Advice construction for one length.** Given an oracle protocol on `B` and an OR-combining map
`P` that compresses `t n`-tuples of pairwise `r`-related length-`n` instances of `A` to at most
`c n` Player-1 bits with `2 ^ (c n + 1) ≤ (s n) ^ (t n)`, there exists a set of at most
`#T * s n * (n + 1)` realized transcripts covering all length-`n` no-instances of `A`. -/
private theorem exists_oracleProtocol_advice {r : α × α → Bool}
    (hr : Equivalence fun a b => r (a, b) = true)
    (P : List α → β)
    {step : β × List (List Bool) → Bool ⊕ Bool} {oracle : List Bool → List Bool} {cost : β → ℕ}
    (hProt : IsOracleProtocol encB B step oracle cost)
    (t s c : ℕ → ℕ) (n : ℕ) (hs1 : 1 ≤ s n) (hc : 2 ^ (c n + 1) ≤ (s n) ^ (t n))
    (hcost : ∀ l : List α, l.length = t n → (∀ a ∈ l, (enc a).length = n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → cost (P l) ≤ c n)
    (T : Finset α) (hT : ∀ a, (enc a).length ≤ n → ∃ z ∈ T, r (z, a) = true) :
    ∃ S : Finset (List Bool), #S ≤ #T * (s n * (n + 1)) ∧
      (∀ w ∈ S, w.length ≤ c n ∧
        ∃ l : List α, l.length = t n ∧ (∀ a ∈ l, (enc a).length = n) ∧
          (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) ∧ (∀ a ∈ l, a ∉ A) ∧
          (OracleProtocol.exec step oracle (P l) (cost (P l) + 1)).1 = w) ∧
      (∀ a, a ∉ A → (enc a).length = n → ∃ l : List α, l.length = t n ∧ a ∈ l ∧
        (∀ b ∈ l, r (a, b) = true) ∧ (∀ b ∈ l, b ∉ A) ∧
        (OracleProtocol.exec step oracle (P l) (cost (P l) + 1)).1 ∈ S ∧
        (encList enc l).length ≤ t n * (2 * n + 1)) := by
  classical
  let I : Finset α := (Cslib.BitString.shortWords n).preimage enc enc.injective.injOn
  have hI : #I < 2 ^ (n + 1) :=
    (card_le_card_of_injOn enc (fun a ha => mem_preimage.1 ha) enc.injective.injOn).trans_lt
      (Cslib.BitString.card_shortWords_lt n)
  let R : α → Finset α := fun z => I.filter fun a => (enc a).length = n ∧ a ∉ A ∧ r (z, a) = true
  have hR (z a : α) : a ∈ R z ↔ (enc a).length = n ∧ a ∉ A ∧ r (z, a) = true := by
    simp only [R, I, mem_filter, mem_preimage, Cslib.BitString.mem_shortWords,
      and_iff_right_iff_imp]
    exact fun h => h.1.le
  have hlog (z : α) : Nat.log 2 #(R z) ≤ n := by
    have hlt : #(R z) < 2 ^ (n + 1) := (card_filter_le _ _).trans_lt hI
    rcases Nat.eq_zero_or_pos #(R z) with h0 | hpos
    · simp [h0]
    · exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow hpos.ne' hlt)
  let F : (Fin (t n) → α) → List Bool := fun g =>
    (OracleProtocol.exec step oracle (P (List.ofFn g)) (cost (P (List.ofFn g)) + 1)).1
  have hpair (z : α) (g : Fin (t n) → α) (hg : ∀ i, g i ∈ R z) :
      ∀ a ∈ List.ofFn g, ∀ b ∈ List.ofFn g, r (a, b) = true := by
    intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
    exact hr.trans (hr.symm ((hR z _).1 (hg i)).2.2) ((hR z _).1 (hg j)).2.2
  have hFlen (z : α) (g : Fin (t n) → α) (hg : ∀ i, g i ∈ R z) : (F g).length ≤ c n := by
    obtain ⟨v, hv, -⟩ := hProt.decides (P (List.ofFn g))
    have h1 := (OracleProtocol.exec_msgs_length_le step oracle (P (List.ofFn g))
      (cost (P (List.ofFn g)) + 1)).2 v hv
    have h2 : cost (P (List.ofFn g)) ≤ c n := hcost _ List.length_ofFn (fun a ha => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      exact ((hR z _).1 (hg i)).1) (hpair z g hg)
    dsimp only [F]
    omega
  have hcover (z : α) : ∃ S : Finset (List Bool), #S ≤ s n * (n + 1) ∧
      (∀ w ∈ S, ∃ g : Fin (t n) → α, (∀ i, g i ∈ R z) ∧ F g = w) ∧
      ∀ a ∈ R z, ∃ g : Fin (t n) → α, (∀ i, g i ∈ R z) ∧ a ∈ Set.range g ∧ F g ∈ S := by
    obtain ⟨S, hScard, hSmem, hScov⟩ := exists_packing_tupleCover_bits hs1 hc F (R z) (hFlen z)
    exact ⟨S, hScard.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hlog z) 1)), hSmem, hScov⟩
  choose S' hS'card hS'mem hS'cov using hcover
  refine ⟨T.biUnion S', ?_, fun w hw => ?_, fun a ha han => ?_⟩
  · refine card_biUnion_le.trans ?_
    simpa using sum_le_card_nsmul T (fun z => #(S' z)) (s n * (n + 1)) fun z _ => hS'card z
  · obtain ⟨z, -, hwz⟩ := mem_biUnion.1 hw
    obtain ⟨g, hg, rfl⟩ := hS'mem z w hwz
    refine ⟨hFlen z g hg, List.ofFn g, List.length_ofFn, fun a ha => ?_, hpair z g hg,
      fun a ha => ?_, rfl⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      exact ((hR z _).1 (hg i)).1
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      exact ((hR z _).1 (hg i)).2.1
  · obtain ⟨z, hzT, hz⟩ := hT a han.le
    obtain ⟨g, hg, ⟨i, hi⟩, hgS⟩ := hS'cov z a ((hR z a).2 ⟨han, ha, hz⟩)
    refine ⟨List.ofFn g, List.length_ofFn, List.mem_ofFn.2 ⟨i, hi⟩, fun b hb => ?_, fun b hb => ?_,
      mem_biUnion.2 ⟨z, hzT, hgS⟩, ?_⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
      exact hr.trans (hr.symm hz) ((hR z _).1 (hg j)).2.2
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
      exact ((hR z _).1 (hg j)).2.1
    · rw [length_encList]
      have := List.sum_le_length_nsmul ((List.ofFn g).map fun b => 2 * (enc b).length + 1)
        (2 * n + 1) (by
          simp only [List.mem_map, List.mem_ofFn]
          rintro _ ⟨b, ⟨j, rfl⟩, rfl⟩
          rw [((hR z _).1 (hg j)).1])
      simpa using this

/-- **Bounded-communication oracle protocols for OR-packed tuples put the complement in `NP/poly`.**
Let `r` be a polynomial equivalence relation on `(α, enc)`, let `P : List α → β` be a
polynomial-time OR-combiner on nonempty lists of pairwise `r`-related instances, and let `B` have
an oracle communication protocol `(step, oracle, cost)`. If for polynomially bounded `t, s`
(`1 ≤ s n`) and bounds `c n` with `2 ^ (c n + 1) ≤ (s n) ^ (t n)`, every `t n`-tuple of pairwise
`r`-related length-`n` instances satisfies `cost (P l) ≤ c n`, then `Aᶜ ∈ NPPoly enc`. -/
theorem compl_mem_NPPoly_of_oracleProtocol_packing (D : Decoder enc) {r : α × α → Bool}
    (hr : IsPolyEquivalence enc r) {P : List α → β}
    (hP : ComputableInPolyTime P (encList enc) encB)
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (P l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {step : β × List (List Bool) → Bool ⊕ Bool} {oracle : List Bool → List Bool} {cost : β → ℕ}
    (hProt : IsOracleProtocol encB B step oracle cost)
    {t s c : ℕ → ℕ} (ht : PolynomiallyBounded t) (hs : PolynomiallyBounded s)
    (hs1 : ∀ n, 1 ≤ s n) (hc : ∀ n, 2 ^ (c n + 1) ≤ (s n) ^ (t n))
    (hcost : ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length = n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → cost (P l) ≤ c n) :
    Aᶜ ∈ NPPoly enc := by
  classical
  obtain ⟨cR, hcR, hT⟩ := hr.classes
  choose T hTc hT using hT
  choose S hScard hSsound hScomplete using fun n =>
    exists_oracleProtocol_advice (A := A) (B := B) hr.equivalence P hProt t s c n (hs1 n) (hc n)
      (hcost n) (T n) (hT n)
  obtain ⟨Q, hQ⟩ := (PolyBounded.of_polynomiallyBounded id
    (show PolynomiallyBounded fun n => t n * (2 * n + 1) by fun_prop)).exists_polynomial
  obtain ⟨QP, hQP⟩ := hP.polyBounded_length.exists_polynomial
  obtain ⟨qRep, hqRep, hRepBound⟩ := hProt.reply_polyBounded
  obtain ⟨cq, dq, hcq⟩ := polynomiallyBounded_iff_le.1 hqRep
  -- Advice for length `n`: list of realized transcripts `(msgs, reconstructHist oracle msgs)`
  let encEntry : List Bool × List (List Bool) ↪ List Bool := encPair encBits (encList encBits)
  let adv : ℕ → List Bool := fun n =>
    encList encEntry ((S n).toList.map fun w => (w, OracleProtocol.reconstructHist oracle w))
  let D' : Decoder (encList encEntry) :=
    Decoder.list (Decoder.pair Decoder.bits (Decoder.list Decoder.bits))
  let check : (List Bool × α) × List α → Bool := fun p =>
    decide (p.1.2 ∈ p.2) && p.2.all (fun b => r (p.1.2, b)) &&
      decide ((encList enc p.2).length ≤ Q.eval (enc p.1.2).length) &&
      (D'.decode p.1.1).any (fun entry =>
        OracleProtocol.verifyTranscript step (P p.2) entry.1 entry.2 false)
  have hcheck : ComputableInPolyTime check (encPair (encPair encBits enc) (encList enc))
      encBool := by
    let encIn := encPair (encPair encBits enc) (encList enc)
    have hx : ComputableInPolyTime (fun p : (List Bool × α) × List α => p.1.2) encIn enc :=
      (fst _ _).snd'
    have hl : ComputableInPolyTime (fun p : (List Bool × α) × List α => p.2) encIn (encList enc) :=
      snd _ _
    have hw : ComputableInPolyTime (fun p : (List Bool × α) × List α => p.1.1) encIn encBits :=
      (fst _ _).fst'
    have hvt := OracleProtocol.computableInPolyTime_verifyTranscript hProt.step_polyTime false
    have hany : ComputableInPolyTime
        (fun p : (List Bool × α) × List α =>
          (D'.decode p.1.1).any (fun entry =>
            OracleProtocol.verifyTranscript step (P p.2) entry.1 entry.2 false))
        encIn encBool :=
      anyWithInput (D'.computableInPolyTime.comp hw)
        (hvt.comp ((hP.comp (hl.comp (fst _ _))).prod (snd _ _)))
    refine bool_and' (bool_and' (bool_and' (decide_mem hl hx) ?_) ?_) hany
    · exact allWithInput hl (hr.polyTime.comp ((hx.comp (fst _ enc)).prod (snd _ enc)))
    · exact unary_le' ((encoding_length (encList enc)).comp hl)
        ((unary_eval Q).comp ((encoding_length enc).comp hx))
  have hNP : {x : List Bool × α | ∃ l, check (x, l) = true} ∈ NP (encPair encBits enc) := by
    refine mem_NP_of_witness (p := Q) (R := fun x l => check (x, l) = true) (Decoder.list D) hcheck
      (fun _ _ => Iff.rfl) fun x l hl => ⟨l, hl, ?_⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact hl.1.2.trans (Q.eval_mono (length_le_encPair_right _ _ _))
  refine ⟨adv, ?_, _, hNP, fun a => ?_⟩
  · -- Polynomial bound on advice length
    have hc_le (n : ℕ) : c n ≤ s n * t n := by
      have := add_one_le_mul_of_two_pow_le_pow (hc n)
      omega
    let M : ℕ → ℕ := fun n => cq * (QP.eval (Q.eval n) + 1) ^ dq
    let entryBound : ℕ → ℕ := fun n => 2 * (s n * t n) + 1 + (s n * t n) * (2 * M n + 1)
    refine PolynomiallyBounded.mono_of_le
      (g := fun n => cR n * (s n * (n + 1)) * (2 * entryBound n + 1)) (by fun_prop) fun n => ?_
    simp only [adv, length_encList]
    have hsum := List.sum_le_length_nsmul
      ((((S n).toList.map fun w => (w, OracleProtocol.reconstructHist oracle w)).map fun e =>
        2 * (encEntry e).length + 1))
      (2 * entryBound n + 1) (by
        simp only [List.mem_map, Finset.mem_toList]
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        obtain ⟨hwlen, l, hllen, hlenl, _, _, hweq⟩ := hSsound n w hw
        have hlenc : (encList enc l).length ≤ Q.eval n := by
          rw [length_encList]
          have hls := List.sum_le_length_nsmul (l.map fun b => 2 * (enc b).length + 1)
            (2 * n + 1) (by
              simp only [List.mem_map]
              rintro _ ⟨b, hb, rfl⟩
              rw [hlenl b hb])
          simp only [List.length_map, hllen, smul_eq_mul] at hls
          exact hls.trans (hQ n)
        have hPenc : (encB (P l)).length ≤ QP.eval (Q.eval n) :=
          (hQP l).trans (QP.eval_mono hlenc)
        have hhistLen : (encList encBits (OracleProtocol.reconstructHist oracle w)).length ≤
            (s n * t n) * (2 * M n + 1) := by
          rw [length_encList]
          have hhs := List.sum_le_length_nsmul
            ((OracleProtocol.reconstructHist oracle w).map fun ans => 2 * (encBits ans).length + 1)
            (2 * M n + 1) (by
              simp only [List.mem_map]
              rintro _ ⟨ans, hans, rfl⟩
              rw [← hweq, ← OracleProtocol.exec_hist_eq_reconstructHist] at hans
              have h1 := hRepBound (P l) ans hans
              have h2 : qRep (encB (P l)).length ≤ M n :=
                (hcq _).trans (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left
                  (Nat.add_le_add_right hPenc 1) dq))
              simp only [encBits_apply]
              omega)
          simp only [List.length_map, OracleProtocol.length_reconstructHist, smul_eq_mul] at hhs
          exact hhs.trans (Nat.mul_le_mul_right _ (hwlen.trans (hc_le n)))
        have hentry : (encEntry (w, OracleProtocol.reconstructHist oracle w)).length ≤
            entryBound n := by
          simp only [encEntry, length_encPair, encBits_apply, entryBound]
          have := hwlen.trans (hc_le n)
          omega
        omega)
    simp only [List.length_map, Finset.length_toList, smul_eq_mul] at hsum
    exact hsum.trans (Nat.mul_le_mul_right _ ((hScard n).trans (Nat.mul_le_mul_right _ (hTc n))))
  · -- Correctness of the `NP/poly` verifier
    have hdec : D'.decode (adv (enc a).length) =
        (S (enc a).length).toList.map fun w => (w, OracleProtocol.reconstructHist oracle w) :=
      D'.decode_enc _
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, check, hdec, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_map, Finset.mem_toList]
    constructor
    · intro ha
      obtain ⟨l, _, hal, hrel, hno, hS, hlen⟩ := hScomplete (enc a).length a ha rfl
      have hpair : ∀ b ∈ l, ∀ b' ∈ l, r (b, b') = true := fun b hb b' hb' =>
        hr.equivalence.trans (hr.equivalence.symm (hrel b hb)) (hrel b' hb')
      obtain ⟨v, hv, hviff⟩ := hProt.decides (P l)
      have hnotB : P l ∉ B := by
        rw [hOR l (List.ne_nil_of_mem hal) hpair]
        exact fun ⟨b, hb, hbA⟩ => hno b hb hbA
      have hvfalse : v = false := by
        cases v with
        | false => rfl
        | true => exact absurd (hviff.1 rfl) hnotB
      subst hvfalse
      have hvt := OracleProtocol.verifyTranscript_of_exec step oracle (P l) hv
      rw [OracleProtocol.exec_hist_eq_reconstructHist] at hvt
      exact ⟨l, ⟨⟨⟨hal, hrel⟩, hlen.trans (hQ (enc a).length)⟩,
        ⟨_, ⟨_, hS, rfl⟩, hvt⟩⟩⟩
    · rintro ⟨l, ⟨⟨⟨hal, hrel⟩, _⟩, ⟨entry, ⟨w, _, rfl⟩, hvt⟩⟩⟩ haA
      have hpair : ∀ b ∈ l, ∀ b' ∈ l, r (b, b') = true := fun b hb b' hb' =>
        hr.equivalence.trans (hr.equivalence.symm (hrel b hb)) (hrel b' hb')
      have hex := OracleProtocol.exec_of_verifyTranscript step oracle (P l) w false hvt
      obtain ⟨v, hv, hviff⟩ := hProt.decides (P l)
      have hvfalse : v = false :=
        OracleProtocol.exec_verdict_unique step oracle (P l) hv (by rw [hex])
      have hnotB : P l ∉ B := fun hB => by
        have := hviff.2 hB
        simp [hvfalse] at this
      exact hnotB ((hOR l (List.ne_nil_of_mem hal) hpair).2 ⟨a, hal, haA⟩)

/-- **Oracle communication packing collapse for `NP`-hard problems.** If an `NP`-hard problem `A`
has a polynomial-time OR-combining map `P` on `r`-equivalent instances into a problem `B` with an
oracle communication protocol whose cost `c n` on `t n`-tuples of length-`≤ n` instances satisfies
`2 ^ (c n + 1) ≤ (s n) ^ (t n)` for polynomially bounded `t, s` (`1 ≤ s n`), then `coNP ⊆ NP/poly`
for every encoding. -/
theorem coNP_subset_NPPoly_of_oracleProtocol_packing (hA : NPHard enc A) {r : α × α → Bool}
    (hr : IsPolyEquivalence enc r) {P : List α → β}
    (hP : ComputableInPolyTime P (encList enc) encB)
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (P l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {step : β × List (List Bool) → Bool ⊕ Bool} {oracle : List Bool → List Bool} {cost : β → ℕ}
    (hProt : IsOracleProtocol encB B step oracle cost)
    {t s c : ℕ → ℕ} (ht : PolynomiallyBounded t) (hs : PolynomiallyBounded s)
    (hs1 : ∀ n, 1 ≤ s n) (hc : ∀ n, 2 ^ (c n + 1) ≤ (s n) ^ (t n))
    (hcost : ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length ≤ n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → cost (P l) ≤ c n)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  obtain ⟨red, hred, hSAT⟩ := hA encCNF SAT CookLevin.SAT_npComplete.1
  obtain ⟨q, hq⟩ := hred.polyBounded_length.exists_polynomial
  have hUNSAT : SATᶜ ∈ NPPoly encCNF := by
    refine compl_mem_NPPoly_of_oracleProtocol_packing (B := B) cnfDecoder (hr.comap hred)
      (hP.comp (ComputableInPolyTime.map hred)) (fun l hl hrel => ?_) hProt
      (t := fun n => t (q.eval n)) (s := fun n => s (q.eval n)) (c := fun n => c (q.eval n))
      (ht.comp (PolynomiallyBounded.polynomial_eval q))
      (hs.comp (PolynomiallyBounded.polynomial_eval q))
      (fun n => hs1 (q.eval n)) (fun n => hc (q.eval n)) fun n l hlen hl hrel => ?_
    · rw [Function.comp_apply, hOR (l.map red) (by simpa using hl) (by simpa using hrel)]
      simp only [List.mem_map, exists_exists_and_eq_and, hSAT]
    · exact hcost (q.eval n) (l.map red) (by simpa using hlen)
        (by
          simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          exact fun a ha => (hq a).trans (q.eval_mono (hl a ha).le))
        (by simpa using hrel)
  intro C hC
  have hred' : PolyTimeReducible encC encCNF Cᶜ SAT := CookLevin.SAT_npComplete.2 encC Cᶜ hC
  simpa using hred'.compl.mem_NPPoly hUNSAT

/-- `NP ⊆ coNP/poly` form of `coNP_subset_NPPoly_of_oracleProtocol_packing`. -/
theorem NP_subset_coNPPoly_of_oracleProtocol_packing (hA : NPHard enc A) {r : α × α → Bool}
    (hr : IsPolyEquivalence enc r) {P : List α → β}
    (hP : ComputableInPolyTime P (encList enc) encB)
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (P l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {step : β × List (List Bool) → Bool ⊕ Bool} {oracle : List Bool → List Bool} {cost : β → ℕ}
    (hProt : IsOracleProtocol encB B step oracle cost)
    {t s c : ℕ → ℕ} (ht : PolynomiallyBounded t) (hs : PolynomiallyBounded s)
    (hs1 : ∀ n, 1 ≤ s n) (hc : ∀ n, 2 ^ (c n + 1) ≤ (s n) ^ (t n))
    (hcost : ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length ≤ n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → cost (P l) ≤ c n)
    {γ : Type} (encC : γ ↪ List Bool) : NP encC ⊆ coNPPoly encC :=
  coNP_subset_NPPoly_iff.1
    (coNP_subset_NPPoly_of_oracleProtocol_packing hA hr hP hOR hProt ht hs hs1 hc hcost encC)

/-- Polynomial-hierarchy collapse `PH = Σ₃` from bounded-communication oracle packing. -/
theorem PH_eq_SigmaP_three_of_oracleProtocol_packing (hA : NPHard enc A) {r : α × α → Bool}
    (hr : IsPolyEquivalence enc r) {P : List α → β}
    (hP : ComputableInPolyTime P (encList enc) encB)
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (P l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {step : β × List (List Bool) → Bool ⊕ Bool} {oracle : List Bool → List Bool} {cost : β → ℕ}
    (hProt : IsOracleProtocol encB B step oracle cost)
    {t s c : ℕ → ℕ} (ht : PolynomiallyBounded t) (hs : PolynomiallyBounded s)
    (hs1 : ∀ n, 1 ≤ s n) (hc : ∀ n, 2 ^ (c n + 1) ≤ (s n) ^ (t n))
    (hcost : ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length ≤ n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → cost (P l) ≤ c n)
    {γ : Type} (encC : γ ↪ List Bool) : PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly
    (coNP_subset_NPPoly_of_oracleProtocol_packing hA hr hP hOR hProt ht hs hs1 hc hcost)

/-! ### Cross-compositions and OR-distillations with polynomial-cost oracle protocols -/

private def dedup [DecidableEq α] (l : List α) : List α :=
  l.eraseDupsBy fun a b => decide (a = b)

private theorem mem_dedup [DecidableEq α] {l : List α} {a : α} : a ∈ dedup l ↔ a ∈ l :=
  List.mem_eraseDupsBy_eq

private theorem log_length_dedup_le [DecidableEq α] {l : List α} {n : ℕ}
    (hl : ∀ a ∈ l, (enc a).length ≤ n) : Nat.log 2 (dedup l).length ≤ n := by
  have hnodup : ((dedup l).map enc).Nodup := (List.nodup_eraseDupsBy_eq _).map enc.injective
  have hlt : (dedup l).length < 2 ^ (n + 1) := by
    have := (card_le_card (t := Cslib.BitString.shortWords n) fun w hw => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
      exact Cslib.BitString.mem_shortWords.2 (hl a (mem_dedup.1 ha))).trans_lt
      (Cslib.BitString.card_shortWords_lt n)
    rwa [List.toFinset_card_of_nodup hnodup, List.length_map] at this
  rcases Nat.eq_zero_or_pos (dedup l).length with h0 | hpos
  · simp [h0]
  · exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow hpos.ne' hlt)

/-- **Cross-composition with a polynomial-cost oracle protocol collapses `coNP ⊆ NP/poly`.**
Extends cross-composition kernelization lower bounds from polynomial compressions to multi-round
oracle communication protocols of cost polynomial in the parameter. -/
theorem coNP_subset_NPPoly_of_orCrossComposes_oracleProtocol {κ : β → ℕ}
    (hA : NPHard enc A) (hAB : ORCrossComposes enc A encB κ B)
    (hB : HasPolyOracleProtocol encB κ B) {γ : Type} (encC : γ ↪ List Bool) :
    coNP encC ⊆ NPPoly encC := by
  classical
  obtain ⟨r, C, g, hr, hg, hC⟩ := hAB
  obtain ⟨h, hh, step, oracle, cost, hProt, hcostB⟩ := hB
  obtain ⟨cg, dg, hcg⟩ := polynomiallyBounded_iff_le.1 hg
  obtain ⟨ch, dh, hch⟩ := polynomiallyBounded_iff_le.1 hh
  let P : List α → β := fun l => C (dedup l)
  have hdedup : ComputableInPolyTime (dedup (α := α)) (encList enc) (encList enc) :=
    eraseDupsByWithInput id' (decide_eq' ((fst _ _).snd') (snd _ _))
  have hP : ComputableInPolyTime P (encList enc) encB := hC.polyTime.comp hdedup
  let c : ℕ → ℕ := fun n => ch * (cg * (2 * n + 1) ^ dg + 1) ^ dh
  let t : ℕ → ℕ := fun n => c n + 1
  refine coNP_subset_NPPoly_of_oracleProtocol_packing hA hr hP (fun l hl hrel => ?_) hProt
    (t := t) (s := fun _ => 2) (c := c) (by fun_prop) (by fun_prop) (fun _ => by omega)
    (fun _ => le_rfl) (fun n l hlen hl hrel => ?_) encC
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
    have hne : dedup l ≠ [] := List.ne_nil_of_mem (mem_dedup.2 ha)
    have hrel' : ∀ u ∈ dedup l, ∀ v ∈ dedup l, r (u, v) = true :=
      fun u hu v hv => hrel u (mem_dedup.1 hu) v (mem_dedup.1 hv)
    rw [hC.mem_iff _ hne hrel']
    simp only [mem_dedup]
  · have hlne : l ≠ [] := List.ne_nil_of_length_pos (hlen ▸ Nat.succ_pos _)
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hlne
    have hne : dedup l ≠ [] := List.ne_nil_of_mem (mem_dedup.2 ha)
    have hrel' : ∀ u ∈ dedup l, ∀ v ∈ dedup l, r (u, v) = true :=
      fun u hu v hv => hrel u (mem_dedup.1 hu) v (mem_dedup.1 hv)
    have hlen' : ∀ u ∈ dedup l, (enc u).length ≤ n := fun u hu => hl u (mem_dedup.1 hu)
    have hκ : κ (P l) ≤ cg * (2 * n + 1) ^ dg := by
      refine (hC.parameter_le n _ hne hrel' hlen').trans ((hcg _).trans ?_)
      have hlog := log_length_dedup_le (enc := enc) hl
      exact Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)
    exact (hcostB (P l)).trans ((hch _).trans
      (Nat.mul_le_mul_left ch (Nat.pow_le_pow_left (Nat.add_le_add_right hκ 1) dh)))

/-- Contrapositive: under `coNP ⊄ NP/poly`, no problem receiving an OR-cross-composition from an
`NP`-hard problem has a polynomial-cost oracle communication protocol. -/
theorem not_hasPolyOracleProtocol_of_orCrossComposes {κ : β → ℕ}
    (hA : NPHard enc A) (hAB : ORCrossComposes enc A encB κ B)
    {γ : Type} {encC : γ ↪ List Bool} (hcoNP : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ HasPolyOracleProtocol encB κ B :=
  fun hB => hcoNP (coNP_subset_NPPoly_of_orCrossComposes_oracleProtocol hA hAB hB encC)

/-- Polynomial-hierarchy collapse from an OR-cross-composition and a polynomial-cost oracle
communication protocol. -/
theorem PH_eq_SigmaP_three_of_orCrossComposes_oracleProtocol {κ : β → ℕ}
    (hA : NPHard enc A) (hAB : ORCrossComposes enc A encB κ B)
    (hB : HasPolyOracleProtocol encB κ B) {γ : Type} (encC : γ ↪ List Bool) :
    PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly
    (coNP_subset_NPPoly_of_orCrossComposes_oracleProtocol hA hAB hB)

/-! ### Real-exponent packing threshold and general degree-`d` packing lower bounds -/

/-- **Real-exponent packing threshold.** For any integer degree `d ≥ 1`, any real exponent `e < d`,
constant `C`, and parameter-blowup constants `K, E`, there is a polynomially bounded positive
function `r : ℕ → ℕ` such that every natural number `m` satisfying
`m ≤ C * (K * r n * (n + 1) ^ E + 1) ^ e` is strictly less than `(r n) ^ d`. -/
theorem exists_poly_packing_threshold {d : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : e < d)
    (C : ℝ) (K E : ℕ) :
    ∃ r : ℕ → ℕ, PolynomiallyBounded r ∧ (∀ n, 1 ≤ r n) ∧
      ∀ n m : ℕ, (m : ℝ) ≤ C * ((K * r n * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e → m < (r n) ^ d := by
  by_cases he0 : e ≤ 0
  · refine ⟨fun _ => max 1 (⌈C⌉₊ + 1), by fun_prop, fun _ => le_max_left _ _, fun n m hm => ?_⟩
    have hbase : (1 : ℝ) ≤ ((K * max 1 (⌈C⌉₊ + 1) * (n + 1) ^ E + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos _
    have hrpow : ((K * max 1 (⌈C⌉₊ + 1) * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase he0
    have hmC : (m : ℝ) ≤ max C 0 := by
      calc (m : ℝ)
          ≤ C * ((K * max 1 (⌈C⌉₊ + 1) * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e := hm
        _ ≤ max C 0 * ((K * max 1 (⌈C⌉₊ + 1) * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
        _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left hrpow (le_max_right _ _)
        _ = max C 0 := mul_one _
    have hm1 : m ≤ ⌈C⌉₊ := by
      by_cases hC0 : C ≤ 0
      · have : (m : ℝ) ≤ 0 := hmC.trans (by simp [hC0])
        have hm0 : m = 0 := by exact_mod_cast le_antisymm this (Nat.cast_nonneg m)
        omega
      · push Not at hC0
        have : (m : ℝ) ≤ (⌈C⌉₊ : ℝ) := (hmC.trans (by simp [hC0.le])).trans (Nat.le_ceil C)
        exact_mod_cast this
    have hpow : max 1 (⌈C⌉₊ + 1) ≤ (max 1 (⌈C⌉₊ + 1)) ^ d :=
      Nat.le_self_pow (by omega) _
    have hlt : m < max 1 (⌈C⌉₊ + 1) := lt_of_le_of_lt hm1 (lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_max_right _ _))
    exact lt_of_lt_of_le hlt hpow
  · push Not at he0
    set ε : ℝ := (d : ℝ) - e
    have hε : 0 < ε := sub_pos.mpr he
    set A : ℕ := ⌈max C 1⌉₊ * (K + 1) ^ d + 1
    set M : ℕ := ⌈1 / ε⌉₊ + 1
    have hMε : (1 : ℝ) ≤ (M : ℝ) * ε := by
      have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈1 / ε⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ _
      have h3 : (1 / ε) * ε ≤ (M : ℝ) * ε := mul_le_mul_of_nonneg_right (h1.trans h2) hε.le
      rwa [one_div_mul_cancel hε.ne'] at h3
    let r : ℕ → ℕ := fun n => (A * (n + 1) ^ (E * d) + 1) ^ M
    refine ⟨r, by fun_prop, fun n => Nat.one_le_pow M _ (Nat.succ_pos _), fun n m hm => ?_⟩
    set X : ℕ := A * (n + 1) ^ (E * d) + 1
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.succ_pos _
    have hr_pos : 1 ≤ r n := Nat.one_le_pow M _ (Nat.succ_pos _)
    have harg : ((K * r n * (n + 1) ^ E + 1 : ℕ) : ℝ) ≤
        (((K + 1) * (n + 1) ^ E : ℕ) : ℝ) * (r n : ℝ) := by
      have hnat : K * r n * (n + 1) ^ E + 1 ≤ (K + 1) * (n + 1) ^ E * r n := by
        have h1 : 1 ≤ (n + 1) ^ E * r n :=
          Nat.mul_pos (Nat.one_le_pow E _ (Nat.succ_pos _)) hr_pos
        calc K * r n * (n + 1) ^ E + 1
            ≤ K * r n * (n + 1) ^ E + (n + 1) ^ E * r n := Nat.add_le_add_left h1 _
          _ = (K + 1) * (n + 1) ^ E * r n := by ring
      exact_mod_cast hnat
    have hfactor : (((K + 1) * (n + 1) ^ E : ℕ) : ℝ) ^ e ≤
        (((K + 1) ^ d * (n + 1) ^ (E * d) : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ (((K + 1) * (n + 1) ^ E : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.succ_pos K) (Nat.one_le_pow E _ (Nat.succ_pos _))
      calc (((K + 1) * (n + 1) ^ E : ℕ) : ℝ) ^ e
          ≤ (((K + 1) * (n + 1) ^ E : ℕ) : ℝ) ^ (d : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 he.le
        _ = ((((K + 1) * (n + 1) ^ E : ℕ) : ℝ)) ^ d := Real.rpow_natCast _ d
        _ = (((K + 1) ^ d * (n + 1) ^ (E * d) : ℕ) : ℝ) := by
            push_cast
            rw [mul_pow, ← pow_mul]
    have hmA : (m : ℝ) ≤ (A : ℝ) * ((n + 1) ^ (E * d) : ℝ) * (r n : ℝ) ^ e := by
      have hC1 : C ≤ (⌈max C 1⌉₊ : ℝ) := (le_max_left C 1).trans (Nat.le_ceil _)
      have hrpow_le : ((K * r n * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e ≤
          ((((K + 1) * (n + 1) ^ E : ℕ) : ℝ) ^ e) * (r n : ℝ) ^ e := by
        calc ((K * r n * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e
            ≤ ((((K + 1) * (n + 1) ^ E : ℕ) : ℝ) * (r n : ℝ)) ^ e :=
              Real.rpow_le_rpow (by positivity) harg he0.le
          _ = ((((K + 1) * (n + 1) ^ E : ℕ) : ℝ) ^ e) * (r n : ℝ) ^ e :=
              Real.mul_rpow (by positivity) (by positivity)
      calc (m : ℝ)
          ≤ C * ((K * r n * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e := hm
        _ ≤ (⌈max C 1⌉₊ : ℝ) * ((K * r n * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e :=
            mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg (by positivity) _)
        _ ≤ (⌈max C 1⌉₊ : ℝ) * (((((K + 1) * (n + 1) ^ E : ℕ) : ℝ) ^ e) * (r n : ℝ) ^ e) :=
            mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg _)
        _ ≤ (⌈max C 1⌉₊ : ℝ) * ((((K + 1) ^ d * (n + 1) ^ (E * d) : ℕ) : ℝ) * (r n : ℝ) ^ e) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfactor (by positivity))
              (Nat.cast_nonneg _)
        _ = ((⌈max C 1⌉₊ * (K + 1) ^ d : ℕ) : ℝ) * ((n + 1) ^ (E * d) : ℝ) * (r n : ℝ) ^ e := by
            push_cast; ring
        _ ≤ (A : ℝ) * ((n + 1) ^ (E * d) : ℝ) * (r n : ℝ) ^ e := by
            have hA' : ((⌈max C 1⌉₊ * (K + 1) ^ d : ℕ) : ℝ) ≤ (A : ℝ) := by
              exact_mod_cast Nat.le_succ _
            gcongr
    have hX_le : (X : ℝ) ≤ (r n : ℝ) ^ ε := by
      calc (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (X : ℝ) ^ ((M : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le hX1 hMε
        _ = ((X : ℝ) ^ (M : ℝ)) ^ ε := Real.rpow_mul (by positivity) _ _
        _ = ((X : ℝ) ^ M) ^ ε := by rw [Real.rpow_natCast]
        _ = (r n : ℝ) ^ ε := by simp [r, X]
    have hlt_AX : (A : ℝ) * ((n + 1) ^ (E * d) : ℝ) < (X : ℝ) := by
      have : (X : ℝ) = (A : ℝ) * ((n + 1) ^ (E * d) : ℝ) + 1 := by simp [X]
      linarith
    have hrpow_pos : (0 : ℝ) < (r n : ℝ) ^ e := Real.rpow_pos_of_pos (by exact_mod_cast hr_pos) e
    have hfinal : (m : ℝ) < ((r n ^ d : ℕ) : ℝ) := by
      calc (m : ℝ)
          ≤ (A : ℝ) * ((n + 1) ^ (E * d) : ℝ) * (r n : ℝ) ^ e := hmA
        _ < (X : ℝ) * (r n : ℝ) ^ e := mul_lt_mul_of_pos_right hlt_AX hrpow_pos
        _ ≤ (r n : ℝ) ^ ε * (r n : ℝ) ^ e := mul_le_mul_of_nonneg_right hX_le hrpow_pos.le
        _ = (r n : ℝ) ^ (ε + e) := (Real.rpow_add (by exact_mod_cast hr_pos) _ _).symm
        _ = (r n : ℝ) ^ (d : ℝ) := by simp [ε]
        _ = ((r n ^ d : ℕ) : ℝ) := by rw [Real.rpow_natCast, ← Nat.cast_pow]
    exact_mod_cast hfinal

/-- **Degree-`d` OR-packing lower bound for sub-degree oracle communication protocols.**
If an `NP`-hard problem `A` has a polynomial-time OR-combining map `P` on `r`-equivalent
instances such that any list of `s ^ d` (`s ≥ 1`) pairwise `r`-related instances of length `≤ n`
maps to a `B`-instance with parameter at most `K * s * (n + 1) ^ E`, then for every real `e < d`,
any `O(k ^ e)`-bit oracle communication protocol for `(B, κ)` collapses `coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_expOracleProtocol_packing {κ : β → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {e : ℝ} (he : e < d) (hA : NPHard enc A) {r : α × α → Bool} (hr : IsPolyEquivalence enc r)
    {P : List α → β} (hP : ComputableInPolyTime P (encList enc) encB)
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (P l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {K E : ℕ}
    (hparam : ∀ n s (l : List α), 1 ≤ s → l.length = s ^ d →
      (∀ a ∈ l, (enc a).length ≤ n) → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      κ (P l) ≤ K * s * (n + 1) ^ E)
    (hB : HasExpOracleProtocol encB κ B e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  obtain ⟨h, C, ⟨step, oracle, cost, hProt, hcostB⟩, hbound⟩ := hB
  set e' : ℝ := max e 0
  have he'0 : 0 ≤ e' := le_max_right _ _
  have he'd : e' < d := max_lt he (by exact_mod_cast (by omega : 0 < d))
  obtain ⟨rn, hrn_poly, hrn_pos, hthresh⟩ :=
    exists_poly_packing_threshold hd he'd (max C 0) K E
  let t : ℕ → ℕ := fun n => (rn n) ^ d
  let c : ℕ → ℕ := fun n => t n - 1
  have ht_pos (n : ℕ) : 1 ≤ t n := Nat.one_le_pow d _ (hrn_pos n)
  refine coNP_subset_NPPoly_of_oracleProtocol_packing hA hr hP hOR hProt
    (t := t) (s := fun _ => 2) (c := c) (by fun_prop) (by fun_prop) (fun _ => by omega)
    (fun n => by simp [c, Nat.sub_add_cancel (ht_pos n)])
    (fun n l hlen hl hrel => ?_) encC
  have hκ := hparam n (rn n) l (hrn_pos n) hlen hl hrel
  have hm : (cost (P l) : ℝ) ≤
      max C 0 * ((K * rn n * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e' := by
    have h1 : (cost (P l) : ℝ) ≤ (h (κ (P l)) : ℝ) := by exact_mod_cast hcostB (P l)
    have h2 : (h (κ (P l)) : ℝ) ≤ C * ((κ (P l) : ℝ) + 1) ^ e := hbound (κ (P l))
    have h3 : C * ((κ (P l) : ℝ) + 1) ^ e ≤ max C 0 * ((κ (P l) : ℝ) + 1) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
    have h4 : ((κ (P l) : ℝ) + 1) ^ e ≤ ((κ (P l) : ℝ) + 1) ^ e' :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) (κ (P l))])
        (le_max_left _ _)
    have h5 : ((κ (P l) : ℝ) + 1) ^ e' ≤ ((K * rn n * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e' := by
      refine Real.rpow_le_rpow (by positivity) ?_ he'0
      exact_mod_cast Nat.add_le_add_right hκ 1
    exact (h1.trans (h2.trans h3)).trans
      (mul_le_mul_of_nonneg_left (h4.trans h5) (le_max_right _ _))
  have hlt : cost (P l) < t n := hthresh n (cost (P l)) hm
  dsimp only [c]
  omega

/-- **Degree-`d` OR-packing lower bound for sub-degree compressions.**
Same packing interface as `coNP_subset_NPPoly_of_expOracleProtocol_packing`, for `HasExpCompression`
(without requiring `κ` to be globally polynomially bounded in `|encB b|`, only along `P`). -/
theorem coNP_subset_NPPoly_of_expCompression_packing {κ : β → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {e : ℝ} (he : e < d) (hA : NPHard enc A) {r : α × α → Bool} (hr : IsPolyEquivalence enc r)
    {P : List α → β} (hP : ComputableInPolyTime P (encList enc) encB)
    (hκPoly : PolyBounded (fun l : List α => (encList enc l).length) (fun l => κ (P l)))
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (P l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {K E : ℕ}
    (hparam : ∀ n s (l : List α), 1 ≤ s → l.length = s ^ d →
      (∀ a ∈ l, (enc a).length ≤ n) → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      κ (P l) ≤ K * s * (n + 1) ^ E)
    (hB : HasExpCompression encB κ B e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  obtain ⟨Z, comp, h, C, hcomp, hbound⟩ := hB
  set e' : ℝ := max e 0
  have he'0 : 0 ≤ e' := le_max_right _ _
  have he'd : e' < d := max_lt he (by exact_mod_cast (by omega : 0 < d))
  obtain ⟨rn, hrn_poly, hrn_pos, hthresh⟩ :=
    exists_poly_packing_threshold hd he'd (max C 0) K E
  let t : ℕ → ℕ := fun n => (rn n) ^ d
  have hf : ComputableInPolyTime (fun l => comp (P l)) (encList enc) encBits :=
    hcomp.computableInPolyTime_comp hP hκPoly
  refine coNP_subset_NPPoly_of_orCompression (B := Z) hA hr hf (fun l hl hrel => ?_)
    (t := t) (by fun_prop) (fun n l hlen hl hrel => ?_) encC
  · exact (hcomp.mem_iff (P l)).trans (hOR l hl hrel)
  · have hκ := hparam n (rn n) l (hrn_pos n) hlen hl hrel
    have hm : ((comp (P l)).length : ℝ) ≤
        max C 0 * ((K * rn n * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e' := by
      have h1 : ((comp (P l)).length : ℝ) ≤ (h (κ (P l)) : ℝ) := by
        exact_mod_cast hcomp.length_le (P l)
      have h2 : (h (κ (P l)) : ℝ) ≤ C * ((κ (P l) : ℝ) + 1) ^ e := hbound (κ (P l))
      have h3 : C * ((κ (P l) : ℝ) + 1) ^ e ≤ max C 0 * ((κ (P l) : ℝ) + 1) ^ e :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
      have h4 : ((κ (P l) : ℝ) + 1) ^ e ≤ ((κ (P l) : ℝ) + 1) ^ e' :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) (κ (P l))])
          (le_max_left _ _)
      have h5 : ((κ (P l) : ℝ) + 1) ^ e' ≤ ((K * rn n * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e' := by
        refine Real.rpow_le_rpow (by positivity) ?_ he'0
        exact_mod_cast Nat.add_le_add_right hκ 1
      exact (h1.trans (h2.trans h3)).trans
        (mul_le_mul_of_nonneg_left (h4.trans h5) (le_max_right _ _))
    simpa only [encBits_apply] using hthresh n (comp (P l)).length hm

end Collapse

end Cslib.Complexity

