/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness

import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Formula
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.Products
import CslibFrontier.Computability.Complexity.Classes.Toda.Isolation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Computability.MCSP.FormulaMagnification
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Lowness of `⊕P` and Relativized `NP^{⊕P} ⊆ NC¹`

This module formalizes classical complexity-theoretic lowness and collapse results for parity
counting classes and the polynomial hierarchy under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Self-lowness of `⊕P`**: `⊕P^{⊕P} = ⊕P`, proved via a
  parity-preserving `#P` oracle replay product.
- **Deterministic oracle containment**: `P^{⊕P} ⊆ ⊕P`.
- **Relativized `NP^{⊕P}` circuit/formula collapse**: if `⊕P ⊆ NC¹` and `A ∈ ⊕P`, then
  `NP^A ⊆ NC¹`, proved by combining relativized Valiant–Vazirani unique-witness isolation,
  self-lowness of `⊕P`, and Adleman-style formula derandomization.
- **Polynomial hierarchy collapse**: if `NP ⊆ P`, then `PH = P`.

## Main results

- `CslibFrontier.Complexity.ParityPWithOracle_eq_ParityP_of_mem_ParityP`: `⊕P^A = ⊕P` for `A ∈ ⊕P`.
- `CslibFrontier.Complexity.PWithOracle_subset_ParityP_of_mem_ParityP`: `P^A ⊆ ⊕P` for `A ∈ ⊕P`.
- `CslibFrontier.Complexity.NPWithOracle_subset_NC_one_of_ParityP_subset_NC_one`:
  `⊕P ⊆ NC¹ → A ∈ ⊕P → NP^A ⊆ NC¹`.
- `CslibFrontier.Complexity.PH_eq_P_of_NP_subset_P`: `NP ⊆ P → PH = P`.
-/

public section

namespace CslibFrontier.Complexity

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM Turing.MultiTapeMachine Turing.MultiTapePTM
open Finset

/-! ### 1. Papadimitriou–Zachos Theorem (`⊕P^{⊕P} = ⊕P`) -/

private def parityReplayStepFactor {α : Type} {k : ℕ} {Control Operation : Type}
    [DecidableEq Operation] (machine : MultiTapePTM k Bool Control Operation)
    (input : α → List Bool) (fYes fNo : List Bool → ℕ)
    (x : (α × List Bool) × ℕ) : ℕ :=
  let ((a, answers), index) := x
  let cfg := machine.replayPrefix (input a) answers index
  if (machine.pendingQuery cfg).isSome then
    let q := machine.pendingRequest cfg
    if answers.getD index false then fYes q else fNo q
  else
    if answers.getD index false then 0 else 1

private def parityReplayPathCount {α : Type} {k : ℕ} {Control Operation : Type}
    [DecidableEq Operation] (machine : MultiTapePTM k Bool Control Operation)
    (input : α → List Bool) (fYes fNo : List Bool → ℕ) (x : α × List Bool) : ℕ :=
  ∏ i ∈ range x.2.length, parityReplayStepFactor machine input fYes fNo (x, i)

private def parityReplayWeightedSum {α : Type} {k : ℕ} {Control Operation : Type}
    [DecidableEq Operation] (machine : MultiTapePTM k Bool Control Operation)
    (input : α → List Bool) (T : α → ℕ) (fYes fNo : List Bool → ℕ)
    (F : α × List Bool → ℕ) (a : α) : ℕ :=
  ∑ w : Fin (T a) → Bool,
    parityReplayPathCount machine input fYes fNo (a, List.ofFn w) *
      F (a, machine.replayOutput (input a) (List.ofFn w))

private theorem parityReplayStepFactor_mem_SharpP {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {Control Operation : Type} [DecidableEq Operation] [Finite Control] [Finite Operation]
    (machine : MultiTapePTM k Bool Control Operation) {input : α → List Bool}
    {fYes fNo : List Bool → ℕ}
    (hinput : ComputableInPolyTime input enc encBits)
    (hYes : fYes ∈ SharpP encBits) (hNo : fNo ∈ SharpP encBits) :
    parityReplayStepFactor machine input fYes fNo ∈ SharpP (encPair (encPair enc encBits) encUnary)
      := by
  have hreplay : ComputableInPolyTime
      (fun x : (α × List Bool) × ℕ => ((input x.1.1, x.1.2), x.2))
      (encPair (encPair enc encBits) encUnary) (encPair (encPair encBits encBits) encUnary) := by
    fun_prop
  have hquery := machine.replayPrefix_isQuery_pt.comp hreplay
  have hreq := machine.replayPrefix_pendingRequest_pt.comp hreplay
  have hbit : ComputableInPolyTime
      (fun x : (α × List Bool) × ℕ => x.1.2.getD x.2 false)
      (encPair (encPair enc encBits) encUnary) encBool := by
    fun_prop
  exact SharpP.ite_mem hquery
    (SharpP.ite_mem hbit (SharpP.comp_mem hYes hreq) (SharpP.comp_mem hNo hreq))
    (SharpP.ite_mem hbit SharpP.zero_mem SharpP.one_mem)

private theorem parityReplayPathCount_mem_SharpP {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {Control Operation : Type} [DecidableEq Operation] [Finite Control] [Finite Operation]
    (machine : MultiTapePTM k Bool Control Operation) {input : α → List Bool}
    {fYes fNo : List Bool → ℕ}
    (hinput : ComputableInPolyTime input enc encBits)
    (hYes : fYes ∈ SharpP encBits) (hNo : fNo ∈ SharpP encBits) :
    parityReplayPathCount machine input fYes fNo ∈ SharpP (encPair enc encBits) :=
  SharpP.prod_range_mem (parityReplayStepFactor_mem_SharpP machine hinput hYes hNo)
    (r := fun x : α × List Bool => x.2.length) (by fun_prop)

private theorem parityReplayWeightedSum_mem_SharpP {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {Control Operation : Type} [DecidableEq Operation] [Finite Control] [Finite Operation]
    (machine : MultiTapePTM k Bool Control Operation) {input : α → List Bool}
    {T : α → ℕ} {fYes fNo : List Bool → ℕ} {F : α × List Bool → ℕ}
    (hinput : ComputableInPolyTime input enc encBits)
    (hT : ComputableInPolyTime T enc encUnary)
    (hYes : fYes ∈ SharpP encBits) (hNo : fNo ∈ SharpP encBits)
    (hF : F ∈ SharpP (encPair enc encBits)) :
    parityReplayWeightedSum machine input T fYes fNo F ∈ SharpP enc := by
  have hpath := parityReplayPathCount_mem_SharpP machine hinput hYes hNo
  have hpair : ComputableInPolyTime
      (fun x : α × List Bool => (input x.1, x.2))
      (encPair enc encBits) (encPair encBits encBits) := by
    fun_prop
  have hout : (fun x : α × List Bool => F (x.1, machine.replayOutput (input x.1) x.2)) ∈
      SharpP (encPair enc encBits) :=
    SharpP.comp_mem hF ((ComputableInPolyTime.fst enc encBits).prod
      (machine.computableInPolyTime_replayOutput.comp hpair))
  exact SharpP.sum_bits_mem (SharpP.mul_mem hpath hout) hT

private theorem odd_prod_range_iff (g : ℕ → ℕ) (n : ℕ) :
    Odd (∏ i ∈ range n, g i) ↔ ∀ i < n, Odd (g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.odd_mul, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

private theorem even_sum_of_all_even {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem odd_sum_of_unique {ι : Type*} (s : Finset ι) {w₀ : ι}
    (hw₀ : w₀ ∈ s) (f : ι → ℕ) (hother : ∀ w ∈ s, w ≠ w₀ → Even (f w)) :
    Odd (∑ w ∈ s, f w) ↔ Odd (f w₀) := by
  classical
  rw [← Finset.add_sum_erase s f hw₀]
  have heven : Even (∑ w ∈ s.erase w₀, f w) :=
    even_sum_of_all_even (s.erase w₀) f fun w hw =>
      hother w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)
  rw [Nat.odd_add]
  have hnot : ¬ Odd (∑ w ∈ s.erase w₀, f w) := Nat.not_odd_iff_even.mpr heven
  tauto

private theorem parityReplayStepFactor_odd_iff {α : Type} {k : ℕ} {Control Operation : Type}
    [DecidableEq Operation] (machine : MultiTapePTM k Bool Control Operation)
    (input : α → List Bool) {fYes fNo : List Bool → ℕ} {g : List Bool → Bool}
    (hYes : ∀ q, g q = true ↔ Odd (fYes q)) (hNo : ∀ q, g q = false ↔ Odd (fNo q))
    (a : α) (answers : List Bool) (i : ℕ) :
    Odd (parityReplayStepFactor machine input fYes fNo ((a, answers), i)) ↔
      answers.getD i false =
        let cfg := machine.replayPrefix (input a) answers i
        if (machine.pendingQuery cfg).isSome then g (machine.pendingRequest cfg) else false := by
  unfold parityReplayStepFactor
  dsimp only
  cases (machine.pendingQuery (machine.replayPrefix (input a) answers i)).isSome
  · cases answers.getD i false <;> simp
  · cases answers.getD i false
    · simp [← hNo (machine.pendingRequest _)]
    · simp [← hYes (machine.pendingRequest _)]

private theorem parityReplayPathCount_odd_iff {α : Type} {k : ℕ} {Control Operation : Type}
    [DecidableEq Operation] (machine : MultiTapePTM k Bool Control Operation)
    (input : α → List Bool) {fYes fNo : List Bool → ℕ} {g : List Bool → Bool}
    (hYes : ∀ q, g q = true ↔ Odd (fYes q)) (hNo : ∀ q, g q = false ↔ Odd (fNo q))
    (a : α) (answers : List Bool) :
    Odd (parityReplayPathCount machine input fYes fNo (a, answers)) ↔
      answers = machine.oracleReplies g answers.length (input a) := by
  unfold parityReplayPathCount
  rw [odd_prod_range_iff, machine.eq_oracleReplies_iff]
  simp only [parityReplayStepFactor_odd_iff machine input hYes hNo a answers]

private theorem exists_ofFn_eq_oracleReplies' {k : ℕ} {Control Operation : Type}
    [DecidableEq Operation] (machine : MultiTapePTM k Bool Control Operation)
    (g : List Bool → Bool) (n : ℕ) (input : List Bool) :
    ∃ w : Fin n → Bool, List.ofFn w = machine.oracleReplies g n input := by
  have hlen := machine.length_oracleReplies g n input
  exact ⟨fun i => (machine.oracleReplies g n input)[i.val]'(by omega),
    (List.ofFn_congr hlen.symm _).trans List.ofFn_getElem⟩

private theorem parityReplayWeightedSum_odd_iff {α : Type} {k : ℕ} {Control Operation : Type}
    [DecidableEq Operation] (machine : MultiTapePTM k Bool Control Operation)
    (input : α → List Bool) (T : α → ℕ) {fYes fNo : List Bool → ℕ} {g : List Bool → Bool}
    (hYes : ∀ q, g q = true ↔ Odd (fYes q)) (hNo : ∀ q, g q = false ↔ Odd (fNo q))
    (F : α × List Bool → ℕ) (a : α) :
    Odd (parityReplayWeightedSum machine input T fYes fNo F a) ↔
      Odd (F (a, machine.replayOutput (input a) (machine.oracleReplies g (T a) (input a)))) := by
  obtain ⟨w₀, hw₀⟩ := exists_ofFn_eq_oracleReplies' machine g (T a) (input a)
  unfold parityReplayWeightedSum
  rw [odd_sum_of_unique Finset.univ (Finset.mem_univ w₀)]
  · rw [Nat.odd_mul, hw₀]
    have hodd0 : Odd (parityReplayPathCount machine input fYes fNo (a, List.ofFn w₀)) := by
      rw [parityReplayPathCount_odd_iff machine input hYes hNo, List.length_ofFn, hw₀]
    rw [hw₀] at hodd0
    exact and_iff_right hodd0
  · intro w _ hne
    rw [← Nat.not_odd_iff_even, Nat.odd_mul]
    intro hboth
    have heq := (parityReplayPathCount_odd_iff machine input hYes hNo a (List.ofFn w)).mp hboth.1
    rw [List.length_ofFn, ← hw₀] at heq
    exact hne (List.ofFn_injective heq)

/-- Parity-preserving `#P` precomposition with an `FP^{⊕P}` function. -/
theorem ParityP.exists_SharpP_odd_iff_comp_of_computableInPolyTimeWithOracle
    {α β : Type} {enc : α ↪ List Bool} {output : β ↪ List Bool} {A : Set (List Bool)}
    {f : α → β} {F : α × List Bool → ℕ}
    (hA : A ∈ ParityP encBits)
    (hf : ComputableInPolyTimeWithOracle A f enc output)
    (hF : F ∈ SharpP (encPair enc encBits)) :
    ∃ g ∈ SharpP enc, ∀ a, Odd (g a) ↔ Odd (F (a, output (f a))) := by
  classical
  obtain ⟨fYes, hYes_mem, hYes_iff⟩ := mem_ParityP_iff_exists_SharpP.mp hA
  let fNo : List Bool → ℕ := fun q => fYes q + 1
  have hNo_mem : fNo ∈ SharpP encBits := SharpP.add_mem hYes_mem SharpP.one_mem
  obtain ⟨tapes, m, machine, p, hout⟩ := hf.exists_replayOutput
  have hYes' (q : List Bool) : decide (q ∈ A) = true ↔ Odd (fYes q) := by
    simp only [decide_eq_true_eq, hYes_iff q]
  have hNo' (q : List Bool) : decide (q ∈ A) = false ↔ Odd (fNo q) := by
    rw [decide_eq_false_iff_not, hYes_iff q]
    dsimp only [fNo]
    rw [Nat.odd_add]
    simp
  let T : α → ℕ := fun a => p.eval (enc a).length
  have hT : ComputableInPolyTime T enc encUnary := by dsimp only [T]; fun_prop
  have hinput : ComputableInPolyTime (fun a : α => enc a) enc encBits :=
    ComputableInPolyTime.id'
  refine ⟨parityReplayWeightedSum machine (fun a => enc a) T fYes fNo F,
    parityReplayWeightedSum_mem_SharpP machine hinput hT hYes_mem hNo_mem hF, fun a => ?_⟩
  rw [parityReplayWeightedSum_odd_iff machine (fun a => enc a) T hYes' hNo' F a, hout a]

/-- **Papadimitriou–Zachos Theorem**: `⊕P` is self-low (`⊕P^{⊕P} = ⊕P`). -/
theorem ParityPWithOracle_eq_ParityP_of_mem_ParityP {α : Type} {A : Set (List Bool)}
    (hA : A ∈ ParityP encBits) (enc : α ↪ List Bool) :
    ParityPWithOracle A enc = ParityP enc := by
  apply Set.Subset.antisymm ?_ (ParityP_subset_ParityPWithOracle A enc)
  rintro L ⟨f, ⟨p, V, hV, hf⟩, hL⟩
  have hbit : ComputableInPolyTime
      (fun x : (α × List Bool) × List Bool => x.2.headD false)
      (encPair (encPair enc encBits) encBits) encBool := by fun_prop
  have hF_ind : (fun x : (α × List Bool) × List Bool => if x.2.headD false then 1 else 0) ∈
      SharpP (encPair (encPair enc encBits) encBits) :=
    SharpP.ite_mem hbit SharpP.one_mem SharpP.zero_mem
  obtain ⟨g, hg_mem, hg_odd⟩ :=
    ParityP.exists_SharpP_odd_iff_comp_of_computableInPolyTimeWithOracle hA hV hF_ind
  have hr : ComputableInPolyTime (fun a : α => p.eval (enc a).length) enc encUnary := by fun_prop
  have hsum_mem : (fun a : α => ∑ w : Fin (p.eval (enc a).length) → Bool, g (a, List.ofFn w)) ∈
      SharpP enc :=
    SharpP.sum_bits_mem hg_mem hr
  refine mem_ParityP_iff_exists_SharpP.mpr ⟨_, hsum_mem, fun a => ?_⟩
  rw [hL a, hf a]
  have hmod : (∑ w : Fin (p.eval (enc a).length) → Bool, g (a, List.ofFn w)) % 2 =
      acceptCount V a (p.eval (enc a).length) % 2 := by
    rw [Finset.sum_nat_mod, acceptCount, Finset.card_filter, Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    have hgw : Odd (g (a, List.ofFn w)) ↔ V (a, List.ofFn w) = true := by
      have h1 := hg_odd (a, List.ofFn w)
      simp only [encBool_apply] at h1
      cases hval : V (a, List.ofFn w)
      · rw [hval] at h1
        simpa using h1
      · rw [hval] at h1
        simpa using h1
    rcases Nat.mod_two_eq_zero_or_one (g (a, List.ofFn w)) with h0 | h1
    · have hne : ¬ Odd (g (a, List.ofFn w)) := by rw [Nat.odd_iff]; omega
      have hVf : V (a, List.ofFn w) = false := Bool.eq_false_iff.mpr fun ht => hne (hgw.mpr ht)
      simp [h0, hVf]
    · have hodd : Odd (g (a, List.ofFn w)) := Nat.odd_iff.mpr h1
      have hVt : V (a, List.ofFn w) = true := hgw.mp hodd
      simp [h1, hVt]
  rw [Nat.odd_iff, Nat.odd_iff, hmod]

/-- `P^{⊕P} ⊆ ⊕P` as an immediate corollary of Papadimitriou–Zachos. -/
theorem PWithOracle_subset_ParityP_of_mem_ParityP {α : Type} {A : Set (List Bool)}
    (hA : A ∈ ParityP encBits) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ ParityP enc := by
  intro L hL
  rw [← ParityPWithOracle_eq_ParityP_of_mem_ParityP hA enc]
  rcases hL with ⟨f, hf, hLf⟩
  refine ⟨fun a => acceptCount (fun x : α × List Bool => f x.1) a 0,
    ⟨0, fun x => f x.1, hf.preprocess (by fun_prop), fun a => by simp⟩, fun a => ?_⟩
  rw [hLf a]
  unfold acceptCount
  dsimp only
  have hcard : (Finset.univ.filter fun _ : Fin 0 → Bool => f a = true).card =
      if f a = true then 1 else 0 := by
    split_ifs with h <;> simp [h]
  rw [hcard]
  cases f a <;> simp

/-! ### 2. Relativized Valiant–Vazirani + Formula Adleman (`⊕P ⊆ NC¹ → NP^{⊕P} ⊆ NC¹`) -/

private theorem natPoly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private theorem computableInPolyTime_countTrue {α : Type} {enc : α ↪ List Bool}
    {f : α → List Bool} (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => (f a).count true) enc encUnary := by
  have h := ComputableInPolyTime.bitsCountPWithInput (test := fun _ b => b) hf
    (ComputableInPolyTime.snd enc encBool)
  convert h using 1
  funext a
  simp [List.count_eq_countP]

/-- **Relativized Valiant–Vazirani + Papadimitriou–Zachos + Formula Adleman**: if `⊕P ⊆ NC¹` and
`A ∈ ⊕P`, then `NP^A ⊆ NC¹`. -/
theorem NPWithOracle_subset_NC_one_of_ParityP_subset_NC_one {A : Set (List Bool)}
    (hNC : ParityP encBits ⊆ NC 1) (hA : A ∈ ParityP encBits) :
    NPWithOracle A encBits ⊆ NC 1 := by
  intro L hL
  rcases mem_NPWithOracle.mp hL with ⟨p, V, hV, hVer⟩
  let V_iso : (List Bool × List Bool) × List Bool → Bool := fun z =>
    let x := z.1.1
    let r := z.1.2
    let w := z.2
    let M := p.eval x.length
    V (x, w) && Toda.hashesToZero ((r.take (M + 2)).count true) (r.drop (M + 2)) w
  have hV_iso : ComputableInPolyTimeWithOracle A V_iso
      (encPair (encPair encBits encBits) encBits) encBool := by
    let E := encPair (encPair encBits encBits) encBits
    have hV1 : ComputableInPolyTimeWithOracle A
        (fun z : (List Bool × List Bool) × List Bool => V (z.1.1, z.2)) E encBool :=
      hV.preprocess (by fun_prop)
    have hM : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List Bool => p.eval z.1.1.length + 2) E encUnary := by
      fun_prop
    have hr : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List Bool => z.1.2) E encBits := by
      fun_prop
    have hw : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List Bool => z.2) E encBits := by
      fun_prop
    have hk : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List Bool =>
          (z.1.2.take (p.eval z.1.1.length + 2)).count true) E encUnary :=
      computableInPolyTime_countTrue (ComputableInPolyTime.bitsTakeWithInput hr hM)
    have hseed : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List Bool =>
          z.1.2.drop (p.eval z.1.1.length + 2)) E encBits :=
      ComputableInPolyTime.bitsDropWithInput hr hM
    have hhash : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List Bool =>
          Toda.hashesToZero ((z.1.2.take (p.eval z.1.1.length + 2)).count true)
            (z.1.2.drop (p.eval z.1.1.length + 2)) z.2) E encBool :=
      Toda.computableInPolyTime_hashesToZero hk hseed hw
    have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
        (encPair encBool encBool) encBool :=
      ComputableInPolyTime.of_finite _
    exact (hand.computableInPolyTimeWithOracle A).comp
      (hV1.prod (hhash.computableInPolyTimeWithOracle A))
  let L_iso : Set (List Bool × List Bool) :=
    {xr | Odd (acceptCount V_iso xr (p.eval xr.1.length))}
  have hL_iso_par : L_iso ∈ ParityPWithOracle A (encPair encBits encBits) := by
    have hlen_le : ∀ xr : List Bool × List Bool,
        p.eval xr.1.length ≤ p.eval (encPair encBits encBits xr).length := by
      intro xr
      apply natPoly_eval_mono
      rw [length_encPair, encBits_apply, encBits_apply]
      omega
    let V_pad : (List Bool × List Bool) × List Bool → Bool := fun z =>
      let M := p.eval z.1.1.length
      V_iso (z.1, z.2.take M) && (z.2.drop M).all (!·)
    have hV_pad : ComputableInPolyTimeWithOracle A V_pad
        (encPair (encPair encBits encBits) encBits) encBool := by
      let E := encPair (encPair encBits encBits) encBits
      have hM : ComputableInPolyTime
          (fun z : (List Bool × List Bool) × List Bool => p.eval z.1.1.length) E encUnary := by
        fun_prop
      have hw : ComputableInPolyTime
          (fun z : (List Bool × List Bool) × List Bool => z.2) E encBits := by
        fun_prop
      have htake := ComputableInPolyTime.bitsTakeWithInput hw hM
      have hdrop := ComputableInPolyTime.bitsDropWithInput hw hM
      have hV_pre : ComputableInPolyTimeWithOracle A
          (fun z : (List Bool × List Bool) × List Bool => V_iso (z.1,
            z.2.take (p.eval z.1.1.length)))
          E encBool :=
        hV_iso.preprocess ((ComputableInPolyTime.fst _ _).prod htake)
      have hall : ComputableInPolyTime
          (fun z : (List Bool × List Bool) × List Bool => (z.2.drop (p.eval z.1.1.length)).all (!·))
          E encBool :=
        ComputableInPolyTime.bitsAllWithInput (test := fun _ b => !b) hdrop
          (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd _ encBool))
      have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
          (encPair encBool encBool) encBool :=
        ComputableInPolyTime.of_finite _
      exact (hand.computableInPolyTimeWithOracle A).comp
        (hV_pre.prod (hall.computableInPolyTimeWithOracle A))
    refine ⟨fun xr => acceptCount V_pad xr (p.eval (encPair encBits encBits xr).length),
      ⟨p, V_pad, hV_pad, fun _ => rfl⟩, fun xr => ?_⟩
    set M := p.eval xr.1.length
    set N := p.eval (encPair encBits encBits xr).length
    have hMN : M ≤ N := hlen_le xr
    have hcnt_eq : acceptCount V_pad xr N = acceptCount V_iso xr M := by
      unfold acceptCount
      refine Finset.card_bij (fun w _ => fun i : Fin M => w ⟨i.1, lt_of_lt_of_le i.2 hMN⟩) ?_ ?_ ?_
      · intro w hw
        have h1 := (Finset.mem_filter.mp hw).2
        simp only [V_pad, Bool.and_eq_true] at h1
        have htake_eq : (List.ofFn w).take M =
            List.ofFn (fun i : Fin M => w ⟨i.1, lt_of_lt_of_le i.2 hMN⟩) := by
          apply List.ext_getElem (by simp [hMN])
          intro j hj1 hj2; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← htake_eq]
        exact h1.1
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        simp only [V_pad, Bool.and_eq_true, List.all_eq_true] at h1 h2
        funext i
        by_cases hi : i.1 < M
        · exact congrFun heq ⟨i.1, hi⟩
        · have hzero : ∀ (w : Fin N → Bool),
              (∀ b ∈ (List.ofFn w).drop M, (!b) = true) → w i = false := by
            intro w hall
            have hidx : i.1 - M < ((List.ofFn w).drop M).length := by simp; omega
            have hb := hall _ (List.getElem_mem hidx)
            rw [List.getElem_drop, List.getElem_ofFn] at hb
            have hadd : M + (i.1 - M) = i.1 := by omega
            have hwi : (⟨M + (i.1 - M), by omega⟩ : Fin N) = i := Fin.ext hadd
            rw [hwi] at hb
            cases hval : w i <;> simp_all
          rw [hzero w₁ h1.2, hzero w₂ h2.2]
      · intro u hu
        let w : Fin N → Bool := fun i => if h : i.1 < M then u ⟨i.1, h⟩ else false
        refine ⟨w, ?_, funext fun i => by simp [w, i.2]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, V_pad, Bool.and_eq_true]
        constructor
        · have htake_eq : (List.ofFn w).take M = List.ofFn u := by
            apply List.ext_getElem (by simp [hMN])
            intro j hj1 hj2
            have hj : j < M := by rw [List.length_ofFn] at hj2; exact hj2
            simp [w, hj]
          dsimp only [M] at htake_eq ⊢
          rw [htake_eq]
          exact (Finset.mem_filter.mp hu).2
        · rw [List.all_eq_true]
          intro b hb
          rcases List.getElem_of_mem hb with ⟨idx, hidx, rfl⟩
          rw [List.getElem_drop, List.getElem_ofFn]
          have hnot : ¬ (M + idx < M) := by omega
          simp [w, M, hnot]
    change Odd (acceptCount V_iso xr M) ↔ Odd (acceptCount V_pad xr N)
    rw [hcnt_eq]
  rw [ParityPWithOracle_eq_ParityP_of_mem_ParityP hA] at hL_iso_par
  obtain ⟨f_iso, hf_iso_mem, hf_iso_iff⟩ := mem_ParityP_iff_exists_SharpP.mp hL_iso_par
  let dec := Decoder.pair Decoder.bits Decoder.bits
  let L_iso_bits : Language Bool := {w : List Bool | Odd (f_iso (dec.decode w))}
  have hL_iso_bits_par : (L_iso_bits : Set (List Bool)) ∈ ParityP encBits :=
    mem_ParityP_iff_exists_SharpP.mpr
      ⟨fun w => f_iso (dec.decode w), SharpP.comp_mem hf_iso_mem dec.computableInPolyTime,
        fun _ => Iff.rfl⟩
  have hL_iso_nc : L_iso_bits ∈ NC 1 := hNC hL_iso_bits_par
  obtain ⟨F_iso, q_iso, hq_poly, hF_iso⟩ := mem_NC_one_iff_exists_formulas_size.mp hL_iso_nc
  have hL_iso_agree : ∀ xr : List Bool × List Bool,
      encPair encBits encBits xr ∈ L_iso_bits ↔ xr ∈ L_iso := by
    intro xr
    change Odd (f_iso (dec.decode (encPair encBits encBits xr))) ↔ xr ∈ L_iso
    rw [dec.decode_enc xr, ← hf_iso_iff xr]
  let L_lang : Language Bool := L
  have hslice_all : ∀ n : ℕ, ∃ G : Formula signature n,
      G.Computes interpretation (L_lang.slice n) ∧
      G.size ≤ (6 * (p.eval n + 3) * (n + 1)) *
        (2 * q_iso (2 * n + 1 + ((p.eval n + 2) + ((p.eval n + 2) * p.eval n + (p.eval n + 2)))) +
          2) + 1 := by
    classical
    intro n
    set M := p.eval n
    set B := (M + 2) * M + (M + 2)
    set P := (M + 2) + B
    set N := 2 * n + 1 + P
    let mkR : Fin (M + 3) × BitString B → BitString P := fun ω i =>
      if h : i.1 < M + 2 then decide (i.1 < ω.1.1) else ω.2 ⟨i.1 - (M + 2), by omega⟩
    let mkForm : Fin (M + 3) × BitString B → Formula signature n := fun ω =>
      (F_iso N).bind fun j =>
        match frameWiring n P j with
        | .inl idx =>
          if h : idx.1 < n then Formula.input ⟨idx.1, h⟩
          else Formula.const (mkR ω ⟨idx.1 - n, by omega⟩)
        | .inr b => Formula.const b
    have hmkForm_eval : ∀ (ω : Fin (M + 3) × BitString B) (x : BitString n),
        (mkForm ω).eval interpretation x = true ↔
          (List.ofFn x, List.ofFn (mkR ω)) ∈ L_iso := by
      intro ω x
      rw [Formula.eval_bind, (hF_iso N).2]
      have harg : (fun j : Fin N =>
          (match frameWiring n P j with
          | .inl idx =>
            if h : idx.1 < n then Formula.input ⟨idx.1, h⟩
            else Formula.const (mkR ω ⟨idx.1 - n, by omega⟩)
          | .inr b => Formula.const b).eval interpretation x) =
          substitute (frameWiring n P) (Fin.append x (mkR ω)) := by
        funext j
        unfold substitute
        cases hfw : frameWiring n P j with
        | inl idx =>
          dsimp only
          by_cases h : idx.1 < n
          · simp only [h, ↓reduceDIte, Formula.eval_input, Sum.elim_inl]
            have hidx : idx = Fin.castAdd P ⟨idx.1, h⟩ := Fin.ext rfl
            conv_rhs => rw [hidx, Fin.append_left]
          · simp only [h, ↓reduceDIte, Formula.eval_const, Sum.elim_inl]
            have hidx : idx = Fin.natAdd n ⟨idx.1 - n, by omega⟩ := Fin.ext (by simp; omega)
            conv_rhs => rw [hidx, Fin.append_right]
        | inr b => simp
      rw [harg]
      simp only [Language.slice, decide_eq_true_eq]
      rw [ofFn_substitute_frameWiring]
      change encPair encBits encBits (List.ofFn x, List.ofFn (mkR ω)) ∈ L_iso_bits ↔ _
      exact hL_iso_agree (List.ofFn x, List.ofFn (mkR ω))
    have hmkForm_size : ∀ ω, (mkForm ω).size ≤ 2 * q_iso N + 1 := by
      intro ω
      have hsub_le : ∀ j : Fin N,
          (match frameWiring n P j with
          | .inl idx =>
            if h : idx.1 < n then Formula.input ⟨idx.1, h⟩
            else Formula.const (mkR ω ⟨idx.1 - n, by omega⟩)
          | .inr b => Formula.const b).size ≤ 1 := by
        intro j
        cases frameWiring n P j with
        | inl idx =>
          dsimp only
          split_ifs
          · simp
          · simp [Formula.const, Formula.size_gate]
        | inr b => simp [Formula.const, Formula.size_gate]
      have hbind := Formula.size_bind_le (F := F_iso N) hsub_le
      have hleaf : (F_iso N).leafSize ≤ (F_iso N).size + 1 := by
        have har : ∀ op : signature.Op, signature.Arity op ≤ 2 := by intro op; cases op <;> simp
        simpa using Formula.leafSize_le har (F_iso N)
      have hsz := (hF_iso N).1
      dsimp only [mkForm]
      omega
    have hsound : ∀ (x : BitString n), List.ofFn x ∉ L →
      ∀ ω, (mkForm ω).eval interpretation x = false := by
      intro x hx ω
      apply Bool.eq_false_iff.mpr
      intro htrue
      have hmem := (hmkForm_eval ω x).mp htrue
      have hzero : acceptCount V_iso (List.ofFn x,
        List.ofFn (mkR ω)) (p.eval (List.ofFn x).length) = 0 := by
        rw [acceptCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ hVw
        simp only [V_iso, Bool.and_eq_true] at hVw
        have hxL : List.ofFn x ∈ L := (hVer (List.ofFn x)).mpr
          ⟨List.ofFn w, by simp, hVw.1⟩
        exact hx hxL
      simp only [L_iso, Set.mem_ofPred_eq, hzero] at hmem
      exact (Nat.not_odd_zero) hmem
    have hmkR_take_drop : ∀ (k : Fin (M + 3)) (seed : BitString B),
        ((List.ofFn (mkR (k, seed))).take (M + 2)).count true = k.1 ∧
        (List.ofFn (mkR (k, seed))).drop (M + 2) = List.ofFn seed := by
      intro k seed
      constructor
      · have htake : (List.ofFn (mkR (k, seed))).take (M + 2) =
            List.ofFn (fun i : Fin (M + 2) => decide (i.1 < k.1)) := by
          apply List.ext_getElem (by simp [P]; omega)
          intro j hj1 hj2
          have hj : j < M + 2 := by rw [List.length_ofFn] at hj2; exact hj2
          simp only [List.getElem_take, List.getElem_ofFn, mkR, hj, ↓reduceDIte]
        rw [htake, List.count_eq_countP, List.countP_eq_length_filter]
        have hlen : ((List.ofFn (fun i : Fin (M + 2) => decide (i.1 < k.1))).filter
            (· == true)).length =
              ((List.finRange (M + 2)).filter fun i => decide (i.1 < k.1)).length := by
          rw [List.ofFn_eq_map, List.filter_map, List.length_map]; rfl
        rw [hlen, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        have hto : ((List.finRange (M + 2)).filter fun i => decide (i.1 < k.1)).toFinset =
            Finset.univ.filter fun i : Fin (M + 2) => i.1 < k.1 := by ext i; simp
        rw [hto]
        have hbij : (Finset.univ.filter fun i : Fin (M + 2) => i.1 < k.1).card =
            (Finset.univ : Finset (Fin k.1)).card := by
          refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _
            refine ⟨⟨j.1, by omega⟩, by simp [j.2], Fin.ext rfl⟩
        simpa using hbij
      · apply List.ext_getElem (by simp [P]; omega)
        intro j hj1 hj2
        simp only [List.getElem_drop, List.getElem_ofFn, mkR]
        have hnot : ¬ (M + 2 + j < M + 2) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
    let yesSet : Finset (BitString n) := Finset.univ.filter fun x => List.ofFn x ∈ L
    have hgood : ∀ x ∈ yesSet,
        Fintype.card (Fin (M + 3) × BitString B) ≤
          (6 * (M + 3)) * (Finset.univ.filter fun ω : Fin (M + 3) × BitString B =>
            (mkForm ω).eval interpretation x = true).card := by
      intro x hx
      have hxL : List.ofFn x ∈ L := (Finset.mem_filter.mp hx).2
      let S : Finset (BitString M) :=
        Finset.univ.filter fun w => V (List.ofFn x, List.ofFn w) = true
      have hSne : S.Nonempty := by
        rcases (hVer (List.ofFn x)).mp hxL with ⟨w, hwlen, hVw⟩
        simp only [encBits_apply, List.length_ofFn] at hwlen
        have hwlen' : w.length = M := hwlen
        let w' : BitString M := fun i => w[i.1]'(by omega)
        have hw' : List.ofFn w' = w :=
          List.ext_getElem (by simp [hwlen']) fun j _ _ => by simp [w']
        exact ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hw']⟩⟩
      have hScard_le : S.card ≤ 2 ^ M := by
        simpa [BitString.card] using Finset.card_le_univ S
      have hlog_le : Nat.log 2 S.card ≤ M := by
        by_cases hfull : S.card = 2 ^ M
        · rw [hfull, Nat.log_pow (by omega)]
        · exact le_of_lt (Nat.log_lt_of_lt_pow (Finset.card_pos.mpr hSne).ne'
            (lt_of_le_of_ne hScard_le hfull))
      set k0 : Fin (M + 3) := ⟨Nat.log 2 S.card + 2, by omega⟩
      have hB_ge : (Nat.log 2 S.card + 2) * M + (Nat.log 2 S.card + 2) ≤ B := by
        dsimp only [B]; nlinarith
      have hiso := Toda.three_mul_two_pow_le_card_filter_card_eq_one hSne hB_ge
      have hsub : (Finset.univ.filter fun seed : BitString B =>
          #{w ∈ S | Toda.hashesToZero k0.1 (List.ofFn seed) (List.ofFn w) = true} = 1).image
            (fun seed => (k0, seed)) ⊆
          Finset.univ.filter fun ω : Fin (M + 3) × BitString B =>
            (mkForm ω).eval interpretation x = true := by
        intro ω hω
        rcases Finset.mem_image.mp hω with ⟨seed, hseed, rfl⟩
        have hcard1 := (Finset.mem_filter.mp hseed).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hmkForm_eval]
        simp only [L_iso, Set.mem_ofPred_eq, List.length_ofFn]
        have hacc_eq : acceptCount V_iso (List.ofFn x, List.ofFn (mkR (k0, seed))) M =
            #{w ∈ S | Toda.hashesToZero k0.1 (List.ofFn seed) (List.ofFn w) = true} := by
          unfold acceptCount
          congr 1
          ext w
          rcases hmkR_take_drop k0 seed with ⟨htake, hdrop⟩
          dsimp only [M] at htake hdrop
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, V_iso, List.length_ofFn,
            htake, hdrop, Bool.and_eq_true]
        rw [hacc_eq, hcard1]
        exact odd_one
      have hcard_le : (Finset.univ.filter fun seed : BitString B =>
          #{w ∈ S | Toda.hashesToZero k0.1 (List.ofFn seed) (List.ofFn w) = true} = 1).card ≤
          (Finset.univ.filter fun ω : Fin (M + 3) × BitString B =>
            (mkForm ω).eval interpretation x = true).card := by
        have h1 := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at h1
      rw [Fintype.card_prod, Fintype.card_fin, BitString.card]
      nlinarith
    set T := 6 * (M + 3) * (n + 1)
    obtain ⟨ωs, hωs⟩ := exists_seed_tuple_of_one_sided_error (k := 6 * (M + 3)) (by omega)
      yesSet (fun x ω => (mkForm ω).eval interpretation x = true) hgood
    let G : Formula signature n := Formula.orList (List.ofFn fun j : Fin T => mkForm (ωs j))
    refine ⟨G, fun x => ?_, ?_⟩
    · simp only [G, Formula.eval_orList]
      change (List.ofFn fun j : Fin T => mkForm (ωs j)).any (fun F => F.eval interpretation x) =
        decide (List.ofFn x ∈ L)
      by_cases hx : List.ofFn x ∈ L
      · simp only [hx, decide_true]
        rcases hωs x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) with ⟨j, hj⟩
        exact List.any_eq_true.mpr ⟨mkForm (ωs j), List.mem_ofFn.mpr ⟨j, rfl⟩, hj⟩
      · simp only [hx, decide_false]
        apply Bool.eq_false_iff.mpr
        intro hany
        rcases List.any_eq_true.mp hany with ⟨F, hFmem, hFeval⟩
        rcases List.mem_ofFn.mp hFmem with ⟨j, rfl⟩
        exact Bool.false_ne_true ((hsound x hx (ωs j)).symm.trans hFeval)
    · have hTpos : 0 < T := by positivity
      have hne : (List.ofFn fun j : Fin T => mkForm (ωs j)) ≠ [] := by
        intro hemp
        have hlen := congrArg List.length hemp
        rw [List.length_ofFn, List.length_nil] at hlen
        omega
      have hsz := Formula.size_orList_add_one hne
      have hsum : ((List.ofFn fun j : Fin T => mkForm (ωs j)).map Formula.size).sum ≤
          T * (2 * q_iso N + 1) := by
        have h1 : ∀ s ∈ (List.ofFn fun j : Fin T => mkForm (ωs j)).map Formula.size,
            s ≤ 2 * q_iso N + 1 := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨F, hF, rfl⟩
          rcases List.mem_ofFn.mp hF with ⟨j, rfl⟩
          exact hmkForm_size (ωs j)
        calc ((List.ofFn fun j : Fin T => mkForm (ωs j)).map Formula.size).sum
            ≤ ((List.ofFn fun j : Fin T => mkForm (ωs j)).map Formula.size).length *
                (2 * q_iso N + 1) := List.sum_le_length_nsmul _ _ h1
          _ = T * (2 * q_iso N + 1) := by rw [List.length_map, List.length_ofFn]
      have hlen_l : (List.ofFn fun j : Fin T => mkForm (ωs j)).length = T := List.length_ofFn
      have hmul : T * (2 * q_iso N + 1) + T = T * (2 * q_iso N + 2) := by ring
      dsimp only [G]
      omega
  choose G hGcomp hGsz using hslice_all
  refine mem_NC_one_iff_exists_formulas_size.mpr ⟨G,
    fun n => (6 * (p.eval n + 3) * (n + 1)) *
      (2 * q_iso (2 * n + 1 + ((p.eval n + 2) + ((p.eval n + 2) * p.eval n + (p.eval n + 2)))) +
        2) + 1,
    ?_, fun n => ⟨hGsz n, hGcomp n⟩⟩
  have hp_poly : PolynomiallyBounded (fun n => p.eval n) := PolynomiallyBounded.polynomial_eval p
  have hN_poly : PolynomiallyBounded
      (fun n => 2 * n + 1 + ((p.eval n + 2) + ((p.eval n + 2) * p.eval n + (p.eval n + 2)))) := by
    have h1 := PolynomiallyBounded.const 2 |>.mul PolynomiallyBounded.id
    have h2 := h1.add (PolynomiallyBounded.const 1)
    have h3 := hp_poly.add (PolynomiallyBounded.const 2)
    exact h2.add (h3.add ((h3.mul hp_poly).add h3))
  have hq_comp : PolynomiallyBounded
      (fun n => q_iso (2 * n + 1 + ((p.eval n + 2) + ((p.eval n + 2) * p.eval n + (p.eval n +
        2))))) :=
    hq_poly.comp hN_poly
  have hT_poly : PolynomiallyBounded (fun n => 6 * (p.eval n + 3) * (n + 1)) :=
    ((PolynomiallyBounded.const 6).mul (hp_poly.add (PolynomiallyBounded.const 3))).mul
      (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1))
  exact (hT_poly.mul (((PolynomiallyBounded.const 2).mul hq_comp).add
    (PolynomiallyBounded.const 2))).add (PolynomiallyBounded.const 1)

/-! ### 3. Polynomial Hierarchy Collapse (`NP ⊆ P → PH = P`) -/

private def extractBlocks : List ℕ → List ℕ → List Bool → List Bool
  | m :: ms, n :: ns, w => w.take m ++ extractBlocks ms ns (w.drop n)
  | _, _, _ => []

private theorem alternation_extractBlocks :
    ∀ (q : Bool) (ms ns : List ℕ), ms.length = ns.length →
      (∀ i (h1 : i < ms.length) (h2 : i < ns.length), ms[i] ≤ ns[i]) →
      ∀ (P : List Bool → Prop),
      Alternation q ns (fun w => P (extractBlocks ms ns w)) ↔ Alternation q ms P
  | q, [], [], _, _, P => by simp [extractBlocks, alternation_nil]
  | true, m :: ms, n :: ns, hlen, hle, P => by
    have hmn : m ≤ n := hle 0 (by simp) (by simp)
    have hlen' : ms.length = ns.length := by simpa using hlen
    have hle' : ∀ i (h1 : i < ms.length) (h2 : i < ns.length), ms[i] ≤ ns[i] := fun i h1 h2 =>
      hle (i + 1) (by simp; omega) (by simp; omega)
    rw [alternation_true_cons, alternation_true_cons]
    constructor
    · rintro ⟨w, hw, hrest⟩
      refine ⟨w.take m, by simp [hw, hmn], ?_⟩
      have hdrop : ∀ v : List Bool, (w ++ v).take m = w.take m ∧ (w ++ v).drop n = v := by
        intro v
        exact ⟨by rw [List.take_append_of_le_length (by omega)],
          by rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
            List.nil_append]⟩
      have hcongr : Alternation false ns (fun v => P (w.take m ++ extractBlocks ms ns v)) := by
        refine (alternation_congr fun v => ?_).mp hrest
        simp only [extractBlocks, (hdrop v).1, (hdrop v).2]
      exact (alternation_extractBlocks false ms ns hlen' hle'
        (fun v => P (w.take m ++ v))).mp hcongr
    · rintro ⟨u, hu, hrest⟩
      let w := u ++ List.replicate (n - m) false
      have hw : w.length = n := by simp [w, hu, hmn]
      have htake : w.take m = u := by
        simp [w, List.take_append_of_le_length (by omega : m ≤ u.length), hu]
      refine ⟨w, hw, ?_⟩
      have hcongr : Alternation false ns (fun v => P (u ++ extractBlocks ms ns v)) :=
        (alternation_extractBlocks false ms ns hlen' hle' (fun v => P (u ++ v))).mpr hrest
      refine (alternation_congr fun v => ?_).mp hcongr
      have hdrop : (w ++ v).take m = u ∧ (w ++ v).drop n = v := by
        exact ⟨by rw [List.take_append_of_le_length (by omega), htake],
          by rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
            List.nil_append]⟩
      simp only [extractBlocks, hdrop.1, hdrop.2]
  | false, m :: ms, n :: ns, hlen, hle, P => by
    have hmn : m ≤ n := hle 0 (by simp) (by simp)
    have hlen' : ms.length = ns.length := by simpa using hlen
    have hle' : ∀ i (h1 : i < ms.length) (h2 : i < ns.length), ms[i] ≤ ns[i] := fun i h1 h2 =>
      hle (i + 1) (by simp; omega) (by simp; omega)
    rw [alternation_false_cons, alternation_false_cons]
    constructor
    · intro hall u hu
      let w := u ++ List.replicate (n - m) false
      have hw : w.length = n := by simp [w, hu, hmn]
      have htake : w.take m = u := by
        simp [w, List.take_append_of_le_length (by omega : m ≤ u.length), hu]
      have hrest := hall w hw
      have hcongr : Alternation true ns (fun v => P (u ++ extractBlocks ms ns v)) := by
        refine (alternation_congr fun v => ?_).mp hrest
        have hdrop : (w ++ v).take m = u ∧ (w ++ v).drop n = v :=
          ⟨by rw [List.take_append_of_le_length (by omega), htake],
           by rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
             List.nil_append]⟩
        simp only [extractBlocks, hdrop.1, hdrop.2]
      exact (alternation_extractBlocks true ms ns hlen' hle' (fun v => P (u ++ v))).mp hcongr
    · intro hall w hw
      have hrest := hall (w.take m) (by simp [hw, hmn])
      have hcongr : Alternation true ns (fun v => P (w.take m ++ extractBlocks ms ns v)) :=
        (alternation_extractBlocks true ms ns hlen' hle' (fun v => P (w.take m ++ v))).mpr hrest
      refine (alternation_congr fun v => ?_).mp hcongr
      have hdrop : (w ++ v).take m = w.take m ∧ (w ++ v).drop n = v :=
        ⟨by rw [List.take_append_of_le_length (by omega)],
         by rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
           List.nil_append]⟩
      simp only [extractBlocks, hdrop.1, hdrop.2]
  | _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _ :: _, [], hlen, _, _ => by simp at hlen

private theorem computableInPolyTime_extractBlocks {α : Type} {enc : α ↪ List Bool} :
    ∀ (ps qs : List (Polynomial ℕ)), ps.length = qs.length →
      ∀ {a : α → ℕ} {b : α → ℕ} {w : α → List Bool},
      ComputableInPolyTime a enc encUnary →
      ComputableInPolyTime b enc encUnary →
      ComputableInPolyTime w enc encBits →
      ComputableInPolyTime
        (fun x => extractBlocks (ps.map fun p => p.eval (a x)) (qs.map fun q => q.eval (b x)) (w x))
        enc encBits
  | [], [], _, _, _, _, _, _, _ => ComputableInPolyTime.const []
  | p :: ps, q :: qs, hlen, a, b, w, ha, hb, hw => by
    have hp : ComputableInPolyTime (fun x => p.eval (a x)) enc encUnary :=
      (ComputableInPolyTime.unary_eval p).comp ha
    have hq : ComputableInPolyTime (fun x => q.eval (b x)) enc encUnary :=
      (ComputableInPolyTime.unary_eval q).comp hb
    have htake := ComputableInPolyTime.bitsTakeWithInput hw hp
    have hdrop := ComputableInPolyTime.bitsDropWithInput hw hq
    have hrec := computableInPolyTime_extractBlocks ps qs (by simpa using hlen) ha hb hdrop
    exact ComputableInPolyTime.bitsAppend htake hrec
  | [], _ :: _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _, _, _ => by simp at hlen

private theorem P_compl {α : Type} {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ P enc) :
    Aᶜ ∈ P enc := by
  rcases hA with ⟨f, hf, hAf⟩
  refine ⟨fun a => !(f a), ComputableInPolyTime.bool_not.comp hf, fun a => ?_⟩
  simp [hAf a]

/-- **Polynomial Hierarchy Collapse**: if `NP ⊆ P`, then every level `Σ_k P` and `Π_k P` collapses
to `P`, hence `PH = P`. -/
theorem SigmaP_and_PiP_eq_P_of_NP_subset_P (hNP : NP encBits ⊆ P encBits) :
    ∀ k : ℕ, SigmaP k encBits = P encBits ∧ PiP k encBits = P encBits := by
  intro k
  induction k with
  | zero => exact ⟨SigmaP_zero, PiP_zero⟩
  | succ k ih =>
    have hSigma : SigmaP (k + 1) encBits = P encBits := by
      apply Set.Subset.antisymm ?_ (P_subset_SigmaP_zero.trans (SigmaP_mono (Nat.zero_le _)))
      intro A hA
      rcases mem_SigmaP.mp hA with ⟨ps, V, hlen, hV, hVer⟩
      cases ps with
      | nil => simp at hlen
      | cons p0 ps' =>
        have hlen' : ps'.length = k := by simpa using hlen
        let dec := Decoder.pair Decoder.bits Decoder.bits
        obtain ⟨d, hd⟩ := dec.computableInPolyTime.exists_polynomial_eval_length_le Polynomial.X
        have hx_le : ∀ z : List Bool, (dec.decode z).1.length ≤ d.eval z.length := by
          intro z
          have h1 := hd z
          rw [Polynomial.eval_X, length_encPair, encBits_apply, encBits_apply, encBits_apply] at h1
          omega
        let qs : List (Polynomial ℕ) := ps'.map fun q => q.comp d
        let B : Set (List Bool) :=
          {z | Alternation false (ps'.map fun q => q.eval (dec.decode z).1.length)
            fun v => V ((dec.decode z).1, (dec.decode z).2 ++ v) = true}
        have hB_Pi : B ∈ PiP k encBits := by
          let V' : List Bool × List Bool → Bool := fun zv =>
            let xw := dec.decode zv.1
            let v' := extractBlocks (ps'.map fun q => q.eval xw.1.length)
              (qs.map fun q => q.eval zv.1.length) zv.2
            V (xw.1, xw.2 ++ v')
          have hV' : ComputableInPolyTime V' (encPair encBits encBits) encBool := by
            let E := encPair encBits encBits
            have hdec : ComputableInPolyTime (fun zv : List Bool × List Bool => dec.decode zv.1)
                E (encPair encBits encBits) :=
              dec.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits)
            have hx := (ComputableInPolyTime.fst encBits encBits).comp hdec
            have hw := (ComputableInPolyTime.snd encBits encBits).comp hdec
            have hlenX : ComputableInPolyTime
                (fun zv : List Bool × List Bool => (dec.decode zv.1).1.length) E encUnary := by
              fun_prop
            have hlenZ : ComputableInPolyTime (fun zv : List Bool × List Bool => zv.1.length)
                E encUnary := by
              fun_prop
            have hv' := computableInPolyTime_extractBlocks ps' qs (by simp [qs]) hlenX hlenZ
              (ComputableInPolyTime.snd encBits encBits)
            exact hV.comp (hx.prod (ComputableInPolyTime.bitsAppend hw hv'))
          refine mem_PiP.mpr ⟨qs, V', by simp [qs, hlen'], hV', fun z => ?_⟩
          change z ∈ B ↔
            Alternation false (qs.map fun q => q.eval z.length) fun v => V' (z, v) = true
          have hle_blocks : ∀ i (h1 : i < (ps'.map fun q => q.eval (dec.decode z).1.length).length)
              (h2 : i < (qs.map fun q => q.eval z.length).length),
              (ps'.map fun q => q.eval (dec.decode z).1.length)[i] ≤
                (qs.map fun q => q.eval z.length)[i] := by
            intro i h1 h2
            simp only [qs, List.getElem_map, Polynomial.eval_comp]
            exact natPoly_eval_mono _ (hx_le z)
          exact (alternation_extractBlocks false
            (ps'.map fun q => q.eval (dec.decode z).1.length)
            (qs.map fun q => q.eval z.length) (by simp [qs]) hle_blocks
            (fun v => V ((dec.decode z).1, (dec.decode z).2 ++ v) = true)).symm
        rw [ih.2] at hB_Pi
        rcases hB_Pi with ⟨fB, hfB, hB_eq⟩
        have hA_NP : A ∈ NP encBits := by
          refine ⟨p0, fun xw => fB (encPair encBits encBits xw),
            hfB.comp ComputableInPolyTime.id', fun x => ?_⟩
          rw [hVer x]
          simp only [List.map_cons, alternation_true_cons]
          constructor
          · rintro ⟨w, hw, hrest⟩
            refine ⟨w, hw, ?_⟩
            rw [← hB_eq]
            change Alternation false (ps'.map fun q =>
                q.eval (dec.decode (encPair encBits encBits (x, w))).1.length)
              fun v => V ((dec.decode (encPair encBits encBits (x, w))).1,
                (dec.decode (encPair encBits encBits (x, w))).2 ++ v) = true
            rw [dec.decode_enc (x, w)]
            exact hrest
          · rintro ⟨w, hw, hfb⟩
            refine ⟨w, hw, ?_⟩
            have hm := (hB_eq (encPair encBits encBits (x, w))).mpr hfb
            change Alternation false (ps'.map fun q =>
                q.eval (dec.decode (encPair encBits encBits (x, w))).1.length)
              fun v => V ((dec.decode (encPair encBits encBits (x, w))).1,
                (dec.decode (encPair encBits encBits (x, w))).2 ++ v) = true at hm
            rw [dec.decode_enc (x, w)] at hm
            exact hm
        exact hNP hA_NP
    have hPi : PiP (k + 1) encBits = P encBits := by
      ext A
      rw [← compl_mem_SigmaP_iff, hSigma]
      exact ⟨fun h => by simpa using P_compl h, P_compl⟩
    exact ⟨hSigma, hPi⟩

/-- If `NP ⊆ P`, then `PH = P`. -/
theorem PH_eq_P_of_NP_subset_P (hNP : NP encBits ⊆ P encBits) :
    PH encBits = P encBits := by
  ext A
  rw [mem_PH]
  constructor
  · rintro ⟨k, hk⟩
    rwa [(SigmaP_and_PiP_eq_P_of_NP_subset_P hNP k).1] at hk
  · intro hA
    exact ⟨0, P_subset_SigmaP_zero hA⟩

/-- If `P = NP^{⊕P}` (every `NP^A` language with `A ∈ ⊕P` belongs to `P`), then `PH = P`. -/
theorem PH_eq_P_of_NPWithOracle_ParityP_subset_P
    (h : ∀ A ∈ ParityP encBits, NPWithOracle A encBits ⊆ P encBits) :
    PH encBits = P encBits := by
  have hemp : (∅ : Set (List Bool)) ∈ ParityP encBits :=
    P_subset_ParityP ⟨fun _ => false, ComputableInPolyTime.const false, fun _ => by simp⟩
  have hNP : NP encBits ⊆ P encBits := fun L hL =>
    h ∅ hemp (NP_subset_NPWithOracle ∅ encBits hL)
  exact PH_eq_P_of_NP_subset_P hNP

end CslibFrontier.Complexity
