/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init

public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Finset.Card

import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Succinctly Represented Nondeterministic Finite Automata: Carriers, Closure, and Lower Bounds

This module defines succinctly represented nondeterministic finite automata (`SuccinctNFA`),
whose state space `BitString stateWidth` and alphabet `BitString symWidth` are specified implicitly
by De Morgan Boolean circuits (`Cslib.Circuits.Circuit`) for initial states, accepting states, and
transitions. Under standard Lean axioms, we establish:

1. **Uniform polynomial-time circuit synthesis (`exists_paramCircuit`)**: any polynomial-time
   predicate `f : π × List Bool → Bool` on fixed-width bit strings `w p` (computed in unary in
   polynomial time) compiles in polynomial time to a genuine De Morgan Boolean circuit
   `Circuit signature (w p) 1` evaluating `f (p, ·)`.
2. **Fooling-set state-width lower bound (`card_foolingSet_le_two_pow`)**: any fooling set `S` for
   `L(M)` satisfies `#S ≤ 2 ^ M.stateWidth`.
3. **Polynomial-time closure under intersection and union (`inter`, `union`)**: explicit product
   and tagged-sum constructions recognizing `L(M₁) ∩ L(M₂)` and `L(M₁) ∪ L(M₂)`.

The `PSPACE`-completeness of `SuccinctNFANonempty` is established in the companion module
`CslibFrontier.Computability.Automata.SuccinctNFAComplexity`.

## Main definitions

* `CslibFrontier.SuccinctNFA`: succinctly represented NFA over state space `BitString stateWidth`
  and
  alphabet `BitString symWidth` via De Morgan circuits `init`, `accept`, and `trans`.
* `CslibFrontier.SuccinctNFA.encSuccinctNFA`: binary encoding of `SuccinctNFA`.
* `CslibFrontier.SuccinctNFA.AcceptsWord`, `CslibFrontier.SuccinctNFA.language`: run and language
  semantics.
* `CslibFrontier.SuccinctNFA.SuccinctNFANonempty`: the non-emptiness decision problem for
  `SuccinctNFA`.
* `CslibFrontier.SuccinctNFA.inter`, `CslibFrontier.SuccinctNFA.union`: intersection and union
  constructions.

## Main results

* `CslibFrontier.SuccinctNFA.exists_paramCircuit`: polynomial-time compilation of parameterized
  fixed-width predicates into De Morgan circuits.
* `CslibFrontier.SuccinctNFA.card_foolingSet_le_two_pow`: fooling-set lower bound `#S ≤ 2 ^
  stateWidth`.
* `CslibFrontier.SuccinctNFA.computableInPolyTime_inter`,
  `CslibFrontier.SuccinctNFA.acceptsWord_inter_iff`:
  polynomial-time intersection of succinct NFAs.
* `CslibFrontier.SuccinctNFA.computableInPolyTime_union`,
  `CslibFrontier.SuccinctNFA.acceptsWord_union_iff`:
  polynomial-time union of succinct NFAs.
-/

public section

namespace CslibFrontier

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM ComputableInPolyTime

/-- A succinctly represented nondeterministic finite automaton (`SuccinctNFA`) with state bit-width
`stateWidth` (state space `BitString stateWidth` of cardinality `2 ^ stateWidth`) and symbol
bit-width `symWidth` (alphabet `BitString symWidth`), specified by single-output De Morgan Boolean
circuits for initial states, accepting states, and transitions. -/
@[ext]
structure SuccinctNFA where
  /-- Bit-width of state descriptions (`Q = BitString stateWidth`). -/
  stateWidth : ℕ
  /-- Bit-width of alphabet symbols (`Σ = BitString symWidth`). -/
  symWidth : ℕ
  /-- Single-output Boolean circuit recognizing initial states `q ∈ Q₀`. -/
  init : Circuit signature stateWidth 1
  /-- Single-output Boolean circuit recognizing accepting states `q ∈ F`. -/
  accept : Circuit signature stateWidth 1
  /-- Single-output Boolean circuit recognizing transitions `(q, a, q') ∈ Δ`. -/
  trans : Circuit signature (stateWidth + symWidth + stateWidth) 1

namespace SuccinctNFA

/-! ### Encoding and polynomial-time projections -/

/-- Underlying tuple representation `(stateWidth, symWidth, init.code, accept.code, trans.code)`. -/
@[expose] def toTuple (M : SuccinctNFA) :
    ℕ × ℕ × CircuitCode × CircuitCode × CircuitCode :=
  (M.stateWidth, M.symWidth, M.init.code, M.accept.code, M.trans.code)

theorem toTuple_injective : Function.Injective toTuple := by
  rintro ⟨sw₁, aw₁, i₁, f₁, t₁⟩ ⟨sw₂, aw₂, i₂, f₂, t₂⟩ h
  simp only [toTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hi, hf, ht⟩ := h
  rw [Circuit.code_injective hi, Circuit.code_injective hf, Circuit.code_injective ht]

/-- Encoding of the tuple representation of `SuccinctNFA`: widths in unary and circuit codes in
binary (`encCode`). -/
abbrev encTuple : (ℕ × ℕ × CircuitCode × CircuitCode × CircuitCode) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encCode (encPair encCode encCode)))

/-- Canonical binary encoding of `SuccinctNFA`. -/
@[expose] def encSuccinctNFA : SuccinctNFA ↪ List Bool :=
  ⟨fun M ↦ encTuple M.toTuple, fun _ _ h ↦ toTuple_injective (encTuple.injective h)⟩

@[simp]
theorem encSuccinctNFA_apply (M : SuccinctNFA) :
    encSuccinctNFA M = encTuple M.toTuple :=
  rfl

private lemma computableInPolyTime_toTuple :
    ComputableInPolyTime toTuple encSuccinctNFA encTuple :=
  of_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_stateWidth :
    ComputableInPolyTime stateWidth encSuccinctNFA encUnary :=
  computableInPolyTime_toTuple.fst'

@[fun_prop]
theorem computableInPolyTime_symWidth :
    ComputableInPolyTime symWidth encSuccinctNFA encUnary :=
  computableInPolyTime_toTuple.snd'.fst'

@[fun_prop]
theorem computableInPolyTime_initCircuit :
    ComputableInPolyTime (fun M : SuccinctNFA ↦ (⟨M.stateWidth, M.init⟩ : Σ n,
      Circuit signature n 1))
      encSuccinctNFA (encCircuit 1) :=
  (computableInPolyTime_stateWidth.prod computableInPolyTime_toTuple.snd'.snd'.fst').of_enc_eq
    fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_acceptCircuit :
    ComputableInPolyTime
      (fun M : SuccinctNFA ↦ (⟨M.stateWidth, M.accept⟩ : Σ n, Circuit signature n 1))
      encSuccinctNFA (encCircuit 1) :=
  (computableInPolyTime_stateWidth.prod
    computableInPolyTime_toTuple.snd'.snd'.snd'.fst').of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_transCircuit :
    ComputableInPolyTime
      (fun M : SuccinctNFA ↦
        (⟨M.stateWidth + M.symWidth + M.stateWidth, M.trans⟩ : Σ n, Circuit signature n 1))
      encSuccinctNFA (encCircuit 1) := by
  have harity : ComputableInPolyTime
      (fun M : SuccinctNFA ↦ M.stateWidth + M.symWidth + M.stateWidth) encSuccinctNFA encUnary :=
    unary_add' (unary_add' computableInPolyTime_stateWidth computableInPolyTime_symWidth)
      computableInPolyTime_stateWidth
  exact (harity.prod computableInPolyTime_toTuple.snd'.snd'.snd'.snd').of_enc_eq fun _ ↦ rfl

/-- Construct a `SuccinctNFA` in polynomial time from computed unary widths and circuit codes. -/
theorem computableInPolyTime_mk {α : Type} {encIn : α ↪ List Bool}
    {sw aw : α → ℕ}
    {ic : (a : α) → Circuit signature (sw a) 1}
    {fc : (a : α) → Circuit signature (sw a) 1}
    {tc : (a : α) → Circuit signature (sw a + aw a + sw a) 1}
    (hsw : ComputableInPolyTime sw encIn encUnary)
    (haw : ComputableInPolyTime aw encIn encUnary)
    (hic : ComputableInPolyTime (fun a ↦ (ic a).code) encIn encCode)
    (hfc : ComputableInPolyTime (fun a ↦ (fc a).code) encIn encCode)
    (htc : ComputableInPolyTime (fun a ↦ (tc a).code) encIn encCode) :
    ComputableInPolyTime (fun a ↦ SuccinctNFA.mk (sw a) (aw a) (ic a) (fc a) (tc a))
      encIn encSuccinctNFA :=
  (hsw.prod (haw.prod (hic.prod (hfc.prod htc)))).of_enc_eq fun _ ↦ rfl

/-! ### Uniform polynomial-time parameterized circuit synthesis -/

private def remapWire (M W i : ℕ) : ℕ :=
  if i < M then W + i else if i < M + W then i - M else i

private def constGates (F : List Bool) : List (Op × List ℕ) :=
  F.map fun b ↦ (Op.const b, [])

private def remapGates (M W : ℕ) (gates : List (Op × List ℕ)) : List (Op × List ℕ) :=
  gates.map fun g ↦ (g.1, g.2.map (remapWire M W))

private lemma remapWire_lt {M W k i : ℕ} (hi : i < (M + W) + k) :
    remapWire M W i < W + (M + k) := by
  unfold remapWire
  split_ifs <;> omega

private lemma isCodeFrom_constGates (W k : ℕ) (F : List Bool) :
    Program.IsCodeFrom signature W k (constGates F) := by
  induction F generalizing k with
  | nil => simp [constGates, Program.IsCodeFrom]
  | cons b F ih =>
    rw [constGates, List.map_cons, ← constGates]
    exact ⟨⟨rfl, nofun⟩, by simpa only [Nat.add_assoc] using ih (k + 1)⟩

private lemma isCodeFrom_remapGates {M W k : ℕ} {gates : List (Op × List ℕ)}
    (hg : Program.IsCodeFrom signature (M + W) k gates) :
    Program.IsCodeFrom signature W (M + k) (remapGates M W gates) := by
  induction gates generalizing k with
  | nil => simp [remapGates, Program.IsCodeFrom]
  | cons g gates ih =>
    obtain ⟨⟨hlen, hmem⟩, hrest⟩ := hg
    rw [remapGates, List.map_cons, ← remapGates]
    refine ⟨⟨by simp [hlen], fun j hj ↦ ?_⟩, by simpa only [Nat.add_assoc] using ih hrest⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    exact remapWire_lt (hmem i hi)

private lemma evalCode_constGates (x F : List Bool) :
    evalCode interpretation false x (constGates F) = x ++ F := by
  induction F generalizing x with
  | nil => simp [constGates, evalCode]
  | cons b F ih =>
    rw [constGates, List.map_cons, ← constGates]
    change evalCode interpretation false
        (evalCodeStep interpretation false (x, (Op.const b, []))) (constGates F) =
      x ++ b :: F
    have hstep : evalCodeStep interpretation false (x, (Op.const b, [])) = x ++ [b] := rfl
    rw [hstep, ih, List.append_assoc]
    rfl

private lemma evalCode_remapGates {M W k : ℕ} (gates : List (Op × List ℕ))
    (hg : Program.IsCodeFrom signature (M + W) k gates)
    (V₁ V₂ : List Bool) (hV₁ : V₁.length = W + M + k) (hV₂ : V₂.length = M + W + k)
    (heq : ∀ i < M + W + k, V₁.getD (remapWire M W i) false = V₂.getD i false) :
    ∀ i < M + W + (k + gates.length),
      (evalCode interpretation false V₁ (remapGates M W gates)).getD (remapWire M W i) false =
        (evalCode interpretation false V₂ gates).getD i false := by
  induction gates generalizing k V₁ V₂ with
  | nil =>
    simpa [remapGates, evalCode] using heq
  | cons g gates ih =>
    obtain ⟨⟨hlen, hargs⟩, hrest⟩ := hg
    rcases g with ⟨op, args⟩
    rw [remapGates, List.map_cons, ← remapGates]
    intro i hi
    change (evalCode interpretation false
          (evalCodeStep interpretation false (V₁, (op, args.map (remapWire M W))))
          (remapGates M W gates)).getD (remapWire M W i) false =
        (evalCode interpretation false
          (evalCodeStep interpretation false (V₂, (op, args))) gates).getD i false
    have hval_eq :
        interpretation op (fun a : Fin (signature.Arity op) ↦
          (args.map (remapWire M W))[a.1]?.elim false (fun w ↦ V₁.getD w false)) =
        interpretation op (fun a : Fin (signature.Arity op) ↦
          args[a.1]?.elim false (fun w ↦ V₂.getD w false)) := by
      congr 1
      funext a
      have ha : a.1 < args.length := a.isLt.trans_eq hlen.symm
      simp only [List.getElem?_map, List.getElem?_eq_getElem ha, Option.map_some, Option.elim_some]
      exact heq args[a.1] (hargs _ (List.getElem_mem ha))
    let vBit : Bool :=
      interpretation op (fun a ↦ args[a.1]?.elim false (fun w ↦ V₂.getD w false))
    have hstep₁ : evalCodeStep interpretation false (V₁, (op, args.map (remapWire M W))) =
        V₁ ++ [vBit] := by
      simp only [evalCodeStep, vBit]
      rw [hval_eq]
    have hstep₂ : evalCodeStep interpretation false (V₂, (op, args)) = V₂ ++ [vBit] := rfl
    rw [hstep₁, hstep₂]
    have hlen₁' : (V₁ ++ [vBit]).length = W + M + (k + 1) := by
      rw [List.length_append, hV₁, List.length_singleton]; omega
    have hlen₂' : (V₂ ++ [vBit]).length = M + W + (k + 1) := by
      rw [List.length_append, hV₂, List.length_singleton]; omega
    have heq' : ∀ j < M + W + (k + 1),
        (V₁ ++ [vBit]).getD (remapWire M W j) false = (V₂ ++ [vBit]).getD j false := by
      intro j hj
      by_cases hjk : j < M + W + k
      · have hr : remapWire M W j < W + (M + k) := remapWire_lt hjk
        rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
        exact heq j hjk
      · have hj_eq : j = M + W + k := by omega
        subst hj_eq
        have hr_eq : remapWire M W (M + W + k) = W + M + k := by
          unfold remapWire
          split_ifs <;> omega
        rw [hr_eq, List.getD_append_right _ _ _ _ (by omega),
          List.getD_append_right _ _ _ _ (by omega), hV₁, hV₂, Nat.sub_self, Nat.sub_self]
    exact ih hrest (V₁ ++ [vBit]) (V₂ ++ [vBit]) hlen₁' hlen₂' heq' i
      (by simp only [List.length_cons] at hi; omega)

/-- **Uniform polynomial-time parameterized circuit synthesis**: given a polynomial-time unary
width `w : π → ℕ` and a polynomial-time Boolean predicate `f : π × List Bool → Bool`, there is a
family of De Morgan circuits `C p : Circuit signature (w p) 1` whose codes `(C p).code` are
computable in polynomial time from `p` (`encCode`) and satisfy
`(C p).eval interpretation x 0 = f (p, List.ofFn x)` for every `p : π` and `x : BitString (w p)`. -/
theorem exists_paramCircuit {π : Type} {encP : π ↪ List Bool}
    {w : π → ℕ} (hw : ComputableInPolyTime w encP encUnary)
    {f : π × List Bool → Bool} (hf : ComputableInPolyTime f (encPair encP encBits) encBool) :
    ∃ C : (p : π) → Circuit signature (w p) 1,
      ComputableInPolyTime (fun p ↦ (C p).code) encP encCode ∧
      ∀ (p : π) (x : BitString (w p)),
        (C p).eval interpretation x 0 = f (p, List.ofFn x) := by
  obtain ⟨circuits, hcircCode, hcircEval⟩ := CircuitValue.exists_uniformCircuits hf
  let rawCode (p : π) : CircuitCode :=
    let F := frame (encP p)
    let W := w p
    let c := (circuits (F.length + W)).code
    (constGates F ++ remapGates F.length W c.1, c.2.map (remapWire F.length W))
  have hisSome : ∀ p : π,
      (Circuit.ofCode (w p) 1 (rawCode p) : Option (Circuit signature (w p) 1)).isSome := by
    intro p
    let F := frame (encP p)
    let W := w p
    have horig : (Circuit.ofCode (F.length + W) 1 (circuits (F.length + W)).code :
        Option (Circuit signature (F.length + W) 1)).isSome := by
      rw [Circuit.ofCode_code]; rfl
    obtain ⟨hprog, hout_len, hout_lt⟩ := Circuit.isSome_ofCode_iff.mp horig
    rw [Circuit.isSome_ofCode_iff]
    have hconst_len : (constGates F).length = F.length := by simp [constGates]
    have hrem : Program.IsCodeFrom signature W (0 + (constGates F).length)
        (remapGates F.length W (circuits (F.length + W)).code.1) := by
      rw [Nat.zero_add, hconst_len]
      simpa using isCodeFrom_remapGates hprog
    refine ⟨(Program.isCodeFrom_append _ _ _).mpr ⟨isCodeFrom_constGates W 0 F, hrem⟩, ?_, ?_⟩
    · dsimp only [rawCode]
      rw [List.length_map]
      exact hout_len
    · intro o ho
      dsimp only [rawCode] at ho ⊢
      obtain ⟨o₀, ho₀, rfl⟩ := List.mem_map.mp ho
      have hlt := remapWire_lt (hout_lt o₀ ho₀)
      simp only [List.length_append, constGates, remapGates, List.length_map]
      omega
  let C (p : π) : Circuit signature (w p) 1 :=
    (Circuit.ofCode (w p) 1 (rawCode p)).get (hisSome p)
  have hC_code : ∀ p : π, (C p).code = rawCode p := fun p ↦
    Circuit.code_of_ofCode_eq_some (Option.some_get _).symm
  refine ⟨C, ?_, fun p x ↦ ?_⟩
  · -- Polynomial-time computability of `rawCode`.
    have hF : ComputableInPolyTime (fun p : π ↦ frame (encP p)) encP encBits := bitsFrame encP
    have hM : ComputableInPolyTime (fun p : π ↦ (frame (encP p)).length) encP encUnary :=
      length_bits.comp hF
    have hN : ComputableInPolyTime (fun p : π ↦ (frame (encP p)).length + w p) encP encUnary :=
      unary_add' hM hw
    have hc : ComputableInPolyTime (fun p : π ↦ (circuits ((frame (encP p)).length + w p)).code)
        encP encCode := hcircCode.comp hN
    have hremapWire : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ ↦ remapWire q.1.1 q.1.2 q.2)
        (encPair (encPair encUnary encUnary) encNat) encNat := by
      unfold remapWire
      have hMb : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1)
          (encPair (encPair encUnary encUnary) encNat) encNat :=
        unary_to_binary.comp (fst _ _).fst'
      have hWb : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encUnary encUnary) encNat) encNat :=
        unary_to_binary.comp (fst _ _).snd'
      have hi : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encUnary encUnary) encNat) encNat := snd _ _
      exact ite_decide (binary_lt' hi hMb) (binary_add' hWb hi)
        (ite_decide (binary_lt' hi (binary_add' hMb hWb)) (binary_sub' hi hMb) hi)
    have hconstG : ComputableInPolyTime (fun p : π ↦ constGates (frame (encP p)))
        encP (encList encGate) := by
      unfold constGates
      refine mapWithInput (bitsToList.comp hF) ?_
      have hb : ComputableInPolyTime (fun q : π × Bool ↦ Op.const q.2)
          (encPair encP encBool) encOp :=
        (of_finite (encIn := encBool) (encOut := encOp) Op.const).comp (snd _ _)
      exact hb.prod (const [])
    have hremapG : ComputableInPolyTime
        (fun p : π ↦ remapGates (frame (encP p)).length (w p)
          (circuits ((frame (encP p)).length + w p)).code.1)
        encP (encList encGate) := by
      unfold remapGates
      refine mapWithInput hc.fst' ?_
      have hop : ComputableInPolyTime (fun q : π × (Op × List ℕ) ↦ q.2.1)
          (encPair encP encGate) encOp := (snd _ _).fst'
      have hargs : ComputableInPolyTime
          (fun q : π × (Op × List ℕ) ↦
            q.2.2.map (remapWire (frame (encP q.1)).length (w q.1)))
          (encPair encP encGate) (encList encNat) := by
        refine mapWithInput (snd _ _).snd' ?_
        exact hremapWire.comp
          (((hM.comp (fst _ _).fst').prod (hw.comp (fst _ _).fst')).prod (snd _ _))
      exact hop.prod hargs
    have houts : ComputableInPolyTime
        (fun p : π ↦
          (circuits ((frame (encP p)).length + w p)).code.2.map
            (remapWire (frame (encP p)).length (w p)))
        encP (encList encNat) := by
      refine mapWithInput hc.snd' ?_
      exact hremapWire.comp (((hM.comp (fst _ _)).prod (hw.comp (fst _ _))).prod (snd _ _))
    exact ((listAppend' hconstG hremapG).prod houts).of_enc_eq fun p ↦ by rw [hC_code]
  · -- Evaluation correctness of `C p` on `x : BitString (w p)`.
    let F := frame (encP p)
    let W := w p
    have horig : (Circuit.ofCode (F.length + W) 1 (circuits (F.length + W)).code :
        Option (Circuit signature (F.length + W) 1)).isSome := by
      rw [Circuit.ofCode_code]; rfl
    obtain ⟨hprog, hout_len, hout_lt⟩ := Circuit.isSome_ofCode_iff.mp horig
    have hpair_enc : encPair encP encBits (p, List.ofFn x) = F ++ List.ofFn x := rfl
    have hpair_len : (encPair encP encBits (p, List.ofFn x)).length = F.length + W := by
      rw [hpair_enc, List.length_append, List.length_ofFn]
    have hgoal_rhs := hcircEval (p, List.ofFn x)
    rw [Circuit.eval_eq_evalOutput, hC_code]
    have hout_C : ((C p).outputs 0).toNat =
        ((rawCode p).2).headD 0 := by
      have h2 := congrArg (fun c ↦ c.2.headD 0) (hC_code p)
      simpa [Circuit.code] using h2
    have hhead_map : ((rawCode p).2).headD 0 =
        remapWire F.length W ((circuits (F.length + W)).code.2.headD 0) := by
      dsimp only [rawCode]
      rcases hlist : (circuits (F.length + W)).code.2 with _ | ⟨o, os⟩
      · simp [hlist] at hout_len
      · rfl
    have ho_lt : (circuits (F.length + W)).code.2.headD 0 <
        (F.length + W) + (circuits (F.length + W)).code.1.length := by
      rcases hlist : (circuits (F.length + W)).code.2 with _ | ⟨o, os⟩
      · simp [hlist] at hout_len
      · exact hout_lt o (by simp [hlist])
    rw [hout_C, hhead_map, evalOutput]
    dsimp only [rawCode]
    rw [evalCode_append, evalCode_constGates]
    have hinit_eq : ∀ i < F.length + W + 0,
        (List.ofFn x ++ F).getD (remapWire F.length W i) false =
          (F ++ List.ofFn x).getD i false := by
      intro i hi
      unfold remapWire
      by_cases hiM : i < F.length
      · simp only [hiM, ↓reduceIte]
        have hlt1 : W + i < (List.ofFn x ++ F).length := by
          rw [List.length_append, List.length_ofFn]; dsimp only [W]; omega
        have hle1 : (List.ofFn x).length ≤ W + i := by
          rw [List.length_ofFn]; dsimp only [W]; omega
        have hlt2 : i < (F ++ List.ofFn x).length := by
          rw [List.length_append]; omega
        rw [List.getD_eq_getElem _ _ hlt1, List.getElem_append_right hle1,
          List.getD_eq_getElem _ _ hlt2, List.getElem_append_left hiM]
        congr 1
        rw [List.length_ofFn]
        dsimp only [W]
        omega
      · have hiMW : i < F.length + W := by omega
        simp only [hiM, ↓reduceIte, hiMW]
        have hsub : i - F.length < w p := by dsimp only [W] at hiMW; omega
        have hlt1 : i - F.length < (List.ofFn x ++ F).length := by
          rw [List.length_append, List.length_ofFn]; omega
        have hlt1' : i - F.length < (List.ofFn x).length := by
          rw [List.length_ofFn]; exact hsub
        have hlt2 : i < (F ++ List.ofFn x).length := by
          rw [List.length_append, List.length_ofFn]; dsimp only [W] at hiMW; omega
        have hle2 : F.length ≤ i := by omega
        rw [List.getD_eq_getElem _ _ hlt1, List.getElem_append_left hlt1', List.getElem_ofFn,
          List.getD_eq_getElem _ _ hlt2, List.getElem_append_right hle2]
        simp
    have hmain := evalCode_remapGates (circuits (F.length + W)).code.1 hprog
      (List.ofFn x ++ F) (F ++ List.ofFn x)
      (by rw [List.length_append, List.length_ofFn]; dsimp only [W]; omega)
      (by rw [List.length_append, List.length_ofFn]; dsimp only [W]; omega) hinit_eq
      ((circuits (F.length + W)).code.2.headD 0) (by simpa using ho_lt)
    dsimp only [F, W] at hmain ⊢
    rw [hmain, ← hgoal_rhs]
    have heval_orig :=
      Circuit.eval_eq_evalOutput (circuits (encPair encP encBits (p, List.ofFn x)).length)
        (fun i ↦ (encPair encP encBits (p, List.ofFn x))[i]) 0
    rw [heval_orig, evalOutput]
    have hofFn_eq :
        List.ofFn (fun i : Fin (encPair encP encBits (p, List.ofFn x)).length ↦
          (encPair encP encBits (p, List.ofFn x))[i]) = F ++ List.ofFn x := by
      apply List.ext_getElem (by rw [List.length_ofFn, hpair_len, List.length_append,
        List.length_ofFn])
      intro i h₁ h₂
      rw [List.getElem_ofFn, Fin.getElem_fin]
      simp only [hpair_enc]
    have hout_orig : ((circuits (F.length + W)).outputs 0).toNat =
        (circuits (F.length + W)).code.2.headD 0 := by
      simp [Circuit.code]
    rw [hofFn_eq, hpair_len]
    dsimp only [F, W] at hout_orig ⊢
    rw [hout_orig]

/-! ### Run semantics, language, and fooling-set lower bound -/

/-- State `q` is initial in `M`. -/
@[expose] def IsInitial (M : SuccinctNFA) (q : BitString M.stateWidth) : Prop :=
  M.init.eval interpretation q 0 = true

theorem isInitial_iff (M : SuccinctNFA) (q : BitString M.stateWidth) :
    M.IsInitial q ↔ M.init.eval interpretation q 0 = true :=
  Iff.rfl

/-- State `q` is accepting in `M`. -/
@[expose] def IsAccepting (M : SuccinctNFA) (q : BitString M.stateWidth) : Prop :=
  M.accept.eval interpretation q 0 = true

theorem isAccepting_iff (M : SuccinctNFA) (q : BitString M.stateWidth) :
    M.IsAccepting q ↔ M.accept.eval interpretation q 0 = true :=
  Iff.rfl

/-- Pack `(q, a, q')` into a single `BitString (stateWidth + symWidth + stateWidth)`. -/
@[expose] def packTransInput {sw aw : ℕ} (q : BitString sw) (a : BitString aw)
    (q' : BitString sw) : BitString (sw + aw + sw) :=
  Fin.append (Fin.append q a) q'

theorem packTransInput_eq {sw aw : ℕ} (q : BitString sw) (a : BitString aw)
    (q' : BitString sw) :
    packTransInput q a q' = Fin.append (Fin.append q a) q' :=
  rfl

/-- Transition `(q, a, q')` holds in `M`. -/
@[expose] def HasTrans (M : SuccinctNFA) (q : BitString M.stateWidth) (a : BitString M.symWidth)
    (q' : BitString M.stateWidth) : Prop :=
  M.trans.eval interpretation (packTransInput q a q') 0 = true

theorem hasTrans_iff (M : SuccinctNFA) (q : BitString M.stateWidth) (a : BitString M.symWidth)
    (q' : BitString M.stateWidth) :
    M.HasTrans q a q' ↔ M.trans.eval interpretation (packTransInput q a q') 0 = true :=
  Iff.rfl

/-- Inductive run predicate `RunFrom M q w q'`: `M` can transition from state `q` to state `q'`
along the symbol sequence `w : List (BitString M.symWidth)`. -/
inductive RunFrom (M : SuccinctNFA) :
    BitString M.stateWidth → List (BitString M.symWidth) → BitString M.stateWidth → Prop where
  | nil (q : BitString M.stateWidth) : RunFrom M q [] q
  | cons {q q₁ q₂ : BitString M.stateWidth} {a : BitString M.symWidth}
      {w : List (BitString M.symWidth)}
      (ht : M.HasTrans q a q₁) (hrest : RunFrom M q₁ w q₂) :
      RunFrom M q (a :: w) q₂

theorem runFrom_nil_iff {M : SuccinctNFA} {q q' : BitString M.stateWidth} :
    M.RunFrom q [] q' ↔ q = q' :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil q⟩

theorem runFrom_cons_iff {M : SuccinctNFA} {q q' : BitString M.stateWidth}
    {a : BitString M.symWidth} {w : List (BitString M.symWidth)} :
    M.RunFrom q (a :: w) q' ↔
      ∃ q₁ : BitString M.stateWidth, M.HasTrans q a q₁ ∧ M.RunFrom q₁ w q' :=
  ⟨fun h ↦ by cases h with | cons ht hr => exact ⟨_, ht, hr⟩,
   fun ⟨_, ht, hr⟩ ↦ .cons ht hr⟩

theorem RunFrom.append {M : SuccinctNFA} {q₀ q₁ q₂ : BitString M.stateWidth}
    {u v : List (BitString M.symWidth)}
    (hu : M.RunFrom q₀ u q₁) (hv : M.RunFrom q₁ v q₂) :
    M.RunFrom q₀ (u ++ v) q₂ := by
  induction hu with
  | nil _ => exact hv
  | cons ht _ ih => exact .cons ht (ih hv)

theorem RunFrom.split {M : SuccinctNFA} {q₀ q₂ : BitString M.stateWidth}
    {u v : List (BitString M.symWidth)} (h : M.RunFrom q₀ (u ++ v) q₂) :
    ∃ q₁ : BitString M.stateWidth, M.RunFrom q₀ u q₁ ∧ M.RunFrom q₁ v q₂ := by
  induction u generalizing q₀ with
  | nil => exact ⟨q₀, .nil q₀, h⟩
  | cons a u ih =>
    cases h with
    | cons ht hrest =>
      obtain ⟨q₁, hu, hv⟩ := ih hrest
      exact ⟨q₁, .cons ht hu, hv⟩

/-- `M` accepts word `w` if there exist an initial state `q₀` and an accepting state `qf` with a
run `RunFrom M q₀ w qf`. -/
@[expose] def AcceptsWord (M : SuccinctNFA) (w : List (BitString M.symWidth)) : Prop :=
  ∃ q₀ qf : BitString M.stateWidth, M.IsInitial q₀ ∧ M.RunFrom q₀ w qf ∧ M.IsAccepting qf

/-- Language `L(M)` recognized by `M`. -/
@[expose] def language (M : SuccinctNFA) : Set (List (BitString M.symWidth)) :=
  {w | M.AcceptsWord w}

/-- **Succinct NFA non-emptiness**: the set of `SuccinctNFA`s recognizing at least one word. -/
@[expose] def SuccinctNFANonempty : Set SuccinctNFA :=
  {M | M.language.Nonempty}

/-- **Fooling-set lower bound on succinct NFA state width**: if `S` is a finite set of word pairs
`(u, v)` such that `u ++ v ∈ M.language` for every `(u, v) ∈ S` and for any two distinct pairs
`p ≠ r` in `S`, either `p.1 ++ r.2 ∉ M.language` or `r.1 ++ p.2 ∉ M.language`, then
`S.card ≤ 2 ^ M.stateWidth`. -/
theorem card_foolingSet_le_two_pow (M : SuccinctNFA)
    (S : Finset (List (BitString M.symWidth) × List (BitString M.symWidth)))
    (hmem : ∀ p ∈ S, p.1 ++ p.2 ∈ M.language)
    (hfool : ∀ p ∈ S, ∀ r ∈ S, p ≠ r →
      p.1 ++ r.2 ∉ M.language ∨ r.1 ++ p.2 ∉ M.language) :
    S.card ≤ 2 ^ M.stateWidth := by
  classical
  have hex : ∀ p : S, ∃ q : BitString M.stateWidth,
      (∃ q₀, M.IsInitial q₀ ∧ M.RunFrom q₀ p.1.1 q) ∧
      (∃ qf, M.RunFrom q p.1.2 qf ∧ M.IsAccepting qf) := by
    rintro ⟨⟨u, v⟩, hp⟩
    obtain ⟨q₀, qf, hinit, hrun, hacc⟩ := hmem (u, v) hp
    obtain ⟨q, hu, hv⟩ := hrun.split
    exact ⟨q, ⟨q₀, hinit, hu⟩, ⟨qf, hv, hacc⟩⟩
  choose midState hmid using hex
  have hinj : Function.Injective midState := by
    rintro ⟨p, hp⟩ ⟨r, hr⟩ heq
    by_contra hne
    have hpr : p ≠ r := fun h ↦ hne (Subtype.ext h)
    obtain ⟨⟨q₀p, hip, hup⟩, ⟨qfp, hvp, hap⟩⟩ := hmid ⟨p, hp⟩
    obtain ⟨⟨q₀r, hir, hur⟩, ⟨qfr, hvr, har⟩⟩ := hmid ⟨r, hr⟩
    have hcross₁ : p.1 ++ r.2 ∈ M.language :=
      ⟨q₀p, qfr, hip, hup.append (heq ▸ hvr), har⟩
    have hcross₂ : r.1 ++ p.2 ∈ M.language :=
      ⟨q₀r, qfp, hir, hur.append (heq.symm ▸ hvp), hap⟩
    rcases hfool p hp r hr hpr with h1 | h2
    · exact h1 hcross₁
    · exact h2 hcross₂
  have hcard := Fintype.card_le_of_injective midState hinj
  simpa [Fintype.card_coe, BitString, Fintype.card_fun] using hcard

/-! ### List-based circuit evaluators and closure under intersection and union -/

theorem ofFn_packTransInput {sw aw : ℕ} (q : BitString sw) (a : BitString aw)
    (q' : BitString sw) :
    List.ofFn (packTransInput q a q') = List.ofFn q ++ List.ofFn a ++ List.ofFn q' := by
  unfold packTransInput
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.length_ofFn] at h₁
  simp only [List.getElem_ofFn]
  by_cases hi1 : i < sw + aw
  · have hfin1 : (⟨i, h₁⟩ : Fin (sw + aw + sw)) = Fin.castAdd sw ⟨i, hi1⟩ := rfl
    rw [hfin1, Fin.append_left (Fin.append q a) q' ⟨i, hi1⟩,
      List.getElem_append_left (by simp [hi1])]
    by_cases hi0 : i < sw
    · have hfin0 : (⟨i, hi1⟩ : Fin (sw + aw)) = Fin.castAdd aw ⟨i, hi0⟩ := rfl
      rw [hfin0, Fin.append_left q a ⟨i, hi0⟩, List.getElem_append_left (by simp [hi0]),
        List.getElem_ofFn]
    · have hfin0 : (⟨i, hi1⟩ : Fin (sw + aw)) = Fin.natAdd sw ⟨i - sw, by omega⟩ := by
        ext; dsimp; omega
      rw [hfin0, Fin.append_right q a ⟨i - sw, by omega⟩,
        List.getElem_append_right (by simp; omega)]
      simp
  · have hfin1 : (⟨i, h₁⟩ : Fin (sw + aw + sw)) =
        Fin.natAdd (sw + aw) ⟨i - (sw + aw), by omega⟩ := by
      ext; dsimp; omega
    rw [hfin1, Fin.append_right (Fin.append q a) q' ⟨i - (sw + aw), by omega⟩,
      List.getElem_append_right (by simp; omega)]
    simp

theorem bitString_ofList_ofFn {n : ℕ} (x : BitString n) :
    BitString.ofList n (List.ofFn x) = x := by
  funext i
  simp [BitString.ofList]

/-- Evaluate `M.init` on the first `M.stateWidth` bits of `u` (padded with `false`). -/
@[expose] def evalInitList (M : SuccinctNFA) (u : List Bool) : Bool :=
  M.init.eval interpretation (BitString.ofList M.stateWidth u) 0

/-- Evaluate `M.accept` on the first `M.stateWidth` bits of `u` (padded with `false`). -/
@[expose] def evalAcceptList (M : SuccinctNFA) (u : List Bool) : Bool :=
  M.accept.eval interpretation (BitString.ofList M.stateWidth u) 0

/-- Evaluate `M.trans` on `(q, a, q')` given as lists. -/
@[expose] def evalTransLists (M : SuccinctNFA) (q a q' : List Bool) : Bool :=
  M.trans.eval interpretation
    (BitString.ofList (M.stateWidth + M.symWidth + M.stateWidth)
      (q.take M.stateWidth ++ a.take M.symWidth ++ q'.take M.stateWidth)) 0

theorem evalInitList_ofFn (M : SuccinctNFA) (q : BitString M.stateWidth) :
    evalInitList M (List.ofFn q) = M.init.eval interpretation q 0 := by
  rw [evalInitList, bitString_ofList_ofFn]

theorem evalAcceptList_ofFn (M : SuccinctNFA) (q : BitString M.stateWidth) :
    evalAcceptList M (List.ofFn q) = M.accept.eval interpretation q 0 := by
  rw [evalAcceptList, bitString_ofList_ofFn]

theorem evalTransLists_ofFn (M : SuccinctNFA) (q : BitString M.stateWidth)
    (a : BitString M.symWidth) (q' : BitString M.stateWidth) :
    evalTransLists M (List.ofFn q) (List.ofFn a) (List.ofFn q') =
      M.trans.eval interpretation (packTransInput q a q') 0 := by
  unfold evalTransLists
  rw [List.take_of_length_le (Nat.le_of_eq List.length_ofFn),
    List.take_of_length_le (Nat.le_of_eq List.length_ofFn),
    List.take_of_length_le (Nat.le_of_eq List.length_ofFn),
    ← ofFn_packTransInput, bitString_ofList_ofFn]

@[fun_prop]
theorem computableInPolyTime_evalInitList {α : Type} {encIn : α ↪ List Bool}
    {m : α → SuccinctNFA} {u : α → List Bool}
    (hm : ComputableInPolyTime m encIn encSuccinctNFA)
    (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun x ↦ evalInitList (m x) (u x)) encIn encBool := by
  unfold evalInitList
  exact computableInPolyTime_evalCircuit (computableInPolyTime_initCircuit.comp hm) hu

@[fun_prop]
theorem computableInPolyTime_evalAcceptList {α : Type} {encIn : α ↪ List Bool}
    {m : α → SuccinctNFA} {u : α → List Bool}
    (hm : ComputableInPolyTime m encIn encSuccinctNFA)
    (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun x ↦ evalAcceptList (m x) (u x)) encIn encBool := by
  unfold evalAcceptList
  exact computableInPolyTime_evalCircuit (computableInPolyTime_acceptCircuit.comp hm) hu

@[fun_prop]
theorem computableInPolyTime_evalTransLists {α : Type} {encIn : α ↪ List Bool}
    {m : α → SuccinctNFA} {q a q' : α → List Bool}
    (hm : ComputableInPolyTime m encIn encSuccinctNFA)
    (hq : ComputableInPolyTime q encIn encBits)
    (ha : ComputableInPolyTime a encIn encBits)
    (hq' : ComputableInPolyTime q' encIn encBits) :
    ComputableInPolyTime (fun x ↦ evalTransLists (m x) (q x) (a x) (q' x)) encIn encBool := by
  unfold evalTransLists
  have hsw := computableInPolyTime_stateWidth.comp hm
  have haw := computableInPolyTime_symWidth.comp hm
  have hpack := bitsAppend (bitsAppend (bitsTakeWithInput hq hsw) (bitsTakeWithInput ha haw))
    (bitsTakeWithInput hq' hsw)
  exact computableInPolyTime_evalCircuit (computableInPolyTime_transCircuit.comp hm) hpack

/-- Initial-state predicate for the product (intersection) succinct NFA of `A₁` and `A₂`. -/
def interInitPred (p : (SuccinctNFA × SuccinctNFA) × List Bool) : Bool :=
  evalInitList p.1.1 (p.2.take p.1.1.stateWidth) &&
    evalInitList p.1.2 (p.2.drop p.1.1.stateWidth)

/-- Accepting-state predicate for the product (intersection) succinct NFA of `A₁` and `A₂`. -/
def interAcceptPred (p : (SuccinctNFA × SuccinctNFA) × List Bool) : Bool :=
  evalAcceptList p.1.1 (p.2.take p.1.1.stateWidth) &&
    evalAcceptList p.1.2 (p.2.drop p.1.1.stateWidth)

/-- Transition predicate for the product (intersection) succinct NFA of `A₁` and `A₂`. -/
def interTransPred (p : (SuccinctNFA × SuccinctNFA) × List Bool) : Bool :=
  let sw₁ := p.1.1.stateWidth
  let sw₂ := p.1.2.stateWidth
  let aw := p.1.1.symWidth
  let sw := sw₁ + sw₂
  let q := p.2.take sw
  let a := (p.2.drop sw).take aw
  let q' := p.2.drop (sw + aw)
  evalTransLists p.1.1 (q.take sw₁) a (q'.take sw₁) &&
    evalTransLists p.1.2 (q.drop sw₁) a (q'.drop sw₁)

private lemma computableInPolyTime_allFalse :
    ComputableInPolyTime (fun l : List Bool ↦ l.all (· == false)) encBits encBool := by
  have hcnt : ComputableInPolyTime (fun l : List Bool ↦ decide (l.count true = 0))
      encBits encBool := decide_eq' (bitsCountWithInput id' (const true)) (const 0)
  refine hcnt.of_enc_eq fun l ↦ congrArg encBool ?_
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq, List.count_eq_zero]
  simp

theorem exists_inter_circuits :
    ∃ (Ci Ca : (p : SuccinctNFA × SuccinctNFA) →
      Circuit signature (p.1.stateWidth + p.2.stateWidth) 1)
      (Ct : (p : SuccinctNFA × SuccinctNFA) →
        Circuit signature
          ((p.1.stateWidth + p.2.stateWidth) + p.1.symWidth + (p.1.stateWidth + p.2.stateWidth)) 1),
      ComputableInPolyTime (fun p ↦ (Ci p).code) (encPair encSuccinctNFA encSuccinctNFA) encCode ∧
      ComputableInPolyTime (fun p ↦ (Ca p).code) (encPair encSuccinctNFA encSuccinctNFA) encCode ∧
      ComputableInPolyTime (fun p ↦ (Ct p).code) (encPair encSuccinctNFA encSuccinctNFA) encCode ∧
      (∀ p x, (Ci p).eval interpretation x 0 = interInitPred (p, List.ofFn x)) ∧
      (∀ p x, (Ca p).eval interpretation x 0 = interAcceptPred (p, List.ofFn x)) ∧
      (∀ p x, (Ct p).eval interpretation x 0 = interTransPred (p, List.ofFn x)) := by
  let encP := encPair encSuccinctNFA encSuccinctNFA
  let encIn := encPair encP encBits
  have hM₁ : ComputableInPolyTime (fun p : SuccinctNFA × SuccinctNFA ↦ p.1) encP encSuccinctNFA :=
    fst _ _
  have hM₂ : ComputableInPolyTime (fun p : SuccinctNFA × SuccinctNFA ↦ p.2) encP encSuccinctNFA :=
    snd _ _
  have hsw₁ := computableInPolyTime_stateWidth.comp hM₁
  have hsw₂ := computableInPolyTime_stateWidth.comp hM₂
  have haw₁ := computableInPolyTime_symWidth.comp hM₁
  have hsw := unary_add' hsw₁ hsw₂
  have htw := unary_add' (unary_add' hsw haw₁) hsw
  have hp1 : ComputableInPolyTime (fun q : (SuccinctNFA × SuccinctNFA) × List Bool ↦ q.1)
      encIn encP := fst _ _
  have hp2 : ComputableInPolyTime (fun q : (SuccinctNFA × SuccinctNFA) × List Bool ↦ q.2)
      encIn encBits := snd _ _
  have hM₁q := hM₁.comp hp1
  have hM₂q := hM₂.comp hp1
  have hsw₁q := hsw₁.comp hp1
  have hswq := hsw.comp hp1
  have haw₁q := haw₁.comp hp1
  have hpInit : ComputableInPolyTime interInitPred encIn encBool :=
    bool_and'
      (computableInPolyTime_evalInitList hM₁q (bitsTakeWithInput hp2 hsw₁q))
      (computableInPolyTime_evalInitList hM₂q (bitsDropWithInput hp2 hsw₁q))
  have hpAcc : ComputableInPolyTime interAcceptPred encIn encBool :=
    bool_and'
      (computableInPolyTime_evalAcceptList hM₁q (bitsTakeWithInput hp2 hsw₁q))
      (computableInPolyTime_evalAcceptList hM₂q (bitsDropWithInput hp2 hsw₁q))
  have hpTrans : ComputableInPolyTime interTransPred encIn encBool := by
    unfold interTransPred
    have hq := bitsTakeWithInput hp2 hswq
    have ha := bitsTakeWithInput (bitsDropWithInput hp2 hswq) haw₁q
    have hq' := bitsDropWithInput hp2 (unary_add' hswq haw₁q)
    exact bool_and'
      (computableInPolyTime_evalTransLists hM₁q (bitsTakeWithInput hq hsw₁q) ha
        (bitsTakeWithInput hq' hsw₁q))
      (computableInPolyTime_evalTransLists hM₂q (bitsDropWithInput hq hsw₁q) ha
        (bitsDropWithInput hq' hsw₁q))
  obtain ⟨Ci, hCi_p, hCi_e⟩ := exists_paramCircuit hsw hpInit
  obtain ⟨Ca, hCa_p, hCa_e⟩ := exists_paramCircuit hsw hpAcc
  obtain ⟨Ct, hCt_p, hCt_e⟩ := exists_paramCircuit htw hpTrans
  exact ⟨Ci, Ca, Ct, hCi_p, hCa_p, hCt_p, hCi_e, hCa_e, hCt_e⟩

/-- Circuit triple underlying `inter`, kept non-exposed to avoid unfolding `Classical.choose`. -/
noncomputable def interCircuits (p : SuccinctNFA × SuccinctNFA) :
    Circuit signature (p.1.stateWidth + p.2.stateWidth) 1 ×
    Circuit signature (p.1.stateWidth + p.2.stateWidth) 1 ×
    Circuit signature
      ((p.1.stateWidth + p.2.stateWidth) + p.1.symWidth + (p.1.stateWidth + p.2.stateWidth)) 1 :=
  (exists_inter_circuits.choose p,
    exists_inter_circuits.choose_spec.choose p,
    exists_inter_circuits.choose_spec.choose_spec.choose p)

/-- **Product construction (`inter`) for `SuccinctNFA`s**: state width
`M₁.stateWidth + M₂.stateWidth` and symbol width `M₁.symWidth`. -/
@[expose] noncomputable def inter (p : SuccinctNFA × SuccinctNFA) : SuccinctNFA :=
  ⟨p.1.stateWidth + p.2.stateWidth, p.1.symWidth,
    (interCircuits p).1, (interCircuits p).2.1, (interCircuits p).2.2⟩

@[simp] theorem stateWidth_inter (M₁ M₂ : SuccinctNFA) :
    (inter (M₁, M₂)).stateWidth = M₁.stateWidth + M₂.stateWidth := rfl

@[simp] theorem symWidth_inter (M₁ M₂ : SuccinctNFA) :
    (inter (M₁, M₂)).symWidth = M₁.symWidth := rfl

/-- `inter` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_inter :
    ComputableInPolyTime inter (encPair encSuccinctNFA encSuccinctNFA) encSuccinctNFA := by
  have hspec := exists_inter_circuits.choose_spec.choose_spec.choose_spec
  have hsw : ComputableInPolyTime (fun p : SuccinctNFA × SuccinctNFA ↦ p.1.stateWidth +
    p.2.stateWidth)
      (encPair encSuccinctNFA encSuccinctNFA) encUnary :=
    unary_add' (computableInPolyTime_stateWidth.comp (fst _ _))
      (computableInPolyTime_stateWidth.comp (snd _ _))
  have haw : ComputableInPolyTime (fun p : SuccinctNFA × SuccinctNFA ↦ p.1.symWidth)
      (encPair encSuccinctNFA encSuccinctNFA) encUnary :=
    computableInPolyTime_symWidth.comp (fst _ _)
  exact computableInPolyTime_mk hsw haw hspec.1 hspec.2.1 hspec.2.2.1

/-- Correctness of `inter`: when `M₁.symWidth = M₂.symWidth`, `inter (M₁, M₂)` accepts `w` iff
both `M₁` and `M₂` accept `w`. -/
theorem acceptsWord_inter_iff (M₁ M₂ : SuccinctNFA) (hsym : M₁.symWidth = M₂.symWidth)
    (w : List (BitString M₁.symWidth)) :
    (inter (M₁, M₂)).AcceptsWord w ↔ M₁.AcceptsWord w ∧ M₂.AcceptsWord (hsym ▸ w) := by
  have hspec := exists_inter_circuits.choose_spec.choose_spec.choose_spec.2.2.2
  obtain ⟨hCi_eval, hCa_eval, hCt_eval⟩ := hspec
  rcases M₁ with ⟨sw₁, aw₁, i₁, a₁, t₁⟩
  rcases M₂ with ⟨sw₂, aw₂, i₂, a₂, t₂⟩
  dsimp only at hsym
  subst hsym
  let M₁ : SuccinctNFA := ⟨sw₁, aw₁, i₁, a₁, t₁⟩
  let M₂ : SuccinctNFA := ⟨sw₂, aw₁, i₂, a₂, t₂⟩
  let P : SuccinctNFA :=
    ⟨M₁.stateWidth + M₂.stateWidth, M₁.symWidth,
      (interCircuits (M₁, M₂)).1, (interCircuits (M₁, M₂)).2.1, (interCircuits (M₁, M₂)).2.2⟩
  change P.AcceptsWord w ↔ M₁.AcceptsWord w ∧ M₂.AcceptsWord w
  have htakeQ {n₁ n₂ : ℕ} (u : BitString (n₁ + n₂)) :
      (List.ofFn u).take n₁ = List.ofFn (fun i : Fin n₁ ↦ u (Fin.castAdd n₂ i)) := by
    apply List.ext_getElem (by simp); intro i _ _; simp [Fin.castAdd]
  have hdropQ {n₁ n₂ : ℕ} (u : BitString (n₁ + n₂)) :
      (List.ofFn u).drop n₁ = List.ofFn (fun j : Fin n₂ ↦ u (Fin.natAdd n₁ j)) := by
    apply List.ext_getElem (by simp); intro j _ _; simp [Fin.natAdd]
  have hsplit_init (q : BitString (M₁.stateWidth + M₂.stateWidth)) :
      P.IsInitial q ↔
        M₁.IsInitial (fun i ↦ q (Fin.castAdd M₂.stateWidth i)) ∧
          M₂.IsInitial (fun j ↦ q (Fin.natAdd M₁.stateWidth j)) := by
    dsimp only [IsInitial, P, interCircuits]
    rw [hCi_eval (M₁, M₂) q]
    simp only [interInitPred, Bool.and_eq_true, evalInitList, htakeQ, hdropQ,
      bitString_ofList_ofFn]
  have hsplit_acc (q : BitString (M₁.stateWidth + M₂.stateWidth)) :
      P.IsAccepting q ↔
        M₁.IsAccepting (fun i ↦ q (Fin.castAdd M₂.stateWidth i)) ∧
          M₂.IsAccepting (fun j ↦ q (Fin.natAdd M₁.stateWidth j)) := by
    dsimp only [IsAccepting, P, interCircuits]
    rw [hCa_eval (M₁, M₂) q]
    simp only [interAcceptPred, Bool.and_eq_true, evalAcceptList, htakeQ, hdropQ,
      bitString_ofList_ofFn]
  have hsplit_trans (q : BitString (M₁.stateWidth + M₂.stateWidth)) (a : BitString M₁.symWidth)
      (q' : BitString (M₁.stateWidth + M₂.stateWidth)) :
      P.HasTrans q a q' ↔
        M₁.HasTrans (fun i ↦ q (Fin.castAdd M₂.stateWidth i)) a
          (fun i ↦ q' (Fin.castAdd M₂.stateWidth i)) ∧
        M₂.HasTrans (fun j ↦ q (Fin.natAdd M₁.stateWidth j)) a
          (fun j ↦ q' (Fin.natAdd M₁.stateWidth j)) := by
    dsimp only [HasTrans, P, interCircuits]
    rw [hCt_eval (M₁, M₂) (packTransInput q a q')]
    simp only [interTransPred, Bool.and_eq_true, ofFn_packTransInput]
    let sw := M₁.stateWidth + M₂.stateWidth
    have hq_eq : (List.ofFn q ++ List.ofFn a ++ List.ofFn q').take sw = List.ofFn q := by
      rw [List.append_assoc, List.take_left' (by simp [sw])]
    have ha_eq : ((List.ofFn q ++ List.ofFn a ++ List.ofFn q').drop sw).take M₁.symWidth =
        List.ofFn a := by
      rw [List.append_assoc, List.drop_left' (by simp [sw]), List.take_left' (by simp)]
    have hq'_eq : (List.ofFn q ++ List.ofFn a ++ List.ofFn q').drop (sw + M₁.symWidth) =
        List.ofFn q' := by
      rw [List.drop_left' (by simp [sw])]
    rw [hq_eq, ha_eq, hq'_eq, htakeQ q, htakeQ q', hdropQ q, hdropQ q']
    rw [evalTransLists_ofFn M₁ _ a _, evalTransLists_ofFn M₂ _ a _]
  have hsplit_run (w' : List (BitString M₁.symWidth)) :
      ∀ (q q' : BitString (M₁.stateWidth + M₂.stateWidth)),
        P.RunFrom q w' q' ↔
          M₁.RunFrom (fun i ↦ q (Fin.castAdd M₂.stateWidth i)) w'
            (fun i ↦ q' (Fin.castAdd M₂.stateWidth i)) ∧
          M₂.RunFrom (fun j ↦ q (Fin.natAdd M₁.stateWidth j)) w'
            (fun j ↦ q' (Fin.natAdd M₁.stateWidth j)) := by
    induction w' with
    | nil =>
      intro q q'
      rw [runFrom_nil_iff (M := P), runFrom_nil_iff (M := M₁), runFrom_nil_iff (M := M₂)]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h₁, h₂⟩
        funext k
        have hk_lt : k.1 < M₁.stateWidth + M₂.stateWidth := k.isLt
        by_cases hk : k.1 < M₁.stateWidth
        · have hk_eq : k = Fin.castAdd M₂.stateWidth ⟨k.1, hk⟩ := rfl
          rw [hk_eq]
          exact congrFun h₁ ⟨k.1, hk⟩
        · have hk_eq : k = Fin.natAdd M₁.stateWidth ⟨k.1 - M₁.stateWidth, by omega⟩ := by
            ext; dsimp; omega
          rw [hk_eq]
          exact congrFun h₂ ⟨k.1 - M₁.stateWidth, by omega⟩
    | cons a w' ih =>
      intro q q'
      rw [runFrom_cons_iff (M := P), runFrom_cons_iff (M := M₁), runFrom_cons_iff (M := M₂)]
      constructor
      · rintro ⟨qm, ht, hrest⟩
        obtain ⟨ht₁, ht₂⟩ := (hsplit_trans q a qm).mp ht
        obtain ⟨hr₁, hr₂⟩ := (ih qm q').mp hrest
        exact ⟨⟨_, ht₁, hr₁⟩, ⟨_, ht₂, hr₂⟩⟩
      · rintro ⟨⟨qm₁, ht₁, hr₁⟩, ⟨qm₂, ht₂, hr₂⟩⟩
        let qm := Fin.append qm₁ qm₂
        have hqm₁ : (fun i ↦ qm (Fin.castAdd M₂.stateWidth i)) = qm₁ :=
          funext (Fin.append_left qm₁ qm₂)
        have hqm₂ : (fun j ↦ qm (Fin.natAdd M₁.stateWidth j)) = qm₂ :=
          funext (Fin.append_right qm₁ qm₂)
        exact ⟨qm, (hsplit_trans q a qm).mpr ⟨hqm₁.symm ▸ ht₁, hqm₂.symm ▸ ht₂⟩,
          (ih qm q').mpr ⟨hqm₁.symm ▸ hr₁, hqm₂.symm ▸ hr₂⟩⟩
  constructor
  · rintro ⟨q₀, qf, hi, hr, ha⟩
    obtain ⟨hi₁, hi₂⟩ := (hsplit_init q₀).mp hi
    obtain ⟨hr₁, hr₂⟩ := (hsplit_run w q₀ qf).mp hr
    obtain ⟨ha₁, ha₂⟩ := (hsplit_acc qf).mp ha
    exact ⟨⟨_, _, hi₁, hr₁, ha₁⟩, ⟨_, _, hi₂, hr₂, ha₂⟩⟩
  · rintro ⟨⟨q₀₁, qf₁, hi₁, hr₁, ha₁⟩, ⟨q₀₂, qf₂, hi₂, hr₂, ha₂⟩⟩
    let q₀ := Fin.append q₀₁ q₀₂
    let qf := Fin.append qf₁ qf₂
    have h₀₁ : (fun i ↦ q₀ (Fin.castAdd M₂.stateWidth i)) = q₀₁ :=
      funext (Fin.append_left q₀₁ q₀₂)
    have h₀₂ : (fun j ↦ q₀ (Fin.natAdd M₁.stateWidth j)) = q₀₂ :=
      funext (Fin.append_right q₀₁ q₀₂)
    have hf₁ : (fun i ↦ qf (Fin.castAdd M₂.stateWidth i)) = qf₁ :=
      funext (Fin.append_left qf₁ qf₂)
    have hf₂ : (fun j ↦ qf (Fin.natAdd M₁.stateWidth j)) = qf₂ :=
      funext (Fin.append_right qf₁ qf₂)
    exact ⟨q₀, qf,
      (hsplit_init q₀).mpr ⟨h₀₁.symm ▸ hi₁, h₀₂.symm ▸ hi₂⟩,
      (hsplit_run w q₀ qf).mpr ⟨h₀₁.symm ▸ hf₁.symm ▸ hr₁, h₀₂.symm ▸ hf₂.symm ▸ hr₂⟩,
      (hsplit_acc qf).mpr ⟨hf₁.symm ▸ ha₁, hf₂.symm ▸ ha₂⟩⟩

/-- Initial-state predicate for the tagged-disjoint union succinct NFA of `A₁` and `A₂`. -/
def unionInitPred (p : (SuccinctNFA × SuccinctNFA) × List Bool) : Bool :=
  let tag := p.2.headD false
  let payload := p.2.tail
  if tag then
    evalInitList p.1.2 (payload.take p.1.2.stateWidth) &&
      (payload.drop p.1.2.stateWidth).all (· == false)
  else
    evalInitList p.1.1 (payload.take p.1.1.stateWidth) &&
      (payload.drop p.1.1.stateWidth).all (· == false)

/-- Accepting-state predicate for the tagged-disjoint union succinct NFA of `A₁` and `A₂`. -/
def unionAcceptPred (p : (SuccinctNFA × SuccinctNFA) × List Bool) : Bool :=
  let tag := p.2.headD false
  let payload := p.2.tail
  if tag then
    evalAcceptList p.1.2 (payload.take p.1.2.stateWidth) &&
      (payload.drop p.1.2.stateWidth).all (· == false)
  else
    evalAcceptList p.1.1 (payload.take p.1.1.stateWidth) &&
      (payload.drop p.1.1.stateWidth).all (· == false)

/-- Transition predicate for the tagged-disjoint union succinct NFA of `A₁` and `A₂`. -/
def unionTransPred (p : (SuccinctNFA × SuccinctNFA) × List Bool) : Bool :=
  let sw := 1 + (p.1.1.stateWidth + p.1.2.stateWidth)
  let aw := p.1.1.symWidth
  let q := p.2.take sw
  let a := (p.2.drop sw).take aw
  let q' := p.2.drop (sw + aw)
  let tag := q.headD false
  let tag' := q'.headD false
  (tag == tag') &&
    if tag then
      evalTransLists p.1.2 (q.tail.take p.1.2.stateWidth) a (q'.tail.take p.1.2.stateWidth) &&
        (q.tail.drop p.1.2.stateWidth).all (· == false) &&
        (q'.tail.drop p.1.2.stateWidth).all (· == false)
    else
      evalTransLists p.1.1 (q.tail.take p.1.1.stateWidth) a (q'.tail.take p.1.1.stateWidth) &&
        (q.tail.drop p.1.1.stateWidth).all (· == false) &&
        (q'.tail.drop p.1.1.stateWidth).all (· == false)

theorem exists_union_circuits :
    ∃ (Ci Ca : (p : SuccinctNFA × SuccinctNFA) →
        Circuit signature (1 + (p.1.stateWidth + p.2.stateWidth)) 1)
      (Ct : (p : SuccinctNFA × SuccinctNFA) →
        Circuit signature
          ((1 + (p.1.stateWidth + p.2.stateWidth)) + p.1.symWidth +
            (1 + (p.1.stateWidth + p.2.stateWidth))) 1),
      ComputableInPolyTime (fun p ↦ (Ci p).code) (encPair encSuccinctNFA encSuccinctNFA) encCode ∧
      ComputableInPolyTime (fun p ↦ (Ca p).code) (encPair encSuccinctNFA encSuccinctNFA) encCode ∧
      ComputableInPolyTime (fun p ↦ (Ct p).code) (encPair encSuccinctNFA encSuccinctNFA) encCode ∧
      (∀ p x, (Ci p).eval interpretation x 0 = unionInitPred (p, List.ofFn x)) ∧
      (∀ p x, (Ca p).eval interpretation x 0 = unionAcceptPred (p, List.ofFn x)) ∧
      (∀ p x, (Ct p).eval interpretation x 0 = unionTransPred (p, List.ofFn x)) := by
  let encP := encPair encSuccinctNFA encSuccinctNFA
  let encIn := encPair encP encBits
  have hM₁ : ComputableInPolyTime (fun p : SuccinctNFA × SuccinctNFA ↦ p.1) encP encSuccinctNFA :=
    fst _ _
  have hM₂ : ComputableInPolyTime (fun p : SuccinctNFA × SuccinctNFA ↦ p.2) encP encSuccinctNFA :=
    snd _ _
  have hsw₁ := computableInPolyTime_stateWidth.comp hM₁
  have hsw₂ := computableInPolyTime_stateWidth.comp hM₂
  have haw₁ := computableInPolyTime_symWidth.comp hM₁
  have hsw := unary_add' (const 1) (unary_add' hsw₁ hsw₂)
  have htw := unary_add' (unary_add' hsw haw₁) hsw
  have hp1 : ComputableInPolyTime (fun q : (SuccinctNFA × SuccinctNFA) × List Bool ↦ q.1)
      encIn encP := fst _ _
  have hp2 : ComputableInPolyTime (fun q : (SuccinctNFA × SuccinctNFA) × List Bool ↦ q.2)
      encIn encBits := snd _ _
  have hM₁q := hM₁.comp hp1
  have hM₂q := hM₂.comp hp1
  have hsw₁q := hsw₁.comp hp1
  have hsw₂q := hsw₂.comp hp1
  have hswq := hsw.comp hp1
  have haw₁q := haw₁.comp hp1
  have hheadBits : ComputableInPolyTime (fun l : List Bool ↦ l.headD false) encBits encBool :=
    headD (encA := encBool) (encL := encBits) false
  have htailBits : ComputableInPolyTime (fun l : List Bool ↦ l.tail) encBits encBits :=
    tail (encA := encBool) (encL := encBits)
  have hpInit : ComputableInPolyTime unionInitPred encIn encBool := by
    unfold unionInitPred
    have htag := hheadBits.comp hp2
    have hpay := htailBits.comp hp2
    exact ite' htag
      (bool_and' (computableInPolyTime_evalInitList hM₂q (bitsTakeWithInput hpay hsw₂q))
        (computableInPolyTime_allFalse.comp (bitsDropWithInput hpay hsw₂q)))
      (bool_and' (computableInPolyTime_evalInitList hM₁q (bitsTakeWithInput hpay hsw₁q))
        (computableInPolyTime_allFalse.comp (bitsDropWithInput hpay hsw₁q)))
  have hpAcc : ComputableInPolyTime unionAcceptPred encIn encBool := by
    unfold unionAcceptPred
    have htag := hheadBits.comp hp2
    have hpay := htailBits.comp hp2
    exact ite' htag
      (bool_and' (computableInPolyTime_evalAcceptList hM₂q (bitsTakeWithInput hpay hsw₂q))
        (computableInPolyTime_allFalse.comp (bitsDropWithInput hpay hsw₂q)))
      (bool_and' (computableInPolyTime_evalAcceptList hM₁q (bitsTakeWithInput hpay hsw₁q))
        (computableInPolyTime_allFalse.comp (bitsDropWithInput hpay hsw₁q)))
  have hpTrans : ComputableInPolyTime unionTransPred encIn encBool := by
    unfold unionTransPred
    have hq := bitsTakeWithInput hp2 hswq
    have ha := bitsTakeWithInput (bitsDropWithInput hp2 hswq) haw₁q
    have hq' := bitsDropWithInput hp2 (unary_add' hswq haw₁q)
    have htag := hheadBits.comp hq
    have htag' := hheadBits.comp hq'
    have hqpay := htailBits.comp hq
    have hq'pay := htailBits.comp hq'
    have hbr₂ := bool_and'
      (bool_and'
        (computableInPolyTime_evalTransLists hM₂q (bitsTakeWithInput hqpay hsw₂q) ha
          (bitsTakeWithInput hq'pay hsw₂q))
        (computableInPolyTime_allFalse.comp (bitsDropWithInput hqpay hsw₂q)))
      (computableInPolyTime_allFalse.comp (bitsDropWithInput hq'pay hsw₂q))
    have hbr₁ := bool_and'
      (bool_and'
        (computableInPolyTime_evalTransLists hM₁q (bitsTakeWithInput hqpay hsw₁q) ha
          (bitsTakeWithInput hq'pay hsw₁q))
        (computableInPolyTime_allFalse.comp (bitsDropWithInput hqpay hsw₁q)))
      (computableInPolyTime_allFalse.comp (bitsDropWithInput hq'pay hsw₁q))
    exact bool_and' (htag.beq htag') (ite' htag hbr₂ hbr₁)
  obtain ⟨Ci, hCi_p, hCi_e⟩ := exists_paramCircuit hsw hpInit
  obtain ⟨Ca, hCa_p, hCa_e⟩ := exists_paramCircuit hsw hpAcc
  obtain ⟨Ct, hCt_p, hCt_e⟩ := exists_paramCircuit htw hpTrans
  exact ⟨Ci, Ca, Ct, hCi_p, hCa_p, hCt_p, hCi_e, hCa_e, hCt_e⟩

/-- Circuit triple underlying `union`, kept non-exposed to avoid unfolding `Classical.choose`. -/
noncomputable def unionCircuits (p : SuccinctNFA × SuccinctNFA) :
    Circuit signature (1 + (p.1.stateWidth + p.2.stateWidth)) 1 ×
    Circuit signature (1 + (p.1.stateWidth + p.2.stateWidth)) 1 ×
    Circuit signature
      ((1 + (p.1.stateWidth + p.2.stateWidth)) + p.1.symWidth +
        (1 + (p.1.stateWidth + p.2.stateWidth))) 1 :=
  (exists_union_circuits.choose p,
    exists_union_circuits.choose_spec.choose p,
    exists_union_circuits.choose_spec.choose_spec.choose p)

/-- **Tagged-sum construction (`union`) for `SuccinctNFA`s**: state width
`1 + (M₁.stateWidth + M₂.stateWidth)` and symbol width `M₁.symWidth`. -/
@[expose] noncomputable def union (p : SuccinctNFA × SuccinctNFA) : SuccinctNFA :=
  ⟨1 + (p.1.stateWidth + p.2.stateWidth), p.1.symWidth,
    (unionCircuits p).1, (unionCircuits p).2.1, (unionCircuits p).2.2⟩

@[simp] theorem stateWidth_union (M₁ M₂ : SuccinctNFA) :
    (union (M₁, M₂)).stateWidth = 1 + (M₁.stateWidth + M₂.stateWidth) := rfl

@[simp] theorem symWidth_union (M₁ M₂ : SuccinctNFA) :
    (union (M₁, M₂)).symWidth = M₁.symWidth := rfl

/-- `union` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_union :
    ComputableInPolyTime union (encPair encSuccinctNFA encSuccinctNFA) encSuccinctNFA := by
  have hspec := exists_union_circuits.choose_spec.choose_spec.choose_spec
  have hsw : ComputableInPolyTime
      (fun p : SuccinctNFA × SuccinctNFA ↦ 1 + (p.1.stateWidth + p.2.stateWidth))
      (encPair encSuccinctNFA encSuccinctNFA) encUnary :=
    unary_add' (const 1)
      (unary_add' (computableInPolyTime_stateWidth.comp (fst _ _))
        (computableInPolyTime_stateWidth.comp (snd _ _)))
  have haw : ComputableInPolyTime (fun p : SuccinctNFA × SuccinctNFA ↦ p.1.symWidth)
      (encPair encSuccinctNFA encSuccinctNFA) encUnary :=
    computableInPolyTime_symWidth.comp (fst _ _)
  exact computableInPolyTime_mk hsw haw hspec.1 hspec.2.1 hspec.2.2.1

/-- Correctness of `union`: when `M₁.symWidth = M₂.symWidth`, `union (M₁, M₂)` accepts `w` iff
`M₁` accepts `w` or `M₂` accepts `w`. -/
theorem acceptsWord_union_iff (M₁ M₂ : SuccinctNFA) (hsym : M₁.symWidth = M₂.symWidth)
    (w : List (BitString M₁.symWidth)) :
    (union (M₁, M₂)).AcceptsWord w ↔ M₁.AcceptsWord w ∨ M₂.AcceptsWord (hsym ▸ w) := by
  obtain ⟨hCi_eval, hCa_eval, hCt_eval⟩ :=
    exists_union_circuits.choose_spec.choose_spec.choose_spec.2.2.2
  rcases M₁ with ⟨sw₁, aw₁, i₁, a₁, t₁⟩
  rcases M₂ with ⟨sw₂, aw₂, i₂, a₂, t₂⟩
  dsimp only at hsym
  subst hsym
  let M₁ : SuccinctNFA := ⟨sw₁, aw₁, i₁, a₁, t₁⟩
  let M₂ : SuccinctNFA := ⟨sw₂, aw₁, i₂, a₂, t₂⟩
  let embed₁ (q : BitString M₁.stateWidth) :
      BitString (1 + (M₁.stateWidth + M₂.stateWidth)) :=
    Fin.append (fun _ : Fin 1 ↦ false) (Fin.append q (fun _ : Fin M₂.stateWidth ↦ false))
  let embed₂ (q : BitString M₂.stateWidth) :
      BitString (1 + (M₁.stateWidth + M₂.stateWidth)) :=
    Fin.append (fun _ : Fin 1 ↦ true)
      (Fin.append q (fun _ : Fin M₁.stateWidth ↦ false) ∘ finCongr (Nat.add_comm _ _))
  have hofFn_embed₁ (q : BitString M₁.stateWidth) :
      List.ofFn (embed₁ q) = false :: (List.ofFn q ++ List.replicate M₂.stateWidth false) := by
    apply List.ext_getElem (by simp [embed₁])
    intro i h₁ h₂
    rcases i with _ | i
    · simp [embed₁]
    · simp only [List.length_ofFn] at h₁
      have hi : i < M₁.stateWidth + M₂.stateWidth := by dsimp only [M₁, M₂] at h₁ ⊢; omega
      simp only [List.getElem_ofFn, embed₁]
      have hidx : (⟨i + 1, h₁⟩ : Fin (1 + (M₁.stateWidth + M₂.stateWidth))) =
          Fin.natAdd 1 ⟨i, hi⟩ := by ext; dsimp; omega
      rw [hidx, Fin.append_right, List.getElem_cons_succ]
      by_cases hi1 : i < M₁.stateWidth
      · have hf1 : (⟨i, hi⟩ : Fin (M₁.stateWidth + M₂.stateWidth)) =
            Fin.castAdd M₂.stateWidth ⟨i, hi1⟩ := rfl
        rw [hf1, Fin.append_left q _ ⟨i, hi1⟩, List.getElem_append_left (by simp [hi1]),
          List.getElem_ofFn]
      · have hf1 : (⟨i, hi⟩ : Fin (M₁.stateWidth + M₂.stateWidth)) =
            Fin.natAdd M₁.stateWidth ⟨i - M₁.stateWidth, by omega⟩ := by ext; dsimp; omega
        rw [hf1, Fin.append_right q _ ⟨i - M₁.stateWidth, by omega⟩,
          List.getElem_append_right (by simp; omega)]
        simp
  have hofFn_embed₂ (q : BitString M₂.stateWidth) :
      List.ofFn (embed₂ q) = true :: (List.ofFn q ++ List.replicate M₁.stateWidth false) := by
    apply List.ext_getElem (by simp [embed₂]; omega)
    intro i h₁ h₂
    rcases i with _ | i
    · simp [embed₂]
    · simp only [List.length_ofFn] at h₁
      have hi : i < M₁.stateWidth + M₂.stateWidth := by dsimp only [M₁, M₂] at h₁ ⊢; omega
      have hi' : i < M₂.stateWidth + M₁.stateWidth := by omega
      simp only [List.getElem_ofFn, embed₂]
      have hidx : (⟨i + 1, h₁⟩ : Fin (1 + (M₁.stateWidth + M₂.stateWidth))) =
          Fin.natAdd 1 ⟨i, hi⟩ := by ext; dsimp; omega
      rw [hidx, Fin.append_right, List.getElem_cons_succ, Function.comp_apply]
      have hcongr : finCongr (Nat.add_comm M₁.stateWidth M₂.stateWidth) ⟨i, hi⟩ = ⟨i, hi'⟩ := rfl
      rw [hcongr]
      by_cases hi2 : i < M₂.stateWidth
      · have hf2 : (⟨i, hi'⟩ : Fin (M₂.stateWidth + M₁.stateWidth)) =
            Fin.castAdd M₁.stateWidth ⟨i, hi2⟩ := rfl
        rw [hf2, Fin.append_left q _ ⟨i, hi2⟩, List.getElem_append_left (by simp [hi2]),
          List.getElem_ofFn]
      · have hf2 : (⟨i, hi'⟩ : Fin (M₂.stateWidth + M₁.stateWidth)) =
            Fin.natAdd M₂.stateWidth ⟨i - M₂.stateWidth, by omega⟩ := by ext; dsimp; omega
        rw [hf2, Fin.append_right q _ ⟨i - M₂.stateWidth, by omega⟩,
          List.getElem_append_right (by simp; omega)]
        simp
  let U : SuccinctNFA :=
    ⟨1 + (M₁.stateWidth + M₂.stateWidth), M₁.symWidth,
      (unionCircuits (M₁, M₂)).1, (unionCircuits (M₁, M₂)).2.1, (unionCircuits (M₁, M₂)).2.2⟩
  have hz0 : 0 < U.stateWidth := by dsimp [U]; omega
  have hhead_ofFn (q : BitString U.stateWidth) : (List.ofFn q).headD false = q ⟨0, hz0⟩ := by
    have h0 : 0 < (List.ofFn q).length := by simp [U]
    simp only [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem h0,
      Option.getD_some]
    exact List.getElem_ofFn h0
  change U.AcceptsWord w ↔ M₁.AcceptsWord w ∨ M₂.AcceptsWord w
  constructor
  · -- Soundness of `union (M₁, M₂)`.
    rintro ⟨q₀, qf, hi, hr, ha⟩
    have htag_inv : ∀ {u : List (BitString M₁.symWidth)}
        {q q' : BitString U.stateWidth},
        U.RunFrom q u q' →
          q' ⟨0, hz0⟩ = q ⟨0, hz0⟩ ∧
          (if q ⟨0, hz0⟩ then
            M₂.RunFrom (BitString.ofList M₂.stateWidth (List.ofFn q).tail) u
              (BitString.ofList M₂.stateWidth (List.ofFn q').tail)
          else
            M₁.RunFrom (BitString.ofList M₁.stateWidth (List.ofFn q).tail) u
              (BitString.ofList M₁.stateWidth (List.ofFn q').tail)) := by
      intro u
      induction u with
      | nil =>
        intro q_a q_c hrun
        rw [runFrom_nil_iff (M := U)] at hrun
        subst hrun
        refine ⟨rfl, ?_⟩
        split_ifs <;> exact .nil _
      | cons sym w_rest ih =>
        intro q_a q_c hrun
        obtain ⟨q_b, ht, hrest⟩ := (runFrom_cons_iff (M := U)).mp hrun
        dsimp only [HasTrans, U, unionCircuits] at ht
        rw [hCt_eval (M₁, M₂) (packTransInput q_a sym q_b)] at ht
        simp only [unionTransPred, ofFn_packTransInput] at ht
        let sw := 1 + (M₁.stateWidth + M₂.stateWidth)
        have hqa : (List.ofFn q_a ++ List.ofFn sym ++ List.ofFn q_b).take sw = List.ofFn q_a := by
          rw [List.append_assoc, List.take_left' (by simp [sw, U])]
        have hsym_eq :
            ((List.ofFn q_a ++ List.ofFn sym ++ List.ofFn q_b).drop sw).take M₁.symWidth =
              List.ofFn sym := by
          rw [List.append_assoc, List.drop_left' (by simp [sw, U]), List.take_left' (by simp)]
        have hqb : (List.ofFn q_a ++ List.ofFn sym ++ List.ofFn q_b).drop (sw + M₁.symWidth) =
            List.ofFn q_b := by
          rw [List.drop_left' (by simp [sw, U])]
        rw [hqa, hsym_eq, hqb, Bool.and_eq_true, beq_iff_eq] at ht
        obtain ⟨htag_eq, hstep_br⟩ := ht
        rw [hhead_ofFn q_a, hhead_ofFn q_b] at htag_eq
        rw [hhead_ofFn q_a] at hstep_br
        obtain ⟨htag_bc, hrun_bc⟩ := ih hrest
        refine ⟨htag_bc.trans htag_eq.symm, ?_⟩
        rw [← htag_eq] at hrun_bc
        cases hqa0 : q_a ⟨0, hz0⟩
        · simp only [hqa0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hstep_br hrun_bc ⊢
          have htr1 : M₁.HasTrans (BitString.ofList M₁.stateWidth (List.ofFn q_a).tail) sym
              (BitString.ofList M₁.stateWidth (List.ofFn q_b).tail) := by
            have hta : M₁.stateWidth ≤ (List.ofFn q_a).tail.length := by simp [U]
            have htb : M₁.stateWidth ≤ (List.ofFn q_b).tail.length := by simp [U]
            have hpack :
                BitString.ofList (M₁.stateWidth + M₁.symWidth + M₁.stateWidth)
                  (((List.ofFn q_a).tail.take M₁.stateWidth).take M₁.stateWidth ++
                    (List.ofFn sym).take M₁.symWidth ++
                    ((List.ofFn q_b).tail.take M₁.stateWidth).take M₁.stateWidth) =
                packTransInput (BitString.ofList M₁.stateWidth (List.ofFn q_a).tail) sym
                  (BitString.ofList M₁.stateWidth (List.ofFn q_b).tail) := by
              rw [← bitString_ofList_ofFn (packTransInput _ _ _), ofFn_packTransInput,
                BitString.ofFn_ofList_eq_take, List.take_append_of_le_length hta,
                BitString.ofFn_ofList_eq_take, List.take_append_of_le_length htb,
                List.take_take, min_self, List.take_take, min_self,
                List.take_of_length_le (Nat.le_of_eq List.length_ofFn)]
            have hev := hstep_br.1.1
            unfold evalTransLists at hev
            rw [hpack] at hev
            exact hev
          exact .cons htr1 hrun_bc
        · simp only [hqa0, ↓reduceIte, Bool.and_eq_true] at hstep_br hrun_bc ⊢
          have htr2 : M₂.HasTrans (BitString.ofList M₂.stateWidth (List.ofFn q_a).tail) sym
              (BitString.ofList M₂.stateWidth (List.ofFn q_b).tail) := by
            have hta : M₂.stateWidth ≤ (List.ofFn q_a).tail.length := by simp [U]
            have htb : M₂.stateWidth ≤ (List.ofFn q_b).tail.length := by simp [U]
            have hpack :
                BitString.ofList (M₂.stateWidth + M₂.symWidth + M₂.stateWidth)
                  (((List.ofFn q_a).tail.take M₂.stateWidth).take M₂.stateWidth ++
                    (List.ofFn sym).take M₂.symWidth ++
                    ((List.ofFn q_b).tail.take M₂.stateWidth).take M₂.stateWidth) =
                packTransInput (BitString.ofList M₂.stateWidth (List.ofFn q_a).tail) sym
                  (BitString.ofList M₂.stateWidth (List.ofFn q_b).tail) := by
              rw [← bitString_ofList_ofFn (packTransInput _ _ _), ofFn_packTransInput,
                BitString.ofFn_ofList_eq_take, List.take_append_of_le_length hta,
                BitString.ofFn_ofList_eq_take, List.take_append_of_le_length htb,
                List.take_take, min_self, List.take_take, min_self,
                List.take_of_length_le (by simp [M₁, M₂] : (List.ofFn sym).length ≤ M₂.symWidth)]
            have hev := hstep_br.1.1
            unfold evalTransLists at hev
            rw [hpack] at hev
            exact hev
          exact .cons htr2 hrun_bc
    obtain ⟨htag_f, hrun_sub⟩ := htag_inv hr
    dsimp only [IsInitial, U, unionCircuits] at hi
    rw [hCi_eval (M₁, M₂) q₀] at hi
    dsimp only [IsAccepting, U, unionCircuits] at ha
    rw [hCa_eval (M₁, M₂) qf] at ha
    simp only [unionInitPred, hhead_ofFn q₀] at hi
    simp only [unionAcceptPred, hhead_ofFn qf, htag_f] at ha
    cases hq0 : q₀ ⟨0, hz0⟩
    · simp only [hq0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, evalInitList,
        evalAcceptList] at hi ha hrun_sub
      have htake0 : BitString.ofList M₁.stateWidth ((List.ofFn q₀).tail.take M₁.stateWidth) =
          BitString.ofList M₁.stateWidth (List.ofFn q₀).tail := by
        funext i; simp [BitString.ofList, i.isLt]
      have htakef : BitString.ofList M₁.stateWidth ((List.ofFn qf).tail.take M₁.stateWidth) =
          BitString.ofList M₁.stateWidth (List.ofFn qf).tail := by
        funext i; simp [BitString.ofList, i.isLt]
      rw [htake0] at hi; rw [htakef] at ha
      exact Or.inl ⟨_, _, hi.1, hrun_sub, ha.1⟩
    · simp only [hq0, ↓reduceIte, Bool.and_eq_true, evalInitList,
        evalAcceptList] at hi ha hrun_sub
      have htake0 : BitString.ofList M₂.stateWidth ((List.ofFn q₀).tail.take M₂.stateWidth) =
          BitString.ofList M₂.stateWidth (List.ofFn q₀).tail := by
        funext i; simp [BitString.ofList, i.isLt]
      have htakef : BitString.ofList M₂.stateWidth ((List.ofFn qf).tail.take M₂.stateWidth) =
          BitString.ofList M₂.stateWidth (List.ofFn qf).tail := by
        funext i; simp [BitString.ofList, i.isLt]
      rw [htake0] at hi; rw [htakef] at ha
      exact Or.inr ⟨_, _, hi.1, hrun_sub, ha.1⟩
  · -- Completeness of `union (M₁, M₂)`.
    rintro (⟨q₀, qf, hi, hr, ha⟩ | ⟨q₀, qf, hi, hr, ha⟩)
    · have hrun_emb : ∀ {u : List (BitString M₁.symWidth)} {q q' : BitString M₁.stateWidth},
          M₁.RunFrom q u q' → U.RunFrom (embed₁ q) u (embed₁ q') := by
        intro u q q' hrun
        induction hrun with
        | nil _ => exact .nil _
        | cons ht _ ih =>
          rename_i qa qb qc sym _ _
          refine .cons ?_ ih
          dsimp only [HasTrans, U, unionCircuits]
          rw [hCt_eval (M₁, M₂) (packTransInput (embed₁ qa) sym (embed₁ qb))]
          simp only [unionTransPred, ofFn_packTransInput, hofFn_embed₁]
          let sw := 1 + (M₁.stateWidth + M₂.stateWidth)
          have hqa : ((false :: (List.ofFn qa ++ List.replicate M₂.stateWidth false)) ++
              List.ofFn sym ++
              (false :: (List.ofFn qb ++ List.replicate M₂.stateWidth false))).take sw =
              false :: (List.ofFn qa ++ List.replicate M₂.stateWidth false) := by
            rw [List.append_assoc, List.take_left' (by simp [sw]; omega)]
          have hsym_eq : (((false :: (List.ofFn qa ++ List.replicate M₂.stateWidth false)) ++
              List.ofFn sym ++
              (false :: (List.ofFn qb ++ List.replicate M₂.stateWidth false))).drop sw).take
                M₁.symWidth = List.ofFn sym := by
            rw [List.append_assoc, List.drop_left' (by simp [sw]; omega), List.take_left' (by simp)]
          have hqb : ((false :: (List.ofFn qa ++ List.replicate M₂.stateWidth false)) ++
              List.ofFn sym ++
              (false :: (List.ofFn qb ++ List.replicate M₂.stateWidth false))).drop
                (sw + M₁.symWidth) =
              false :: (List.ofFn qb ++ List.replicate M₂.stateWidth false) := by
            rw [List.drop_left' (by simp [sw]; omega)]
          rw [hqa, hsym_eq, hqb]
          simp only [List.headD_cons, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, List.take_left' (by simp : (List.ofFn qa).length = M₁.stateWidth),
            List.take_left' (by simp : (List.ofFn qb).length = M₁.stateWidth),
            List.drop_left' (by simp : (List.ofFn qa).length = M₁.stateWidth),
            List.drop_left' (by simp : (List.ofFn qb).length = M₁.stateWidth),
            List.all_replicate, ite_self, Bool.and_true, Bool.true_and]
          rw [evalTransLists_ofFn M₁ qa sym qb]
          exact ht
      refine ⟨embed₁ q₀, embed₁ qf, ?_, hrun_emb hr, ?_⟩
      · dsimp only [IsInitial, U, unionCircuits]
        rw [hCi_eval (M₁, M₂) (embed₁ q₀)]
        simp only [unionInitPred, hofFn_embed₁, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, List.take_left' (by simp : (List.ofFn q₀).length = M₁.stateWidth),
          List.drop_left' (by simp : (List.ofFn q₀).length = M₁.stateWidth),
          List.all_replicate, beq_self_eq_true, ite_self, Bool.and_true]
        rw [evalInitList_ofFn M₁ q₀]
        exact hi
      · dsimp only [IsAccepting, U, unionCircuits]
        rw [hCa_eval (M₁, M₂) (embed₁ qf)]
        simp only [unionAcceptPred, hofFn_embed₁, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, List.take_left' (by simp : (List.ofFn qf).length = M₁.stateWidth),
          List.drop_left' (by simp : (List.ofFn qf).length = M₁.stateWidth),
          List.all_replicate, beq_self_eq_true, ite_self, Bool.and_true]
        rw [evalAcceptList_ofFn M₁ qf]
        exact ha
    · have hrun_emb : ∀ {u : List (BitString M₁.symWidth)} {q q' : BitString M₂.stateWidth},
          M₂.RunFrom q u q' → U.RunFrom (embed₂ q) u (embed₂ q') := by
        intro u q q' hrun
        induction hrun with
        | nil _ => exact .nil _
        | cons ht _ ih =>
          rename_i qa qb qc sym _ _
          refine .cons ?_ ih
          dsimp only [HasTrans, U, unionCircuits]
          rw [hCt_eval (M₁, M₂) (packTransInput (embed₂ qa) sym (embed₂ qb))]
          simp only [unionTransPred, ofFn_packTransInput, hofFn_embed₂]
          let sw := 1 + (M₁.stateWidth + M₂.stateWidth)
          have hqa : ((true :: (List.ofFn qa ++ List.replicate M₁.stateWidth false)) ++
              List.ofFn sym ++
              (true :: (List.ofFn qb ++ List.replicate M₁.stateWidth false))).take sw =
              true :: (List.ofFn qa ++ List.replicate M₁.stateWidth false) := by
            rw [List.append_assoc, List.take_left' (by simp [sw]; omega)]
          have hsym_eq : (((true :: (List.ofFn qa ++ List.replicate M₁.stateWidth false)) ++
              List.ofFn sym ++
              (true :: (List.ofFn qb ++ List.replicate M₁.stateWidth false))).drop sw).take
                M₁.symWidth = List.ofFn sym := by
            rw [List.append_assoc, List.drop_left' (by simp [sw]; omega),
              List.take_left' (by simp [M₁, M₂])]
          have hqb : ((true :: (List.ofFn qa ++ List.replicate M₁.stateWidth false)) ++
              List.ofFn sym ++
              (true :: (List.ofFn qb ++ List.replicate M₁.stateWidth false))).drop
                (sw + M₁.symWidth) =
              true :: (List.ofFn qb ++ List.replicate M₁.stateWidth false) := by
            rw [List.drop_left' (by simp [sw, M₁, M₂]; omega)]
          rw [hqa, hsym_eq, hqb]
          simp only [List.headD_cons, beq_self_eq_true, ↓reduceIte,
            List.tail_cons, List.take_left' (by simp : (List.ofFn qa).length = M₂.stateWidth),
            List.take_left' (by simp : (List.ofFn qb).length = M₂.stateWidth),
            List.drop_left' (by simp : (List.ofFn qa).length = M₂.stateWidth),
            List.drop_left' (by simp : (List.ofFn qb).length = M₂.stateWidth),
            List.all_replicate, ite_self, Bool.and_true, Bool.true_and]
          rw [evalTransLists_ofFn M₂ qa sym qb]
          exact ht
      refine ⟨embed₂ q₀, embed₂ qf, ?_, hrun_emb hr, ?_⟩
      · dsimp only [IsInitial, U, unionCircuits]
        rw [hCi_eval (M₁, M₂) (embed₂ q₀)]
        simp only [unionInitPred, hofFn_embed₂, List.headD_cons, ↓reduceIte, List.tail_cons,
          List.take_left' (by simp : (List.ofFn q₀).length = M₂.stateWidth),
          List.drop_left' (by simp : (List.ofFn q₀).length = M₂.stateWidth),
          List.all_replicate, beq_self_eq_true, ite_self, Bool.and_true]
        rw [evalInitList_ofFn M₂ q₀]
        exact hi
      · dsimp only [IsAccepting, U, unionCircuits]
        rw [hCa_eval (M₁, M₂) (embed₂ qf)]
        simp only [unionAcceptPred, hofFn_embed₂, List.headD_cons, ↓reduceIte, List.tail_cons,
          List.take_left' (by simp : (List.ofFn qf).length = M₂.stateWidth),
          List.drop_left' (by simp : (List.ofFn qf).length = M₂.stateWidth),
          List.all_replicate, beq_self_eq_true, ite_self, Bool.and_true]
        rw [evalAcceptList_ofFn M₂ qf]
        exact ha

-- Non-vacuity witness: concrete 1-state, 1-bit-symbol `SuccinctNFA` in `SuccinctNFANonempty`.
private def trivialCircuit1 : Circuit signature 1 1 :=
  (Circuit.ofCode 1 1 ([(Op.const true, ([] : List ℕ))], [1])).get (by decide)

private def trivialCircuit3 : Circuit signature 3 1 :=
  (Circuit.ofCode 3 1 ([(Op.const true, ([] : List ℕ))], [3])).get (by decide)

example : (⟨1, 1, trivialCircuit1, trivialCircuit1, trivialCircuit3⟩ : SuccinctNFA) ∈
    SuccinctNFANonempty := by
  have hcode : trivialCircuit1.code = ([(Op.const true, ([] : List ℕ))], [1]) :=
    Circuit.code_of_ofCode_eq_some (Option.some_get _).symm
  have hout : (trivialCircuit1.outputs 0).toNat = 1 := by
    simpa [Circuit.code] using congrArg (fun c ↦ c.2.headD 0) hcode
  have hev : trivialCircuit1.eval interpretation (fun _ ↦ false) 0 = true := by
    rw [Circuit.eval_eq_evalOutput, hout, hcode]
    rfl
  exact ⟨[], fun _ ↦ false, fun _ ↦ false, hev, .nil _, hev⟩

end SuccinctNFA

end CslibFrontier
