/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init

public import CslibFrontier.Computability.Automata.SuccinctNFA
public import CslibFrontier.Algorithms.Reachability.Savitch
public import CslibFrontier.Computability.Complexity.Classes.Space

import CslibFrontier.Computability.Complexity.Problems.SPACETM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `PSPACE`-Completeness of Succinctly Represented NFA Non-Emptiness

This module proves that the non-emptiness problem `SuccinctNFANonempty` for succinctly represented
nondeterministic finite automata (`CslibFrontier.SuccinctNFA`) is `PSPACE`-complete under
polynomial-time many-one reductions under standard Lean axioms.

* **Membership in `PSPACE` (`mem_PSPACE`)**: Any accepting run can be shortened by pigeonhole loop
  removal to at most `2 ^ stateWidth` transitions. Decomposing each transition `(q, a, q')` into
  `symWidth` single-bit guessing micro-steps followed by one circuit evaluation step yields a
  configuration graph of vertex bit-width `2 + stateWidth + 2 * symWidth` and diameter at most
  `2 ^ (stateWidth + symWidth + 3)` whose edge predicate runs in deterministic polynomial time,
  even when the alphabet `BitString symWidth` has exponential size `2 ^ symWidth`. Savitch's
  midpoint reachability algorithm (`Cslib.Reachability.savitch`) decides non-emptiness in
  polynomial space.
* **`PSPACE`-hardness (`pspaceHard`)**: Space-bounded Turing machine acceptance (`SPACETM`) reduces
  in polynomial time to `SuccinctNFANonempty` by encoding padded visited-space universal simulation
  loop states into fixed-width NFA states over a 1-letter alphabet and compiling the initial,
  transition, and halting-acceptance checks via `SuccinctNFA.exists_paramCircuit`.

## Main definitions

* `CslibFrontier.SuccinctNFA.savitchWidth`, `CslibFrontier.SuccinctNFA.savitchDepth`,
  `CslibFrontier.SuccinctNFA.startVertex`, `CslibFrontier.SuccinctNFA.acceptVertex`,
    `CslibFrontier.SuccinctNFA.savitchEdge`: the stepwise bit-guessing Savitch graph of a
  `SuccinctNFA`.

## Main results

* `CslibFrontier.SuccinctNFA.mem_nonempty_iff_savitch`: exact equivalence between
  `SuccinctNFANonempty`
  and bounded Savitch reachability.
* `CslibFrontier.SuccinctNFA.mem_PSPACE`: `SuccinctNFANonempty ∈ PSPACE encSuccinctNFA`.
* `CslibFrontier.SuccinctNFA.pspaceHard`: `PSPACEHard encSuccinctNFA SuccinctNFANonempty`.
* `CslibFrontier.SuccinctNFA.pspaceComplete`: `PSPACEComplete encSuccinctNFA SuccinctNFANonempty`.
-/

public section

namespace CslibFrontier

namespace SuccinctNFA

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM ComputableInPolyTime

/-! ### Stepwise bit-guessing Savitch graph and `PSPACE` membership -/

/-- Vertex bit-width in the stepwise symbol-guessing Savitch graph of `M`:
`2` tag bits (`00` = start, `10` = active `(q, a_prefix, pos)`, `01` = target), `stateWidth` bits
for `q`, `symWidth` bits for the partial symbol `a`, and `symWidth` unary bits (`1^pos 0^(aw-pos)`)
for `pos ∈ {0, ..., symWidth}`. -/
@[expose] def savitchWidth (M : SuccinctNFA) : ℕ :=
  2 + M.stateWidth + 2 * M.symWidth

/-- Depth bound `2 ^ savitchDepth M` on shortest walks in the Savitch graph. -/
@[expose] def savitchDepth (M : SuccinctNFA) : ℕ :=
  M.stateWidth + M.symWidth + 3

/-- Virtual start vertex `[false, false] ++ 0^(stateWidth + 2 * symWidth)`. -/
@[expose] def startVertex (M : SuccinctNFA) : List Bool :=
  List.replicate (savitchWidth M) false

/-- Virtual accepting target vertex `[false, true] ++ 0^(stateWidth + 2 * symWidth)`. -/
@[expose] def acceptVertex (M : SuccinctNFA) : List Bool :=
  false :: true :: List.replicate (M.stateWidth + 2 * M.symWidth) false

/-- Encode an active micro-state `(q, aBits, pos)` as a vertex of width `savitchWidth M`. -/
@[expose] def activeVertex (M : SuccinctNFA) (q aBits : List Bool) (pos : ℕ) : List Bool :=
  true :: false ::
    (q ++ aBits ++ (List.replicate pos true ++ List.replicate (M.symWidth - pos) false))

/-- Polynomial-time edge predicate for the Savitch reachability graph of `M`. -/
@[expose] def savitchEdge (M : SuccinctNFA) (u v : List Bool) : Bool :=
  let sw := M.stateWidth
  let aw := M.symWidth
  let W := savitchWidth M
  decide (u.length = W) && decide (v.length = W) &&
    let uTag0 := u.getD 0 false
    let uTag1 := u.getD 1 false
    let vTag0 := v.getD 0 false
    let vTag1 := v.getD 1 false
    let uRest := u.drop 2
    let vRest := v.drop 2
    let uQ := uRest.take sw
    let vQ := vRest.take sw
    let uA := (uRest.drop sw).take aw
    let vA := (vRest.drop sw).take aw
    let uPosField := uRest.drop (sw + aw)
    let vPosField := vRest.drop (sw + aw)
    let uPos := uPosField.count true
    if !uTag0 && !uTag1 then
      (u == startVertex M) && vTag0 && !vTag1 &&
        (vA == List.replicate aw false) &&
        (vPosField == List.replicate aw false) &&
        evalInitList M vQ
    else if uTag0 && !uTag1 then
      decide (uPos ≤ aw) &&
      (uPosField == List.replicate uPos true ++ List.replicate (aw - uPos) false) &&
      if !vTag0 && vTag1 then
        decide (uPos = 0) && (uA == List.replicate aw false) &&
          (v == acceptVertex M) && evalAcceptList M uQ
      else if vTag0 && !vTag1 then
        if uPos < aw then
          (vQ == uQ) &&
          (vPosField ==
            List.replicate (uPos + 1) true ++ List.replicate (aw - (uPos + 1)) false) &&
          (vA.take uPos == uA.take uPos) &&
          (vA.drop (uPos + 1) == List.replicate (aw - (uPos + 1)) false)
        else
          (vA == List.replicate aw false) &&
          (vPosField == List.replicate aw false) &&
          evalTransLists M uQ uA vQ
      else false
    else false

@[fun_prop]
theorem computableInPolyTime_savitchWidth :
    ComputableInPolyTime savitchWidth encSuccinctNFA encUnary :=
  unary_add' (unary_add' (const 2) computableInPolyTime_stateWidth)
    (unary_mul' (const 2) computableInPolyTime_symWidth)

@[fun_prop]
theorem computableInPolyTime_savitchDepth :
    ComputableInPolyTime savitchDepth encSuccinctNFA encUnary :=
  unary_add' (unary_add' computableInPolyTime_stateWidth computableInPolyTime_symWidth) (const 3)

@[fun_prop]
theorem computableInPolyTime_startVertex :
    ComputableInPolyTime startVertex encSuccinctNFA encBits :=
  (bitsReplicate false).comp computableInPolyTime_savitchWidth

@[fun_prop]
theorem computableInPolyTime_acceptVertex :
    ComputableInPolyTime acceptVertex encSuccinctNFA encBits := by
  have htail_len : ComputableInPolyTime (fun M : SuccinctNFA ↦ M.stateWidth + 2 * M.symWidth)
      encSuccinctNFA encUnary :=
    unary_add' computableInPolyTime_stateWidth (unary_mul' (const 2) computableInPolyTime_symWidth)
  exact bitsCons (const false) (bitsCons (const true) ((bitsReplicate false).comp htail_len))

private lemma computableInPolyTime_savitchEdge :
    ComputableInPolyTime (fun p : SuccinctNFA × List Bool × List Bool ↦
      savitchEdge p.1 p.2.1 p.2.2) (Reachability.encEdgeArgs encSuccinctNFA) encBool := by
  unfold savitchEdge
  have hM : ComputableInPolyTime (fun p : SuccinctNFA × List Bool × List Bool ↦ p.1)
      (Reachability.encEdgeArgs encSuccinctNFA) encSuccinctNFA := fst _ _
  have hu : ComputableInPolyTime (fun p : SuccinctNFA × List Bool × List Bool ↦ p.2.1)
      (Reachability.encEdgeArgs encSuccinctNFA) encBits := (snd _ _).fst'
  have hv : ComputableInPolyTime (fun p : SuccinctNFA × List Bool × List Bool ↦ p.2.2)
      (Reachability.encEdgeArgs encSuccinctNFA) encBits := (snd _ _).snd'
  have hgetBit (idx : ℕ) {l : SuccinctNFA × List Bool × List Bool → List Bool}
      (hl : ComputableInPolyTime l (Reachability.encEdgeArgs encSuccinctNFA) encBits) :
      ComputableInPolyTime (fun p ↦ (l p).getD idx false)
        (Reachability.encEdgeArgs encSuccinctNFA) encBool :=
    bitsGetDWithInput hl (const idx) false
  have hu0 := hgetBit 0 hu
  have hu1 := hgetBit 1 hu
  have hv0 := hgetBit 0 hv
  have hv1 := hgetBit 1 hv
  have hsw := computableInPolyTime_stateWidth.comp hM
  have haw := computableInPolyTime_symWidth.comp hM
  have hW := computableInPolyTime_savitchWidth.comp hM
  have huRest := bitsDropWithInput hu (const 2)
  have hvRest := bitsDropWithInput hv (const 2)
  have huQ := bitsTakeWithInput huRest hsw
  have hvQ := bitsTakeWithInput hvRest hsw
  have huA := bitsTakeWithInput (bitsDropWithInput huRest hsw) haw
  have hvA := bitsTakeWithInput (bitsDropWithInput hvRest hsw) haw
  have huPosF := bitsDropWithInput huRest (unary_add' hsw haw)
  have hvPosF := bitsDropWithInput hvRest (unary_add' hsw haw)
  have huPos : ComputableInPolyTime
      (fun p : SuccinctNFA × List Bool × List Bool ↦
        (((p.2.1.drop 2).drop (p.1.stateWidth + p.1.symWidth)).count true))
      (Reachability.encEdgeArgs encSuccinctNFA) encUnary :=
    bitsCountWithInput huPosF (const true)
  have hzeroAw := (bitsReplicate false).comp haw
  have hrepTrue (cnt : SuccinctNFA × List Bool × List Bool → ℕ)
      (hcnt : ComputableInPolyTime cnt (Reachability.encEdgeArgs encSuccinctNFA) encUnary) :=
    (bitsReplicate true).comp hcnt
  have hrepFalse (cnt : SuccinctNFA × List Bool × List Bool → ℕ)
      (hcnt : ComputableInPolyTime cnt (Reachability.encEdgeArgs encSuccinctNFA) encUnary) :=
    (bitsReplicate false).comp hcnt
  have hlenCheck := bool_and' (decide_eq' (length_bits.comp hu) hW)
    (decide_eq' (length_bits.comp hv) hW)
  have hbrStart :=
    bool_and'
      (bool_and'
        (bool_and'
          (bool_and'
            (bool_and' (hu.beq (computableInPolyTime_startVertex.comp hM)) hv0)
            (bool_not.comp hv1))
          (hvA.beq hzeroAw))
        (hvPosF.beq hzeroAw))
      (computableInPolyTime_evalInitList hM hvQ)
  have hbrAcc :=
    bool_and'
      (bool_and'
        (bool_and' (decide_eq' huPos (const 0)) (huA.beq hzeroAw))
        (hv.beq (computableInPolyTime_acceptVertex.comp hM)))
      (computableInPolyTime_evalAcceptList hM huQ)
  have huPos1 := unary_add' huPos (const 1)
  have hbrMicro :=
    bool_and'
      (bool_and'
        (bool_and' (hvQ.beq huQ)
          (hvPosF.beq (bitsAppend (hrepTrue _ huPos1) (hrepFalse _ (unary_sub' haw huPos1)))))
        ((bitsTakeWithInput hvA huPos).beq (bitsTakeWithInput huA huPos)))
      ((bitsDropWithInput hvA huPos1).beq (hrepFalse _ (unary_sub' haw huPos1)))
  have hbrFire :=
    bool_and' (bool_and' (hvA.beq hzeroAw) (hvPosF.beq hzeroAw))
      (computableInPolyTime_evalTransLists hM huQ huA hvQ)
  have hbrActInner :=
    ite' (bool_and' (bool_not.comp hv0) hv1) hbrAcc
      (ite' (bool_and' hv0 (bool_not.comp hv1))
        (ite_decide (unary_lt' huPos haw) hbrMicro hbrFire)
        (const false))
  have hbrAct :=
    bool_and'
      (bool_and' (unary_le' huPos haw)
        (huPosF.beq (bitsAppend (hrepTrue _ huPos) (hrepFalse _ (unary_sub' haw huPos)))))
      hbrActInner
  have hmain :=
    bool_and' hlenCheck
      (ite' (bool_and' (bool_not.comp hu0) (bool_not.comp hu1)) hbrStart
        (ite' (bool_and' hu0 (bool_not.comp hu1)) hbrAct (const false)))
  refine hmain.of_enc_eq fun p ↦ congrArg encBool ?_
  dsimp only [Function.comp_apply]

/-- Every accepting run can be shortened to length at most `2 ^ stateWidth` by loop removal. -/
private lemma exists_short_run {M : SuccinctNFA} {q₀ qf : BitString M.stateWidth}
    {w : List (BitString M.symWidth)} (hrun : M.RunFrom q₀ w qf) :
    ∃ w' : List (BitString M.symWidth), w'.length ≤ 2 ^ M.stateWidth ∧ M.RunFrom q₀ w' qf := by
  classical
  have hdef : Inhabited (BitString M.stateWidth) := ⟨fun _ ↦ false⟩
  have hdefA : Inhabited (BitString M.symWidth) := ⟨fun _ ↦ false⟩
  generalize hlen : w.length = n
  induction n using Nat.strong_induction_on generalizing q₀ w with
  | ind n ih =>
    by_cases hle : n ≤ 2 ^ M.stateWidth
    · exact ⟨w, hlen ▸ hle, hrun⟩
    · push Not at hle
      have htrace : ∃ qs : List (BitString M.stateWidth),
          qs.length = w.length + 1 ∧ qs.getD 0 default = q₀ ∧ qs.getD w.length default = qf ∧
          ∀ i < w.length, M.HasTrans (qs.getD i default) (w.getD i default)
            (qs.getD (i + 1) default) := by
        clear ih hle hlen n
        induction hrun with
        | nil q => exact ⟨[q], rfl, rfl, rfl, fun i hi ↦ by simp at hi⟩
        | cons ht _ ihtr =>
          rename_i qa qb qc a ws _
          obtain ⟨qs, hqlen, hhead, hlast, hstep⟩ := ihtr
          rcases qs with _ | ⟨qb', qs'⟩
          · simp at hqlen
          · simp only [List.getD_cons_zero] at hhead
            subst hhead
            refine ⟨qa :: qb' :: qs', by simp [hqlen], rfl, by simpa using hlast, fun i hi ↦ ?_⟩
            rcases i with _ | i
            · simpa using ht
            · exact hstep i (by simpa using hi)
      obtain ⟨qs, hqlen, hhead, hlast, hstep⟩ := htrace
      have hcard_lt : Fintype.card (BitString M.stateWidth) < qs.length := by
        simp only [BitString, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hqlen, hlen]
        omega
      have hnot_inj : ¬Function.Injective (fun i : Fin qs.length ↦ qs.getD i.1 default) :=
        fun hinj ↦ not_lt.mpr (Fintype.card_le_of_injective _ hinj) (by simpa using hcard_lt)
      simp only [Function.Injective, not_forall] at hnot_inj
      obtain ⟨i₁, i₂, heq_state, hne_idx⟩ := hnot_inj
      obtain ⟨j₁, j₂, hjlt, hj2_lt, hjeq⟩ :
          ∃ j₁ j₂ : ℕ, j₁ < j₂ ∧ j₂ < qs.length ∧
            qs.getD j₁ default = qs.getD j₂ default := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_idx) with hlt | hgt
        · exact ⟨i₁.1, i₂.1, hlt, i₂.2, heq_state⟩
        · exact ⟨i₂.1, i₁.1, hgt, i₁.2, heq_state.symm⟩
      let w_short := w.take j₁ ++ w.drop j₂
      have hw_short_len : w_short.length < n := by
        simp only [w_short, List.length_append, List.length_take, List.length_drop, hlen] at *
        omega
      have hrun_slice : ∀ (a d : ℕ), a + d < qs.length →
          M.RunFrom (qs.getD a default) ((w.drop a).take d) (qs.getD (a + d) default) := by
        intro a d
        induction d generalizing a with
        | zero =>
          intro _
          simp only [List.getD_eq_getElem?_getD, List.take_zero, add_zero]
          exact .nil _
        | succ d ihd =>
          intro hlt_ad
          have ha_lt : a < w.length := by omega
          have hdrop_eq : (w.drop a).take (d + 1) =
              w.getD a default :: (w.drop (a + 1)).take d := by
            rw [List.drop_eq_getElem_cons ha_lt, List.take_succ_cons,
              List.getD_eq_getElem _ _ ha_lt]
          rw [hdrop_eq]
          exact .cons (hstep a ha_lt)
            (by simpa only [Nat.add_assoc, Nat.add_comm 1 d] using ihd (a + 1) (by omega))
      have hleft := hrun_slice 0 j₁ (by omega)
      simp only [Nat.zero_add, List.drop_zero, hhead] at hleft
      have hright := hrun_slice j₂ (w.length - j₂) (by omega)
      have htake_drop : (w.drop j₂).take (w.length - j₂) = w.drop j₂ :=
        List.take_of_length_le (by simp)
      have hj2_add : j₂ + (w.length - j₂) = w.length := by omega
      rw [htake_drop, hj2_add, hlast, ← hjeq] at hright
      exact ih w_short.length hw_short_len (hleft.append hright) rfl

private lemma activeVertex_length (M : SuccinctNFA) {q aBits : List Bool} {pos : ℕ}
    (hq : q.length = M.stateWidth) (ha : aBits.length = M.symWidth) (hpos : pos ≤ M.symWidth) :
    (activeVertex M q aBits pos).length = savitchWidth M := by
  simp only [activeVertex, savitchWidth, List.length_cons, List.length_append,
    List.length_replicate, hq, ha]
  omega

private lemma activeVertex_parts (M : SuccinctNFA) {q aBits : List Bool} (pos : ℕ)
    (hq : q.length = M.stateWidth) (ha : aBits.length = M.symWidth) :
    let u := activeVertex M q aBits pos
    (u.drop 2).take M.stateWidth = q ∧
      ((u.drop 2).drop M.stateWidth).take M.symWidth = aBits ∧
      (u.drop 2).drop (M.stateWidth + M.symWidth) =
        List.replicate pos true ++ List.replicate (M.symWidth - pos) false := by
  dsimp only [activeVertex]
  simp only [List.drop_succ_cons, List.drop_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_left' hq]
  · rw [List.append_assoc, List.drop_left' hq, List.take_left' ha]
  · rw [List.drop_left' (by simp [hq, ha])]

private lemma count_true_unary_field (aw pos : ℕ) :
    (List.replicate pos true ++ List.replicate (aw - pos) false).count true = pos := by
  rw [List.count_append, List.count_replicate_self,
    List.count_eq_zero.mpr (by simp), Nat.add_zero]

/-- Exact characterization of Savitch reachability: `M ∈ SuccinctNFANonempty` iff `savitch` finds a
walk of length at most `2 ^ savitchDepth M` from `startVertex M` to `acceptVertex M`. -/
theorem mem_nonempty_iff_savitch (M : SuccinctNFA) :
    M ∈ SuccinctNFANonempty ↔
      Reachability.savitch (savitchEdge M) (savitchWidth M) (savitchDepth M)
        (startVertex M) (acceptVertex M) = true := by
  have hstart_len : (startVertex M).length = savitchWidth M := by simp [startVertex]
  have hacc_len : (acceptVertex M).length = savitchWidth M := by
    simp [acceptVertex, savitchWidth]; omega
  rw [Reachability.savitch_iff hstart_len hacc_len]
  set E := fun u v : List Bool ↦
    u.length = savitchWidth M ∧ v.length = savitchWidth M ∧ savitchEdge M u v = true
  constructor
  · -- Completeness: an accepting word yields a short run, hence a walk of length `≤ 2 ^ D`.
    rintro ⟨w₀, hacc_w₀⟩
    obtain ⟨q₀, qf, hinit, hrun₀, hacc_f⟩ := hacc_w₀
    obtain ⟨w, hw_len, hrun⟩ := exists_short_run hrun₀
    have hstep_walk : ∀ (q q' : BitString M.stateWidth) (a : BitString M.symWidth),
        M.HasTrans q a q' →
        Relation.RelatesWithinSteps E
          (activeVertex M (List.ofFn q) (List.replicate M.symWidth false) 0)
          (activeVertex M (List.ofFn q') (List.replicate M.symWidth false) 0)
          (M.symWidth + 1) := by
      intro q q' a htr
      let partialA (pos : ℕ) : List Bool :=
        (List.ofFn a).take pos ++ List.replicate (M.symWidth - pos) false
      have hpart_len (pos : ℕ) (hp : pos ≤ M.symWidth) : (partialA pos).length = M.symWidth := by
        simp only [partialA, List.length_append, List.length_take, List.length_ofFn,
          List.length_replicate]; omega
      have hmicro : ∀ k ≤ M.symWidth,
          Relation.RelatesWithinSteps E
            (activeVertex M (List.ofFn q) (partialA 0) 0)
            (activeVertex M (List.ofFn q) (partialA k) k) k := by
        intro k hk
        induction k with
        | zero => exact .refl _
        | succ k ih =>
          have hlen_k := activeVertex_length M (q := List.ofFn q) (aBits := partialA k) (pos := k)
            (by simp) (hpart_len k (by omega)) (by omega)
          have hlen_k1 := activeVertex_length M (q := List.ofFn q) (aBits := partialA (k + 1))
            (pos := k + 1) (by simp) (hpart_len (k + 1) hk) hk
          refine (ih (by omega)).trans (.single ⟨hlen_k, hlen_k1, ?_⟩)
          obtain ⟨huQ, huA, huP⟩ := activeVertex_parts M k (q := List.ofFn q)
            (aBits := partialA k) (by simp) (hpart_len k (by omega))
          obtain ⟨hvQ, hvA, hvP⟩ := activeVertex_parts M (k + 1) (q := List.ofFn q)
            (aBits := partialA (k + 1)) (by simp) (hpart_len (k + 1) hk)
          unfold savitchEdge
          simp only [hlen_k, hlen_k1, decide_true, Bool.true_and]
          have htags :
              (activeVertex M (List.ofFn q) (partialA k) k).getD 0 false = true ∧
              (activeVertex M (List.ofFn q) (partialA k) k).getD 1 false = false ∧
              (activeVertex M (List.ofFn q) (partialA (k + 1)) (k + 1)).getD 0 false = true ∧
              (activeVertex M (List.ofFn q) (partialA (k + 1)) (k + 1)).getD 1 false = false :=
            ⟨rfl, rfl, rfl, rfl⟩
          rw [htags.1, htags.2.1, htags.2.2.1, htags.2.2.2, huQ, huA, huP, hvQ, hvA, hvP,
            count_true_unary_field M.symWidth k]
          have hk_lt : k < M.symWidth := by omega
          have htake_eq : (partialA (k + 1)).take k = (partialA k).take k := by
            simp only [partialA]
            rw [List.take_append_of_le_length (by simp; omega),
              List.take_append_of_le_length (by simp; omega), List.take_take, List.take_take,
              Nat.min_eq_left (by omega), Nat.min_self]
          have hdrop_eq : (partialA (k + 1)).drop (k + 1) =
              List.replicate (M.symWidth - (k + 1)) false := by
            simp only [partialA]
            rw [List.drop_left' (by simp; omega)]
          simp [hk_lt, show k ≤ M.symWidth by omega, htake_eq, hdrop_eq]
      have hpart0 : partialA 0 = List.replicate M.symWidth false := by simp [partialA]
      have hpart_aw : partialA M.symWidth = List.ofFn a := by simp [partialA]
      have hwalk1 := hmicro M.symWidth le_rfl
      rw [hpart0, hpart_aw] at hwalk1
      have hlen_aw := activeVertex_length M (q := List.ofFn q) (aBits := List.ofFn a)
        (by simp) (by simp) le_rfl
      have hlen_0q' := activeVertex_length M (q := List.ofFn q')
        (aBits := List.replicate M.symWidth false) (by simp) (by simp) (Nat.zero_le _)
      refine hwalk1.trans (.single ⟨hlen_aw, hlen_0q', ?_⟩)
      obtain ⟨huQ, huA, huP⟩ := activeVertex_parts M M.symWidth (q := List.ofFn q)
        (aBits := List.ofFn a) (by simp) (by simp)
      obtain ⟨hvQ, hvA, hvP⟩ := activeVertex_parts M 0 (q := List.ofFn q')
        (aBits := List.replicate M.symWidth false) (by simp) (by simp)
      unfold savitchEdge
      simp only [hlen_aw, hlen_0q', decide_true, Bool.true_and]
      have htags :
          (activeVertex M (List.ofFn q) (List.ofFn a) M.symWidth).getD 0 false = true ∧
          (activeVertex M (List.ofFn q) (List.ofFn a) M.symWidth).getD 1 false = false ∧
          (activeVertex M (List.ofFn q') (List.replicate M.symWidth false) 0).getD 0 false = true ∧
          (activeVertex M (List.ofFn q') (List.replicate M.symWidth false) 0).getD 1 false =
            false := ⟨rfl, rfl, rfl, rfl⟩
      rw [htags.1, htags.2.1, htags.2.2.1, htags.2.2.2, huQ, huA, huP, hvQ, hvA, hvP,
        count_true_unary_field M.symWidth M.symWidth]
      have heval_tr : evalTransLists M (List.ofFn q) (List.ofFn a) (List.ofFn q') = true := by
        rw [evalTransLists_ofFn]; exact htr
      simp [heval_tr]
    have hrun_walk : ∀ {u : List (BitString M.symWidth)} {qa qb : BitString M.stateWidth},
        M.RunFrom qa u qb →
        Relation.RelatesWithinSteps E
          (activeVertex M (List.ofFn qa) (List.replicate M.symWidth false) 0)
          (activeVertex M (List.ofFn qb) (List.replicate M.symWidth false) 0)
          (u.length * (M.symWidth + 1)) := by
      intro u qa qb hr
      induction hr with
      | nil _ => simp only [List.length_nil, Nat.zero_mul]; exact .refl _
      | cons ht _ ih =>
        simpa only [List.length_cons, Nat.succ_mul, Nat.add_comm _ (M.symWidth + 1)] using
          (hstep_walk _ _ _ ht).trans ih
    have hlen_0q0 := activeVertex_length M (q := List.ofFn q₀)
      (aBits := List.replicate M.symWidth false) (by simp) (by simp) (Nat.zero_le _)
    have hedge_init : E (startVertex M)
        (activeVertex M (List.ofFn q₀) (List.replicate M.symWidth false) 0) := by
      refine ⟨hstart_len, hlen_0q0, ?_⟩
      obtain ⟨hvQ, hvA, hvP⟩ := activeVertex_parts M 0 (q := List.ofFn q₀)
        (aBits := List.replicate M.symWidth false) (by simp) (by simp)
      unfold savitchEdge
      simp only [hstart_len, hlen_0q0, decide_true, Bool.true_and]
      have hs0 : (startVertex M).getD 0 false = false := by
        simp [startVertex, savitchWidth, List.getD_eq_getElem?_getD]
      have hs1 : (startVertex M).getD 1 false = false := by
        simp [startVertex, savitchWidth, List.getD_eq_getElem?_getD]
      have hv0 : (activeVertex M (List.ofFn q₀) (List.replicate M.symWidth false) 0).getD 0 false =
          true := rfl
      have hv1 : (activeVertex M (List.ofFn q₀) (List.replicate M.symWidth false) 0).getD 1 false =
          false := rfl
      rw [hs0, hs1, hv0, hv1, hvQ, hvA, hvP]
      have heval_i : evalInitList M (List.ofFn q₀) = true := by
        rw [evalInitList_ofFn]; exact hinit
      simp [heval_i]
    have hlen_0qf := activeVertex_length M (q := List.ofFn qf)
      (aBits := List.replicate M.symWidth false) (by simp) (by simp) (Nat.zero_le _)
    have hedge_acc : E
        (activeVertex M (List.ofFn qf) (List.replicate M.symWidth false) 0)
        (acceptVertex M) := by
      refine ⟨hlen_0qf, hacc_len, ?_⟩
      obtain ⟨huQ, huA, huP⟩ := activeVertex_parts M 0 (q := List.ofFn qf)
        (aBits := List.replicate M.symWidth false) (by simp) (by simp)
      unfold savitchEdge
      simp only [hlen_0qf, hacc_len, decide_true, Bool.true_and]
      have hu0 : (activeVertex M (List.ofFn qf) (List.replicate M.symWidth false) 0).getD 0 false =
          true := rfl
      have hu1 : (activeVertex M (List.ofFn qf) (List.replicate M.symWidth false) 0).getD 1 false =
          false := rfl
      have hv0 : (acceptVertex M).getD 0 false = false := rfl
      have hv1 : (acceptVertex M).getD 1 false = true := rfl
      rw [hu0, hu1, hv0, hv1, huQ, huA, huP, count_true_unary_field M.symWidth 0]
      have heval_a : evalAcceptList M (List.ofFn qf) = true := by
        rw [evalAcceptList_ofFn]; exact hacc_f
      simp [heval_a]
    have h1 : Relation.RelatesWithinSteps E (startVertex M)
        (activeVertex M (List.ofFn q₀) (List.replicate M.symWidth false) 0) 1 :=
      .single hedge_init
    have h3 : Relation.RelatesWithinSteps E
        (activeVertex M (List.ofFn qf) (List.replicate M.symWidth false) 0) (acceptVertex M) 1 :=
      .single hedge_acc
    have htotal := (h1.trans (hrun_walk hrun)).trans h3
    refine htotal.mono ?_
    have haw_pow : M.symWidth + 1 ≤ 2 ^ (M.symWidth + 1) := Nat.lt_two_pow_self.le
    calc 1 + w.length * (M.symWidth + 1) + 1
        ≤ 1 + 2 ^ M.stateWidth * 2 ^ (M.symWidth + 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul hw_len haw_pow) 1) 1
      _ = 2 ^ (M.stateWidth + M.symWidth + 1) + 2 := by rw [← pow_add]; ring
      _ ≤ 2 ^ (M.stateWidth + M.symWidth + 3) := by
          have hpos := Nat.one_le_two_pow (n := M.stateWidth + M.symWidth + 1)
          have h4 : 2 ^ (M.stateWidth + M.symWidth + 3) =
              4 * 2 ^ (M.stateWidth + M.symWidth + 1) := by
            rw [show M.stateWidth + M.symWidth + 3 = 2 + (M.stateWidth + M.symWidth + 1) by omega,
              pow_add]
            norm_num
          omega
  · -- Soundness: a walk from `startVertex M` to `acceptVertex M` in `E` yields an accepted word.
    intro hwalk
    have hrtrans := hwalk.reflTransGen
    let Inv (v : List Bool) : Prop :=
      v = startVertex M ∨
      (v = acceptVertex M ∧ M.language.Nonempty) ∨
      ∃ (q₀ q : BitString M.stateWidth) (w : List (BitString M.symWidth))
        (aBits : List Bool) (pos : ℕ),
        M.IsInitial q₀ ∧ M.RunFrom q₀ w q ∧
        aBits.length = M.symWidth ∧ pos ≤ M.symWidth ∧
        aBits.drop pos = List.replicate (M.symWidth - pos) false ∧
        v = activeVertex M (List.ofFn q) aBits pos
    have hinv_init : Inv (startVertex M) := Or.inl rfl
    have hinv_step : ∀ {u v : List Bool}, Inv u → E u v → Inv v := by
      intro u v hu huv
      obtain ⟨hu_len, hv_len, hedge⟩ := huv
      have hv_decomp :
          v = v.getD 0 false :: v.getD 1 false ::
            ((v.drop 2).take M.stateWidth ++ ((v.drop 2).drop M.stateWidth).take M.symWidth ++
              (v.drop 2).drop (M.stateWidth + M.symWidth)) := by
        rcases v with _ | ⟨b0, _ | ⟨b1, vrest⟩⟩
        · simp [savitchWidth] at hv_len; omega
        · simp [savitchWidth] at hv_len; omega
        · simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
          congr 2
          have hdd : vrest.drop (M.stateWidth + M.symWidth) =
              (vrest.drop M.stateWidth).drop M.symWidth := by
            simp [List.drop_drop]
          rw [hdd, List.append_assoc, List.take_append_drop, List.take_append_drop]
      have hvQ_len : ((v.drop 2).take M.stateWidth).length = M.stateWidth := by
        simp only [List.length_take, List.length_drop, hv_len, savitchWidth]; omega
      have hvA_len : (((v.drop 2).drop M.stateWidth).take M.symWidth).length = M.symWidth := by
        simp only [List.length_take, List.length_drop, hv_len, savitchWidth]; omega
      rcases hu with rfl | ⟨rfl, _⟩ | ⟨q₀, q, w, aBits, pos, hinit, hrun, ha_len, hpos_le,
          _, rfl⟩
      · have hs0 : (startVertex M).getD 0 false = false := by
          simp [startVertex, savitchWidth, List.getD_eq_getElem?_getD]
        have hs1 : (startVertex M).getD 1 false = false := by
          simp [startVertex, savitchWidth, List.getD_eq_getElem?_getD]
        unfold savitchEdge at hedge
        simp only [hu_len, hv_len, decide_true, Bool.true_and, hs0, hs1, Bool.not_false,
          ↓reduceIte, beq_self_eq_true, Bool.and_eq_true, beq_iff_eq] at hedge
        obtain ⟨⟨⟨hv0, hv1_not⟩, hvA_zero⟩, hvP_zero⟩ := hedge.1
        have hinit_v := hedge.2
        have hv1 : v.getD 1 false = false :=
          Bool.eq_false_iff.mpr fun h1 ↦ by rw [h1] at hv1_not; cases hv1_not
        let qv : BitString M.stateWidth :=
          BitString.ofList M.stateWidth ((v.drop 2).take M.stateWidth)
        have hqv_ofFn : List.ofFn qv = (v.drop 2).take M.stateWidth := by
          rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length hvQ_len.ge,
            List.take_of_length_le hvQ_len.le]
        rw [← hqv_ofFn, evalInitList_ofFn] at hinit_v
        refine Or.inr (Or.inr ⟨qv, qv, [], List.replicate M.symWidth false, 0,
          hinit_v, .nil qv, by simp, Nat.zero_le _, by simp, ?_⟩)
        rw [hv_decomp, hv0, hv1, hvA_zero, hvP_zero, hqv_ofFn]
        simp [activeVertex]
      · unfold savitchEdge at hedge
        simp [acceptVertex, List.getD_eq_getElem?_getD] at hedge
      · obtain ⟨huQ, huA, huP⟩ := activeVertex_parts M pos (q := List.ofFn q) (aBits := aBits)
          (by simp) ha_len
        have hu0 : (activeVertex M (List.ofFn q) aBits pos).getD 0 false = true := rfl
        have hu1 : (activeVertex M (List.ofFn q) aBits pos).getD 1 false = false := rfl
        unfold savitchEdge at hedge
        simp only [hu_len, hv_len, decide_true, Bool.true_and, hu0, hu1, Bool.not_true,
          Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, huQ, huA, huP,
          count_true_unary_field M.symWidth pos, hpos_le, beq_self_eq_true] at hedge
        by_cases hv_acc : (!v.getD 0 false && v.getD 1 false) = true
        · simp only [hv_acc, ↓reduceIte] at hedge
          have hacc_q : evalAcceptList M (List.ofFn q) = true :=
            (Bool.and_eq_true _ _).mp hedge |>.2
          have hrest1 := (Bool.and_eq_true _ _).mp hedge |>.1
          have hv_eq : v = acceptVertex M := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hrest1 |>.2)
          rw [evalAcceptList_ofFn] at hacc_q
          exact Or.inr (Or.inl ⟨hv_eq, ⟨w, q₀, q, hinit, hrun, hacc_q⟩⟩)
        · simp only [Bool.not_eq_true] at hv_acc
          simp only [hv_acc, Bool.false_eq_true, ↓reduceIte] at hedge
          by_cases hv_act : (v.getD 0 false && !v.getD 1 false) = true
          · simp only [hv_act, ↓reduceIte] at hedge
            have hv0 : v.getD 0 false = true := (Bool.and_eq_true _ _).mp hv_act |>.1
            have hv1_not : (!v.getD 1 false) = true := (Bool.and_eq_true _ _).mp hv_act |>.2
            have hv1 : v.getD 1 false = false :=
              Bool.eq_false_iff.mpr fun h1 ↦ by rw [h1] at hv1_not; cases hv1_not
            by_cases hpos_lt : pos < M.symWidth
            · simp only [hpos_lt, ↓reduceIte] at hedge
              simp only [Bool.and_eq_true, beq_iff_eq] at hedge
              obtain ⟨⟨⟨hvQ_eq, hvP_eq⟩, _⟩, hvA_drop⟩ := hedge
              refine Or.inr (Or.inr ⟨q₀, q, w, ((v.drop 2).drop M.stateWidth).take M.symWidth,
                pos + 1, hinit, hrun, hvA_len, by omega, hvA_drop, ?_⟩)
              nth_rw 1 [hv_decomp]
              rw [hv0, hv1, hvQ_eq, hvP_eq]
              rfl
            · simp only [hpos_lt, ↓reduceIte] at hedge
              simp only [Bool.and_eq_true, beq_iff_eq] at hedge
              obtain ⟨⟨hvA_eq, hvP_eq⟩, htr_eval⟩ := hedge
              let sym : BitString M.symWidth := BitString.ofList M.symWidth aBits
              let q' : BitString M.stateWidth :=
                BitString.ofList M.stateWidth ((v.drop 2).take M.stateWidth)
              have hsym_ofFn : List.ofFn sym = aBits := by
                rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length ha_len.ge,
                  List.take_of_length_le ha_len.le]
              have hq'_ofFn : List.ofFn q' = (v.drop 2).take M.stateWidth := by
                rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length hvQ_len.ge,
                  List.take_of_length_le hvQ_len.le]
              rw [← hsym_ofFn, ← hq'_ofFn, evalTransLists_ofFn] at htr_eval
              refine Or.inr (Or.inr ⟨q₀, q', w ++ [sym], List.replicate M.symWidth false, 0,
                hinit, hrun.append (.cons htr_eval (.nil q')), by simp, Nat.zero_le _, by simp, ?_⟩)
              rw [hv_decomp, hv0, hv1, hq'_ofFn, hvA_eq, hvP_eq]
              simp [activeVertex]
          · simp only [Bool.not_eq_true] at hv_act
            simp only [hv_act, Bool.false_eq_true, ↓reduceIte] at hedge
    have hinv_end : Inv (acceptVertex M) := by
      have hgen : ∀ x, Relation.ReflTransGen E (startVertex M) x → Inv x := by
        intro x hx
        induction hx with
        | refl => exact hinv_init
        | tail _ hstep ih => exact hinv_step ih hstep
      exact hgen (acceptVertex M) hrtrans
    rcases hinv_end with h_eq | ⟨_, hne⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h_eq⟩
    · have h1 := congrArg (fun l ↦ l.getD 1 false) h_eq
      simp [acceptVertex, startVertex, savitchWidth, List.getD_eq_getElem?_getD] at h1
    · exact hne
    · have h0 := congrArg (fun l ↦ l.getD 0 false) h_eq
      simp [acceptVertex, activeVertex] at h0

/-- **Non-emptiness of succinctly represented NFAs belongs to `PSPACE`**
.
-/
theorem mem_PSPACE : SuccinctNFANonempty ∈ PSPACE encSuccinctNFA := by
  have hin : ComputableInPolyTime
      (fun M : SuccinctNFA ↦
        (M, savitchWidth M, savitchDepth M, startVertex M, acceptVertex M))
      encSuccinctNFA (Reachability.encArgs encSuccinctNFA) :=
    id'.prod (computableInPolyTime_savitchWidth.prod
      (computableInPolyTime_savitchDepth.prod
        (computableInPolyTime_startVertex.prod computableInPolyTime_acceptVertex)))
  obtain ⟨t, s, hs, hcomp⟩ := Reachability.exists_polyBounded_space_savitch
    computableInPolyTime_savitchEdge hin
    (fun M ↦ by simp [startVertex])
    (fun M ↦ by simp [acceptVertex, savitchWidth]; omega)
  exact mem_PSPACE_of_computableInTimeAndSpace hs hcomp mem_nonempty_iff_savitch

/-! ### `PSPACE`-hardness and completeness -/

private def cfgDecoder : Decoder Universal.eCfg :=
  (Decoder.pair Universal.symDecoder (.pair .nat (.list Universal.tapeDecoder))).map
    (fun ⟨state, inputPos, workTapes⟩ ↦ ⟨state, inputPos, workTapes⟩)
    (fun c ↦ (c.state, c.inputPos, c.workTapes))
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private def spaceLoopStateDecoder : Decoder Universal.eSpaceLoopState :=
  (Decoder.pair Universal.descDecoder
    (.pair (.list .unary)
      (.pair .unary
        (.pair cfgDecoder
          (.pair (.list .unary)
            (.pair (.list (.pair .unary .unary)) .bool)))))).map
    (fun ⟨desc, input, space, cfg, output, bounds, withinSpace⟩ ↦
      ⟨desc, input, space, cfg, output, bounds, withinSpace⟩)
    (fun s ↦ (s.desc, s.input, s.space, s.cfg, s.output, s.bounds, s.withinSpace))
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private def spacetmBaseIn (a : SPACETMInstance) : Universal.Desc × List ℕ × ℕ × ℕ :=
  (a.machine, a.input.map Universal.eBit, 0, a.space)

private def spacetmStateWidth (a : SPACETMInstance) : ℕ :=
  2 * (1200 * ((Universal.eInS (spacetmBaseIn a)).length + 1) ^ 2) + 2

private def padSpaceLoopState (W : ℕ) (st : Universal.SpaceLoopState) : List Bool :=
  let f := frame (Universal.eSpaceLoopState st)
  f ++ List.replicate (W - f.length) false

private lemma length_eSpaceLoopState_iterate_le_spacetm (a : SPACETMInstance) (k : ℕ) :
    (Universal.eSpaceLoopState
        (Universal.spaceLoopStep^[k] (Universal.spaceLoopInit (spacetmBaseIn a)))).length ≤
      1200 * ((Universal.eInS (spacetmBaseIn a)).length + 1) ^ 2 := by
  let d := a.machine
  let x := a.input.map Universal.eBit
  let s := a.space
  obtain ⟨j, -, ok, hsp, heq⟩ := Universal.exists_spaceLoopStep_iterate d x 0 s k
  rw [spacetmBaseIn, heq]
  set N := (Universal.eInS (d, x, 0, s)).length
  have hd : Universal.descLen d ≤ N := by
    simp only [N, Universal.descLen, length_encPair]; omega
  have hx : (encList encUnary x).length ≤ N := by
    simp only [N, length_encPair]; omega
  have hs : s ≤ N := by
    simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hxlen : x.length ≤ N := (length_le_length_encList encUnary x).trans hx
  have hnat : (encNat (x.length + 1)).length ≤ N + 1 :=
    (length_encNat_le_self (x.length + 1)).trans (by omega)
  have htapes : d.tapes ≤ N := (Universal.tapes_le d).trans hd
  have hcfg : (Universal.eCfg (Universal.run d x j)).length ≤ 12 * N ^ 2 + 41 * N + 6 := by
    rcases hsp with rfl | hsp'
    · exact (Universal.length_eCfg_init_le d).trans (by nlinarith)
    · have hsp_le := Universal.length_eCfg_le_space d x j
      have hmul : (2 * Universal.descLen d + 5) * Universal.simSpace d x j ≤ (2 * N + 5) * N :=
        Nat.mul_le_mul (by omega) (hsp'.trans hs)
      nlinarith
  have hout :
      (encList encUnary (((Universal.stepOut d x)^[j] (Universal.init d, [])).2.take 2)).length ≤
        4 * N + 2 := by
    have h₁ := (length_encList_le encUnary
      (((Universal.stepOut d x)^[j] (Universal.init d, [])).2.take 2)
      (b := Universal.descLen d) fun o ho ↦ by
        rw [encUnary_apply, List.length_replicate]
        exact (Universal.inv_iterate d x j).2.2 o (List.mem_of_mem_take ho)).trans
      (Nat.mul_le_mul_right (2 * Universal.descLen d + 1) (List.length_take_le 2 _))
    nlinarith
  have hbounds : (encList (encPair encUnary encUnary) (Universal.boundsAt d x j)).length ≤
      6 * N ^ 2 + 3 * N := by
    have hle_mem : ∀ p ∈ Universal.boundsAt d x j, p.1 ≤ s ∧ p.2 ≤ s := by
      intro p hp
      rcases hsp with rfl | hsp'
      · simp [List.eq_of_mem_replicate hp]
      · have hle : p.1 + p.2 + 1 ≤ s :=
          (List.le_sum_of_mem (List.mem_map_of_mem (f := fun q ↦ q.1 + q.2 + 1) hp)).trans
            (((Universal.boundsSpace_eq_sum_map _).symm.trans
              (Universal.boundsSpace_boundsAt d x j)).trans_le hsp')
        omega
    have hlen := length_encList_le (encPair encUnary encUnary) (Universal.boundsAt d x j)
      (b := 3 * s + 1) fun p hp ↦ by
        obtain ⟨h₁, h₂⟩ := hle_mem p hp
        simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    rw [Universal.length_boundsAt] at hlen
    have hmul_s : 2 * (3 * s + 1) + 1 ≤ 6 * N + 3 := by omega
    have h₁ := hlen.trans (Nat.mul_le_mul (Universal.tapes_le d) hmul_s)
    have h₂ := h₁.trans (Nat.mul_le_mul_right _ hd)
    nlinarith
  simp only [Universal.eSpaceLoopState_apply, length_encPair, encUnary_apply,
    List.length_replicate, encBool_apply, List.length_singleton, Universal.descLen] at *
  nlinarith

private lemma padSpaceLoopState_length {W : ℕ} {st : Universal.SpaceLoopState}
    (hle : (frame (Universal.eSpaceLoopState st)).length ≤ W) :
    (padSpaceLoopState W st).length = W := by
  simp only [padSpaceLoopState, List.length_append, List.length_replicate]; omega

private lemma decode_padSpaceLoopState (W : ℕ) (st : Universal.SpaceLoopState) :
    spaceLoopStateDecoder.decode (unframe (padSpaceLoopState W st)) = st := by
  rw [padSpaceLoopState, unframe_frame_append, spaceLoopStateDecoder.decode_enc]

/-- **`SuccinctNFANonempty` is `PSPACE`-hard** under polynomial-time many-one reductions. -/
theorem pspaceHard : PSPACEHard encSuccinctNFA SuccinctNFANonempty := by
  refine SPACETM.pspaceHard.trans ?_
  have hbaseIn : ComputableInPolyTime spacetmBaseIn encSPACETMInstance Universal.eInS := by
    unfold spacetmBaseIn Universal.eInS
    have hmap : ComputableInPolyTime (fun a : SPACETMInstance ↦ a.input.map Universal.eBit)
        encSPACETMInstance (encList encUnary) :=
      Universal.computableInPolyTime_map_eBit.comp (by fun_prop)
    fun_prop
  have hsw : ComputableInPolyTime spacetmStateWidth encSPACETMInstance encUnary := by
    unfold spacetmStateWidth
    have hlen : ComputableInPolyTime
        (fun a : SPACETMInstance ↦ (Universal.eInS (spacetmBaseIn a)).length)
        encSPACETMInstance encUnary :=
      (encoding_length Universal.eInS).comp hbaseIn
    have hlen1 := unary_add' hlen (const 1)
    exact (unary_add'
      (unary_mul' (const 2) (unary_mul' (const 1200) (unary_mul' hlen1 hlen1)))
      (const 2)).of_enc_eq fun a ↦ by simp [sq]
  have haw : ComputableInPolyTime (fun _ : SPACETMInstance ↦ 0) encSPACETMInstance encUnary :=
    const 0
  have htw : ComputableInPolyTime
      (fun a : SPACETMInstance ↦ spacetmStateWidth a + 0 + spacetmStateWidth a)
      encSPACETMInstance encUnary :=
    unary_add' (unary_add' hsw haw) hsw
  obtain ⟨_, _, hdec_deg⟩ := spaceLoopStateDecoder.computable
  have hdec : ComputableInPolyTime spaceLoopStateDecoder.decode encBits Universal.eSpaceLoopState :=
    hdec_deg.computableInPolyTime
  have hpad : ComputableInPolyTime
      (fun p : ℕ × Universal.SpaceLoopState ↦ padSpaceLoopState p.1 p.2)
      (encPair encUnary Universal.eSpaceLoopState) encBits := by
    unfold padSpaceLoopState
    have hf : ComputableInPolyTime
        (fun p : ℕ × Universal.SpaceLoopState ↦ frame (Universal.eSpaceLoopState p.2))
        (encPair encUnary Universal.eSpaceLoopState) encBits :=
      (bitsFrame Universal.eSpaceLoopState).comp (snd _ _)
    exact bitsAppend hf
      ((bitsReplicate false).comp (unary_sub' (fst encUnary Universal.eSpaceLoopState)
        (length_bits.comp hf)))
  let initP (p : SPACETMInstance × List Bool) : Bool :=
    p.2 == padSpaceLoopState (spacetmStateWidth p.1) (Universal.spaceLoopInit (spacetmBaseIn p.1))
  let accP (p : SPACETMInstance × List Bool) : Bool :=
    let st := spaceLoopStateDecoder.decode (unframe p.2)
    (p.2 == padSpaceLoopState (spacetmStateWidth p.1) st) &&
      decide (st.output = [Universal.eBit true]) && st.withinSpace && st.cfg.state.isNone
  let transP (p : SPACETMInstance × List Bool) : Bool :=
    let W := spacetmStateWidth p.1
    let q := p.2.take W
    let q' := p.2.drop W
    let st := spaceLoopStateDecoder.decode (unframe q)
    (q == padSpaceLoopState W st) &&
      (q' == padSpaceLoopState W (Universal.spaceLoopStep st))
  have hp1 : ComputableInPolyTime (fun p : SPACETMInstance × List Bool ↦ p.1)
      (encPair encSPACETMInstance encBits) encSPACETMInstance :=
    fst encSPACETMInstance encBits
  have hp2 : ComputableInPolyTime (fun p : SPACETMInstance × List Bool ↦ p.2)
      (encPair encSPACETMInstance encBits) encBits :=
    snd encSPACETMInstance encBits
  have hpInit : ComputableInPolyTime initP (encPair encSPACETMInstance encBits) encBool := by
    have hinitSt := Universal.computableInPolyTime_spaceLoopInit.comp (hbaseIn.comp hp1)
    have hpad0 := hpad.comp ((hsw.comp hp1).prod hinitSt)
    exact (hp2.beq hpad0).of_enc_eq fun p ↦ congrArg encBool (by dsimp only [initP,
      Function.comp_apply])
  have hpAcc : ComputableInPolyTime accP (encPair encSPACETMInstance encBits) encBool := by
    have hst := hdec.comp (unframe.comp hp2)
    have hpadSt := hpad.comp ((hsw.comp hp1).prod hst)
    have hchk1 := hp2.beq hpadSt
    have hout : ComputableInPolyTime
        (fun p : SPACETMInstance × List Bool ↦
          decide ((spaceLoopStateDecoder.decode (unframe p.2)).output = [Universal.eBit true]))
        (encPair encSPACETMInstance encBits) encBool := by
      have ho := Universal.eSpaceLoopState_output_polyTime hst
      exact decide_eq' ho (cons' (const (Universal.eBit true)) (const []))
    have hws := Universal.eSpaceLoopState_withinSpace_polyTime hst
    have hisNone : ComputableInPolyTime (fun o : Option ℕ ↦ o.isNone) Universal.eSym encBool :=
      (bool_not.comp (optionIsSome id')).of_enc_eq fun o ↦ by cases o <;> rfl
    have hnone :=
      hisNone.comp (Universal.eCfg_state_polyTime (Universal.eSpaceLoopState_cfg_polyTime hst))
    exact (bool_and' (bool_and' (bool_and' hchk1 hout) hws) hnone).of_enc_eq fun p ↦
      congrArg encBool (by dsimp only [accP, Function.comp_apply])
  have hpTrans : ComputableInPolyTime transP (encPair encSPACETMInstance encBits) encBool := by
    have hW := hsw.comp hp1
    have hq := bitsTakeWithInput hp2 hW
    have hq' := bitsDropWithInput hp2 hW
    have hst := hdec.comp (unframe.comp hq)
    have hnext := Universal.computableInPolyTime_spaceLoopStep.comp hst
    exact (bool_and' (hq.beq (hpad.comp (hW.prod hst)))
      (hq'.beq (hpad.comp (hW.prod hnext)))).of_enc_eq fun p ↦
      congrArg encBool (by dsimp only [transP, Function.comp_apply])
  obtain ⟨Ci, hCi_poly, hCi_eval⟩ := exists_paramCircuit hsw hpInit
  obtain ⟨Ca, hCa_poly, hCa_eval⟩ := exists_paramCircuit hsw hpAcc
  obtain ⟨Ct, hCt_poly, hCt_eval⟩ := exists_paramCircuit htw hpTrans
  let red (a : SPACETMInstance) : SuccinctNFA :=
    ⟨spacetmStateWidth a, 0, Ci a, Ca a, Ct a⟩
  refine ⟨red, computableInPolyTime_mk hsw haw hCi_poly hCa_poly hCt_poly, fun a ↦ ?_⟩
  have hframe_le (k : ℕ) :
      (frame (Universal.eSpaceLoopState
        (Universal.spaceLoopStep^[k] (Universal.spaceLoopInit (spacetmBaseIn a))))).length ≤
      spacetmStateWidth a := by
    have hb := length_eSpaceLoopState_iterate_le_spacetm a k
    simp only [length_frame, spacetmStateWidth]
    omega
  have hspace_eq (k : ℕ) :
      Universal.spaceBoundedUniversal (a.machine, a.input.map Universal.eBit, k, a.space) =
        ([Universal.eBit true], true) ↔
      let st := Universal.spaceLoopStep^[k] (Universal.spaceLoopInit (spacetmBaseIn a))
      (st.output = [Universal.eBit true] ∧ st.withinSpace = true) ∧ st.cfg.state.isNone = true := by
    have hinit_eq : Universal.spaceLoopInit (a.machine, a.input.map Universal.eBit, k, a.space) =
        Universal.spaceLoopInit (spacetmBaseIn a) := rfl
    dsimp only [Universal.spaceBoundedUniversal]
    rw [hinit_eq]
    simp only [Prod.mk.injEq, Bool.and_eq_true]
    exact and_assoc.symm
  constructor
  · rintro ⟨t, ht⟩
    rw [SPACETMInstance.accepts_iff_spaceBoundedUniversal, hspace_eq] at ht
    obtain ⟨⟨hout, hws⟩, hnone⟩ := ht
    let stateAt (k : ℕ) : BitString (spacetmStateWidth a) :=
      BitString.ofList (spacetmStateWidth a)
        (padSpaceLoopState (spacetmStateWidth a)
          (Universal.spaceLoopStep^[k] (Universal.spaceLoopInit (spacetmBaseIn a))))
    have hofFn_stateAt (k : ℕ) :
        List.ofFn (stateAt k) =
          padSpaceLoopState (spacetmStateWidth a)
            (Universal.spaceLoopStep^[k] (Universal.spaceLoopInit (spacetmBaseIn a))) := by
      have hlen_pad := padSpaceLoopState_length (hframe_le k)
      rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length hlen_pad.ge,
        List.take_of_length_le hlen_pad.le]
    have hrun_k : ∀ k : ℕ,
        (red a).RunFrom (stateAt 0) (List.replicate k Fin.elim0) (stateAt k) := by
      intro k
      induction k with
      | zero => exact .nil _
      | succ k ih =>
        have hrep : List.replicate (k + 1) (Fin.elim0 : BitString 0) =
            List.replicate k Fin.elim0 ++ [Fin.elim0] := List.replicate_succ'
        rw [hrep]
        refine ih.append (.cons ?_ (.nil _))
        rw [hasTrans_iff]; dsimp only [red]
        rw [hCt_eval a _]
        simp only [transP, ofFn_packTransInput, hofFn_stateAt, Function.iterate_succ_apply']
        have hsym_nil : List.ofFn (Fin.elim0 : BitString 0) = [] := rfl
        rw [hsym_nil, List.append_nil]
        have hlen_k := padSpaceLoopState_length (hframe_le k)
        rw [List.take_left' hlen_k, List.drop_left' hlen_k, decode_padSpaceLoopState]
        simp
    refine ⟨List.replicate t Fin.elim0, stateAt 0, stateAt t, ?_, hrun_k t, ?_⟩
    · rw [isInitial_iff]; dsimp only [red]
      rw [hCi_eval a (stateAt 0)]
      simp [initP, hofFn_stateAt]
    · rw [isAccepting_iff]; dsimp only [red]
      rw [hCa_eval a (stateAt t)]
      simp [accP, hofFn_stateAt, decode_padSpaceLoopState, hout, hws, hnone]
  · rintro ⟨w, q₀, qf, hi, hr, ha⟩
    rw [isInitial_iff] at hi; dsimp only [red] at hi
    rw [hCi_eval a q₀] at hi
    simp only [initP, beq_iff_eq] at hi
    have htrace : ∀ (u : List (BitString 0)) (qa qb : BitString (spacetmStateWidth a)),
        (red a).RunFrom qa u qb →
        ∀ k, List.ofFn qa =
            padSpaceLoopState (spacetmStateWidth a)
              (Universal.spaceLoopStep^[k] (Universal.spaceLoopInit (spacetmBaseIn a))) →
          List.ofFn qb =
            padSpaceLoopState (spacetmStateWidth a)
              (Universal.spaceLoopStep^[k + u.length]
                (Universal.spaceLoopInit (spacetmBaseIn a))) := by
      intro u
      induction u with
      | nil =>
        intro qa qb hrun k hk
        obtain rfl := runFrom_nil_iff.mp hrun
        simpa using hk
      | cons sym rest ih =>
        intro qa qb hrun k hk
        obtain ⟨qmid, ht, hrest⟩ := runFrom_cons_iff.mp hrun
        rw [hasTrans_iff] at ht; dsimp only [red] at ht
        rw [hCt_eval a _] at ht
        simp only [transP, ofFn_packTransInput, Bool.and_eq_true, beq_iff_eq] at ht
        have hsym_nil : List.ofFn sym = [] := by apply List.eq_nil_of_length_eq_zero; simp
        rw [hsym_nil, List.append_nil] at ht
        have hlen1 : (List.ofFn qa).length = spacetmStateWidth a := List.length_ofFn
        rw [List.take_left' hlen1, List.drop_left' hlen1, hk, decode_padSpaceLoopState] at ht
        have hstep_eq : List.ofFn qmid =
            padSpaceLoopState (spacetmStateWidth a)
              (Universal.spaceLoopStep^[k + 1] (Universal.spaceLoopInit (spacetmBaseIn a))) := by
          rw [Function.iterate_succ_apply']
          exact ht.2
        simpa only [List.length_cons, show k + (rest.length + 1) = (k + 1) + rest.length by omega]
          using ih qmid qb hrest (k + 1) hstep_eq
    have hqf_eq := htrace w q₀ qf hr 0 hi
    simp only [Nat.zero_add] at hqf_eq
    rw [isAccepting_iff] at ha; dsimp only [red] at ha
    rw [hCa_eval a qf] at ha
    simp only [accP, hqf_eq, decode_padSpaceLoopState, beq_self_eq_true, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨⟨hout, hws⟩, hnone⟩ := ha
    exact ⟨w.length, (SPACETMInstance.accepts_iff_spaceBoundedUniversal a w.length).mpr
      ((hspace_eq w.length).mpr ⟨⟨hout, hws⟩, hnone⟩)⟩

/-- **`SuccinctNFANonempty` is `PSPACE`-complete** under polynomial-time many-one reductions. -/
theorem pspaceComplete : PSPACEComplete encSuccinctNFA SuccinctNFANonempty :=
  ⟨mem_PSPACE, pspaceHard⟩

end SuccinctNFA

end CslibFrontier
