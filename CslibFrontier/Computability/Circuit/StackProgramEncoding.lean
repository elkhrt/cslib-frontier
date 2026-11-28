/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Circuit.CompactEncoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.WordTransducers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frandsen–Miltersen Stack-Program Circuit Encoding

This module implements the post-order depth-first stack-program encoding of De Morgan Boolean
circuits, proves that every `n`-input size-`s` single-output circuit
admits an equivalent stack program encoded in at most `(s + 1) * (5 + Nat.clog 2 (n + s))` bits
(strictly below `2 ^ n - 1` when `s = 2 ^ n / n` and `n ≥ 256`), and establishes an explicit
exponential-time multi-tape Turing machine evaluator for stack-program truth tables, all under
standard Lean axioms.

## Main definitions

* `CslibFrontier.Circuit.StackInstr`: stack-program instructions (`push w` and `apply op`).
* `CslibFrontier.Circuit.evalStackInstrs`: operational semantics of a stack program on input bits
  `x`.
* `CslibFrontier.Circuit.encodeStackInstrs`, `CslibFrontier.Circuit.evalStackBits`: bitstring
  serialization and direct step-by-step bitstring evaluator for stack programs.
* `CslibFrontier.Circuit.encodeCircuitStack`: post-order DFS compiler from any single-output De
  Morgan circuit to a bitstring stack program of length `2 ^ n - 1` (`n ≥ 256`, `c.size ≤ 2 ^ n /
  n`).

## Main results

* `CslibFrontier.Circuit.stackBits_budget_lt_two_pow`: for all `n ≥ 256`,
  `(2 ^ n / n + 1) * (5 + Nat.clog 2 (n + 2 ^ n / n)) ≤ 2 ^ n - 1`.
* `CslibFrontier.Circuit.evalStackBits_encodeCircuitStack`: for every `n ≥ 256` and single-output
  De Morgan circuit `c` with `c.size ≤ 2 ^ n / n`, evaluating `encodeCircuitStack n c` on
  `List.ofFn x` recovers `c.eval Boolean.interpretation x 0`.
* `CslibFrontier.Circuit.computableInO_evalStackBits`: evaluating `evalStackBits b w x` runs on a
  multi-tape Turing machine in time
  `O((|w| + 1) * (|w| + (|x| + |w| + 1) * (b + 1) + (Nat.log 2 |w| + 1)^2 + 1))`.
-/

namespace CslibFrontier.Circuit

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

public section

/-! ### Stack-program instructions, semantics, and bitstring serialization -/

/-- An instruction of a post-order stack program over the De Morgan basis. -/
inductive StackInstr where
  /-- Push the value of wire `w` from the saved-values table onto the evaluation stack. -/
  | push (w : ℕ)
  /-- Pop operands of `op` from the stack, evaluate `op`, push the result, and append it to the
  saved-values table. -/
  | apply (op : Boolean.Op)
  deriving DecidableEq

/-- Execute a single stack instruction on `(saved, stack)`. -/
@[expose] def execStackInstr (st : List Bool × List Bool) : StackInstr → List Bool × List Bool
  | .push w => (st.1, st.1.getD w false :: st.2)
  | .apply (.const c) => (st.1 ++ [c], c :: st.2)
  | .apply .not =>
    let a := st.2.headD false
    (st.1 ++ [!a], (!a) :: st.2.tail)
  | .apply .and =>
    let b := st.2.headD false
    let a := st.2.tail.headD false
    (st.1 ++ [a && b], (a && b) :: st.2.tail.tail)
  | .apply .or =>
    let b := st.2.headD false
    let a := st.2.tail.headD false
    (st.1 ++ [a || b], (a || b) :: st.2.tail.tail)

/-- Execute a list of stack instructions starting from `(x, [])` and return the top of the stack. -/
@[expose] def evalStackInstrs (x : List Bool) (instrs : List StackInstr) : Bool :=
  (instrs.foldl execStackInstr (x, [])).2.headD false

/-- Bitstring encoding of a single stack instruction with `b`-bit wire indices:
`push w` uses `1 + b` bits (`true :: fixedBits b w`), while `apply op` uses `4` bits
(`false :: encodeOpBits op`). -/
@[expose] def encodeStackInstr (b : ℕ) : StackInstr → List Bool
  | .push w => true :: fixedBits b w
  | .apply op => false :: encodeOpBits op

/-- Serialize a list of stack instructions followed by the 4-bit halt marker
`[false, true, true, true]`. -/
@[expose] def encodeStackInstrs (b : ℕ) (instrs : List StackInstr) : List Bool :=
  instrs.flatMap (encodeStackInstr b) ++ [false, true, true, true]

/-- One step of the direct bitstring stack-program evaluator on `((rem, saved, stack), b)`. -/
@[expose] def evalStackBitStep (st : ((List Bool × List Bool) × List Bool) × ℕ) :
    ((List Bool × List Bool) × List Bool) × ℕ :=
  if st.1.1.1.isEmpty then st
  else if st.1.1.1.headD false then
    -- `push` instruction: `1 + b` bits
    let w := natOfFixedBits (st.1.1.1.tail.take st.2)
    (((st.1.1.1.drop (1 + st.2), st.1.1.2), st.1.1.2.getD w false :: st.1.2), st.2)
  else
    let b0 := st.1.1.1.tail.headD false
    let b1 := st.1.1.1.tail.tail.headD false
    let b2 := st.1.1.1.tail.tail.tail.headD false
    if !b0 && !b1 && !b2 then
      (((st.1.1.1.drop 4, st.1.1.2 ++ [false]), false :: st.1.2), st.2)
    else if b0 && !b1 && !b2 then
      (((st.1.1.1.drop 4, st.1.1.2 ++ [true]), true :: st.1.2), st.2)
    else if !b0 && b1 && !b2 then
      let a := st.1.2.headD false
      (((st.1.1.1.drop 4, st.1.1.2 ++ [!a]), (!a) :: st.1.2.tail), st.2)
    else if b0 && b1 && !b2 then
      let v1 := st.1.2.headD false
      let v0 := st.1.2.tail.headD false
      (((st.1.1.1.drop 4, st.1.1.2 ++ [v0 && v1]), (v0 && v1) :: st.1.2.tail.tail), st.2)
    else if !b0 && !b1 && b2 then
      let v1 := st.1.2.headD false
      let v0 := st.1.2.tail.headD false
      (((st.1.1.1.drop 4, st.1.1.2 ++ [v0 || v1]), (v0 || v1) :: st.1.2.tail.tail), st.2)
    else
      -- Halt marker: clear remaining bits
      ((([], st.1.1.2), st.1.2), st.2)

/-- Direct bitstring evaluator for stack programs: run `|w|` steps of `evalStackBitStep` from
`((w, x, []), b)` and return the top of the final stack. -/
def evalStackBits (b : ℕ) (w x : List Bool) : Bool :=
  (evalStackBitStep^[w.length] (((w, x), []), b)).1.2.headD false

private lemma evalStackBitStep_nil (saved stack : List Bool) (b : ℕ) :
    evalStackBitStep ((([], saved), stack), b) = ((([], saved), stack), b) := rfl

private lemma iterate_evalStackBitStep_nil (k : ℕ) (saved stack : List Bool) (b : ℕ) :
    evalStackBitStep^[k] ((([], saved), stack), b) = ((([], saved), stack), b) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, evalStackBitStep_nil, ih]

private lemma evalStackBitStep_halt (rest saved stack : List Bool) (b : ℕ) :
    evalStackBitStep ((([false, true, true, true] ++ rest, saved), stack), b) =
      ((([], saved), stack), b) := rfl

private lemma evalStackBitStep_encodeStackInstr (b : ℕ) (ins : StackInstr)
    (rest saved stack : List Bool) (hw : ∀ w, ins = .push w → w < 2 ^ b) :
    evalStackBitStep (((encodeStackInstr b ins ++ rest, saved), stack), b) =
      (((rest, (execStackInstr (saved, stack) ins).1),
        (execStackInstr (saved, stack) ins).2), b) := by
  cases ins with
  | push w =>
    have hlt : w < 2 ^ b := hw w rfl
    have htake : (fixedBits b w ++ rest).take b = fixedBits b w := by
      rw [List.take_append, length_fixedBits, List.take_of_length_le (by simp),
        Nat.sub_self, List.take_zero, List.append_nil]
    have hdrop : (true :: fixedBits b w ++ rest).drop (1 + b) = rest := by
      rw [show (true :: fixedBits b w ++ rest) = (true :: fixedBits b w) ++ rest from rfl,
        List.drop_append]
      have hl : (true :: fixedBits b w).length = 1 + b := by simp [length_fixedBits]; omega
      rw [hl, List.drop_of_length_le (by omega), Nat.sub_self, List.nil_append, List.drop_zero]
    simp only [encodeStackInstr, evalStackBitStep, List.cons_append, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, htake,
      natOfFixedBits_fixedBits hlt, execStackInstr]
    have hdrop' : (true :: (fixedBits b w ++ rest)).drop (1 + b) = rest := hdrop
    rw [hdrop']
  | apply op =>
    cases op with
    | const c =>
      cases c <;> simp [encodeStackInstr, evalStackBitStep, execStackInstr]
    | not => simp [encodeStackInstr, evalStackBitStep, execStackInstr]
    | and => simp [encodeStackInstr, evalStackBitStep, execStackInstr]
    | or => simp [encodeStackInstr, evalStackBitStep, execStackInstr]

private lemma iterate_evalStackBitStep_encodeStackInstrs (b : ℕ) (instrs : List StackInstr)
    (rest saved stack : List Bool) (k : ℕ) (hk : instrs.length + 1 ≤ k)
    (hvalid : ∀ ins ∈ instrs, ∀ w, ins = .push w → w < 2 ^ b) :
    evalStackBitStep^[k] (((encodeStackInstrs b instrs ++ rest, saved), stack), b) =
      ((([], (instrs.foldl execStackInstr (saved, stack)).1),
        (instrs.foldl execStackInstr (saved, stack)).2), b) := by
  induction instrs generalizing saved stack k with
  | nil =>
    rcases k with _ | k
    · omega
    · rw [Function.iterate_succ_apply]
      simp only [encodeStackInstrs, List.flatMap_nil, List.nil_append, List.foldl_nil]
      rw [evalStackBitStep_halt, iterate_evalStackBitStep_nil]
  | cons ins instrs ih =>
    rcases k with _ | k
    · simp at hk
    · rw [Function.iterate_succ_apply]
      have hflat : encodeStackInstrs b (ins :: instrs) ++ rest =
          encodeStackInstr b ins ++ (encodeStackInstrs b instrs ++ rest) := by
        simp only [encodeStackInstrs, List.flatMap_cons, List.append_assoc]
      rw [hflat, evalStackBitStep_encodeStackInstr b ins _ saved stack
        (hvalid ins (List.mem_cons_self ..))]
      exact ih _ _ k (by simp at hk; omega) fun ins' hins' =>
        hvalid ins' (List.mem_cons_of_mem _ hins')

/-! ### Post-order DFS compiler from circuits to stack programs -/

private structure DFSState where
  visited : List (Option ℕ)
  nextIdx : ℕ
  instrs : List StackInstr

private def dfsVisit (n : ℕ) (gates : List (Boolean.Op × List ℕ)) :
    ℕ → DFSState → DFSState
  | w, st =>
    if w < n then
      { st with instrs := st.instrs ++ [.push w] }
    else
      let j := w - n
      match st.visited.getD j none with
      | some idx => { st with instrs := st.instrs ++ [.push (n + idx)] }
      | none =>
        let g := gates.getD j (.const false, [])
        let st1 := match g.1 with
          | .const _ => st
          | .not =>
            let a0 := g.2.getD 0 0
            if _ : a0 < w then dfsVisit n gates a0 st else st
          | .and | .or =>
            let a0 := g.2.getD 0 0
            let a1 := g.2.getD 1 0
            let st' := if _ : a0 < w then dfsVisit n gates a0 st else st
            if _ : a1 < w then dfsVisit n gates a1 st' else st'
        { visited := st1.visited.set j (some st1.nextIdx)
          nextIdx := st1.nextIdx + 1
          instrs := st1.instrs ++ [.apply g.1] }

private def countSome : List (Option ℕ) → ℕ
  | [] => 0
  | none :: l => countSome l
  | some _ :: l => countSome l + 1

private lemma countSome_replicate_none (s : ℕ) : countSome (List.replicate s none) = 0 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [List.replicate_succ, countSome, ih]

private lemma countSome_le_length (l : List (Option ℕ)) : countSome l ≤ l.length := by
  induction l with
  | nil => simp [countSome]
  | cons o l ih => cases o <;> simp [countSome] <;> omega

private lemma countSome_set_none {l : List (Option ℕ)} {j idx : ℕ} (hj : j < l.length)
    (hnone : l.getD j none = none) :
    countSome (l.set j (some idx)) = countSome l + 1 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons o l ih =>
    cases j with
    | zero =>
      simp only [List.getD_cons_zero] at hnone
      subst hnone
      simp [List.set, countSome]
    | succ j =>
      simp only [List.getD_cons_succ] at hnone
      simp only [List.length_cons] at hj
      cases o <;> simp [List.set, countSome, ih (by omega) hnone]

private lemma countPush_apply_add (l₁ l₂ : List StackInstr) :
    (l₁ ++ l₂).countP (fun | .push _ => true | .apply _ => false) =
      l₁.countP (fun | .push _ => true | .apply _ => false) +
      l₂.countP (fun | .push _ => true | .apply _ => false) ∧
    (l₁ ++ l₂).countP (fun | .push _ => false | .apply _ => true) =
      l₁.countP (fun | .push _ => false | .apply _ => true) +
      l₂.countP (fun | .push _ => false | .apply _ => true) :=
  ⟨List.countP_append .., List.countP_append ..⟩

private def DFSInv (n : ℕ) (gates : List (Boolean.Op × List ℕ)) (st : DFSState) : Prop :=
  st.visited.length = gates.length ∧
  st.nextIdx = countSome st.visited ∧
  st.instrs.countP (fun | .push _ => false | .apply _ => true) = st.nextIdx ∧
  (∀ ins ∈ st.instrs, ∀ w, ins = .push w → w < n + st.nextIdx) ∧
  (∀ j < gates.length, ∀ idx, st.visited.getD j none = some idx → idx < st.nextIdx)

private lemma dfsInv_init (n : ℕ) (gates : List (Boolean.Op × List ℕ)) :
    DFSInv n gates ⟨List.replicate gates.length none, 0, []⟩ := by
  refine ⟨List.length_replicate, (countSome_replicate_none _).symm, rfl,
    fun _ h => by simp at h, fun j _ idx h => ?_⟩
  rw [List.getD_eq_getElem?_getD] at h
  by_cases hj : j < gates.length
  · simp [hj] at h
  · rw [List.getElem?_eq_none (by simp; omega)] at h; simp at h

private def DFSSemInv (n : ℕ) (gates : List (Boolean.Op × List ℕ)) (x : List Bool)
    (st : DFSState) : Prop :=
  let trace := evalCode Boolean.interpretation false x gates
  let saved := (st.instrs.foldl execStackInstr (x, [])).1
  saved.length = n + st.nextIdx ∧
  (∀ i < n, saved.getD i false = x.getD i false) ∧
  (∀ j < gates.length, ∀ idx, st.visited.getD j none = some idx →
    saved.getD (n + idx) false = trace.getD (n + j) false)

private lemma evalCode_length_eq (x : List Bool) (gates : List (Boolean.Op × List ℕ)) :
    (evalCode Boolean.interpretation false x gates).length = x.length + gates.length := by
  induction gates generalizing x with
  | nil => simp [evalCode]
  | cons g gs ih =>
    change (evalCode Boolean.interpretation false (x ++ [_]) gs).length = _
    rw [ih, List.length_append, List.length_singleton, List.length_cons]; omega

private lemma evalCode_getD_prefix (x : List Bool) (gates : List (Boolean.Op × List ℕ))
    {i : ℕ} (hi : i < x.length) :
    (evalCode Boolean.interpretation false x gates).getD i false = x.getD i false := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (evalCode Boolean.interpretation false (x ++ [_]) gs).getD i false = _
    rw [ih _ (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma evalCode_getD_gate (x : List Bool) (gates : List (Boolean.Op × List ℕ))
    (hisCode : Program.IsCodeFrom Boolean.signature x.length 0 gates)
    {j : ℕ} (hj : j < gates.length) :
    let trace := evalCode Boolean.interpretation false x gates
    let g := gates[j]
    trace.getD (x.length + j) false =
      Boolean.interpretation g.1 fun a => g.2[a.val]?.elim false (trace.getD · false) := by
  have hgen : ∀ (pref : List Bool) (gs : List (Boolean.Op × List ℕ)) (k : ℕ),
      pref.length = x.length + k →
      Program.IsCodeFrom Boolean.signature x.length k gs →
      ∀ r (hr : r < gs.length),
        let tr := evalCode Boolean.interpretation false pref gs
        tr.getD (x.length + k + r) false =
          Boolean.interpretation gs[r].1 fun a =>
            gs[r].2[a.val]?.elim false (tr.getD · false) := by
    intro pref gs
    induction gs generalizing pref with
    | nil => intro _ _ _ r hr; simp at hr
    | cons g gs ih =>
      intro k hpref hcode r hr
      rcases r with _ | r
      · dsimp only [List.getElem_cons_zero]
        have hstep : evalCode Boolean.interpretation false pref (g :: gs) =
            evalCode Boolean.interpretation false
              (pref ++ [Boolean.interpretation g.1 fun a =>
                g.2[a.val]?.elim false (pref.getD · false)]) gs := rfl
        rw [hstep, evalCode_getD_prefix _ gs (by simp; omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        have hsub : x.length + k + 0 - pref.length = 0 := by omega
        rw [hsub]
        simp only [List.getElem?_cons_zero, Option.getD_some]
        congr 1; funext a
        cases harg : g.2[a.val]? with
        | none => rfl
        | some wi =>
          simp only [Option.elim_some]
          have hmem : wi ∈ g.2 := List.mem_of_getElem? harg
          have hlt : wi < pref.length := by have := hcode.1.2 wi hmem; omega
          rw [evalCode_getD_prefix _ gs (by simp; omega), List.getD_eq_getElem?_getD,
            List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      · have hstep : evalCode Boolean.interpretation false pref (g :: gs) =
            evalCode Boolean.interpretation false
              (pref ++ [Boolean.interpretation g.1 fun a =>
                g.2[a.val]?.elim false (pref.getD · false)]) gs := rfl
        have hpref' : (pref ++ [Boolean.interpretation g.1 fun a =>
            g.2[a.val]?.elim false (pref.getD · false)]).length = x.length + (k + 1) := by
          simp; omega
        have hrec := ih _ (k + 1) hpref' hcode.2 r (by simp at hr; omega)
        rw [hstep]
        simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 r] using hrec
  simpa using hgen x gates 0 (by simp) hisCode j hj

private lemma list_getD_set_eq {α : Type*} (l : List α) (j : ℕ) (v d : α) (hj : j < l.length) :
    (l.set j v).getD j d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hj, Option.getD_some]

private lemma list_getD_set_ne {α : Type*} (l : List α) {i j : ℕ} (v d : α) (hne : i ≠ j) :
    (l.set j v).getD i d = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm, List.getD_eq_getElem?_getD]

private lemma execStackInstr_append_push (saved stack : List Bool) (w : ℕ) :
    execStackInstr (saved, stack) (.push w) = (saved, saved.getD w false :: stack) := rfl

private lemma interpretation_const (c : Bool) (x : Fin 0 → Bool) :
    Boolean.interpretation (.const c) x = c := rfl

private lemma interpretation_not (x : Fin 1 → Bool) :
    Boolean.interpretation .not x = !x 0 := rfl

private lemma interpretation_and (x : Fin 2 → Bool) :
    Boolean.interpretation .and x = (x 0 && x 1) := rfl

private lemma interpretation_or (x : Fin 2 → Bool) :
    Boolean.interpretation .or x = (x 0 || x 1) := rfl

private lemma dfsVisit_spec (n : ℕ) (gates : List (Boolean.Op × List ℕ))
    (hisCode : Program.IsCodeFrom Boolean.signature n 0 gates) :
    ∀ (w : ℕ), w < n + gates.length →
    ∀ (st : DFSState), DFSInv n gates st →
      let st' := dfsVisit n gates w st
      DFSInv n gates st' ∧
      (∀ j < gates.length, ∀ idx, st.visited.getD j none = some idx →
        st'.visited.getD j none = some idx) ∧
      (∀ j < gates.length, w < n + j → st'.visited.getD j none = st.visited.getD j none) ∧
      (∃ extra : List StackInstr, st'.instrs = st.instrs ++ extra ∧
        extra.countP (fun | .push _ => true | .apply _ => false) ≤
          extra.countP (fun | .push _ => false | .apply _ => true) + 1) ∧
      (∀ x : List Bool, x.length = n → DFSSemInv n gates x st →
        let r0 := st.instrs.foldl execStackInstr (x, [])
        let r1 := st'.instrs.foldl execStackInstr (x, [])
        DFSSemInv n gates x st' ∧
        (∀ i < r0.1.length, r1.1.getD i false = r0.1.getD i false) ∧
        r1.2 = (evalCode Boolean.interpretation false x gates).getD w false :: r0.2) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw st hinv
    obtain ⟨hvLen, hnext, happCnt, hpushBd, hidxBd⟩ := hinv
    unfold dfsVisit
    by_cases hwn : w < n
    · simp only [hwn, ↓reduceIte]
      refine ⟨⟨hvLen, hnext, by simp [happCnt], ?_, hidxBd⟩, fun _ _ _ h => h,
        fun _ _ _ => trivial, ⟨[.push w], rfl, by simp⟩, fun x hxn hsem => ?_⟩
      · intro ins hins u hu
        simp only [List.mem_append, List.mem_singleton] at hins
        rcases hins with h | rfl
        · exact hpushBd ins h u hu
        · cases hu; omega
      · obtain ⟨hsLen, hsPref, hsVis⟩ := hsem
        refine ⟨?_, fun _ _ => by simp [List.foldl_append, execStackInstr], ?_⟩
        · refine ⟨by simp [List.foldl_append, execStackInstr, hsLen],
            fun i hi => by simpa [List.foldl_append, execStackInstr] using hsPref i hi,
            fun j hj idx h => by simpa [List.foldl_append, execStackInstr] using hsVis j hj idx h⟩
        · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, execStackInstr]
          rw [hsPref w hwn, evalCode_getD_prefix x gates (by omega)]
    · simp only [hwn, ↓reduceIte]
      set j := w - n
      have hj : j < gates.length := by omega
      cases hvis : st.visited.getD j none with
      | some idx =>
        dsimp only
        have hidx_lt : idx < st.nextIdx := hidxBd j hj idx hvis
        refine ⟨⟨hvLen, hnext, by simp [happCnt], ?_, hidxBd⟩, fun _ _ _ h => h,
          fun _ _ _ => rfl, ⟨[.push (n + idx)], rfl, by simp⟩, fun x hxn hsem => ?_⟩
        · intro ins hins u hu
          simp only [List.mem_append, List.mem_singleton] at hins
          rcases hins with h | rfl
          · exact hpushBd ins h u hu
          · cases hu; dsimp only; omega
        · obtain ⟨hsLen, hsPref, hsVis⟩ := hsem
          refine ⟨⟨by simp [List.foldl_append, execStackInstr, hsLen],
            fun i hi => by simpa [List.foldl_append, execStackInstr] using hsPref i hi,
            fun j' hj' idx' h => by
              simpa [List.foldl_append, execStackInstr] using hsVis j' hj' idx' h⟩,
            fun _ _ => by simp [List.foldl_append, execStackInstr], ?_⟩
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, execStackInstr]
          rw [hsVis j hj idx hvis, show n + j = w by omega]
      | none =>
        dsimp only
        have hg_eq : gates.getD j (.const false, []) = gates[j] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        obtain ⟨harity, hwires⟩ := hisCode.getElem j hj
        have hfinish : ∀ (st1 : DFSState) (e1 : List StackInstr) (hinv1 : DFSInv n gates st1)
            (hmono1 : ∀ j' < gates.length, ∀ idx, st.visited.getD j' none = some idx →
              st1.visited.getD j' none = some idx)
            (hhi1 : ∀ j' < gates.length, w < n + j' →
              st1.visited.getD j' none = st.visited.getD j' none)
            (hvis_j : st1.visited.getD j none = none)
            (hex1 : st1.instrs = st.instrs ++ e1)
            (hcnt1 : e1.countP (fun | .push _ => true | .apply _ => false) ≤
              e1.countP (fun | .push _ => false | .apply _ => true) + 2)
            (hsem1 : ∀ x : List Bool, x.length = n → DFSSemInv n gates x st →
              let r0 := st.instrs.foldl execStackInstr (x, [])
              let r1 := st1.instrs.foldl execStackInstr (x, [])
              let r2 := execStackInstr r1 (.apply (gates.getD j (.const false, [])).1)
              DFSSemInv n gates x st1 ∧
              (∀ i < r0.1.length, r1.1.getD i false = r0.1.getD i false) ∧
              r2.1 = r1.1 ++ [(evalCode Boolean.interpretation false x gates).getD w false] ∧
              r2.2 = (evalCode Boolean.interpretation false x gates).getD w false :: r0.2),
            let st2 : DFSState :=
              { visited := st1.visited.set j (some st1.nextIdx)
                nextIdx := st1.nextIdx + 1
                instrs := st1.instrs ++ [.apply (gates.getD j (.const false, [])).1] }
            DFSInv n gates st2 ∧
            (∀ j' < gates.length, ∀ idx, st.visited.getD j' none = some idx →
              st2.visited.getD j' none = some idx) ∧
            (∀ j' < gates.length, w < n + j' →
              st2.visited.getD j' none = st.visited.getD j' none) ∧
            (∃ extra : List StackInstr, st2.instrs = st.instrs ++ extra ∧
              extra.countP (fun | .push _ => true | .apply _ => false) ≤
                extra.countP (fun | .push _ => false | .apply _ => true) + 1) ∧
            (∀ x : List Bool, x.length = n → DFSSemInv n gates x st →
              let r0 := st.instrs.foldl execStackInstr (x, [])
              let r2 := st2.instrs.foldl execStackInstr (x, [])
              DFSSemInv n gates x st2 ∧
              (∀ i < r0.1.length, r2.1.getD i false = r0.1.getD i false) ∧
              r2.2 = (evalCode Boolean.interpretation false x gates).getD w false :: r0.2) := by
          intro st1 e1 hinv1 hmono1 hhi1 hvis_j hex1 hcnt1 hsem1
          obtain ⟨hv1, hn1, ha1, hp1, hi1⟩ := hinv1
          have hj1 : j < st1.visited.length := by omega
          refine ⟨⟨by simp [hv1], by rw [countSome_set_none hj1 hvis_j, hn1],
            by simp [ha1], ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
          · intro ins hins u hu
            simp only [List.mem_append, List.mem_singleton] at hins
            rcases hins with h | rfl
            · exact (hp1 ins h u hu).trans (Nat.lt_succ_self _)
            · cases hu
          · intro j' hj' idx hget
            by_cases hjj : j' = j
            · subst hjj; rw [list_getD_set_eq _ _ _ _ hj1] at hget
              cases hget; exact Nat.lt_succ_self _
            · rw [list_getD_set_ne _ _ _ hjj] at hget
              exact (hi1 j' hj' idx hget).trans (Nat.lt_succ_self _)
          · intro j' hj' idx hget
            have hne : j' ≠ j := fun h => by subst h; rw [hvis] at hget; cases hget
            rw [list_getD_set_ne _ _ _ hne]
            exact hmono1 j' hj' idx hget
          · intro j' hj' hlt
            have hne : j' ≠ j := by omega
            rw [list_getD_set_ne _ _ _ hne]
            exact hhi1 j' hj' hlt
          · refine ⟨e1 ++ [StackInstr.apply (gates.getD j (.const false, [])).1],
              by rw [hex1, List.append_assoc], ?_⟩
            simp only [List.countP_append, List.countP_cons, List.countP_nil,
              Bool.false_eq_true, ↓reduceIte]
            omega
          · intro x hxn hsem
            obtain ⟨hs1, hpref1, hr2_1, hr2_2⟩ := hsem1 x hxn hsem
            obtain ⟨hs1Len, hs1Pref, hs1Vis⟩ := hs1
            have hr2_eq : (st1.instrs ++
                [StackInstr.apply (gates.getD j (.const false, [])).1]).foldl
                execStackInstr (x, []) =
                execStackInstr (st1.instrs.foldl execStackInstr (x, []))
                  (.apply (gates.getD j (.const false, [])).1) := by
              simp [List.foldl_append]
            refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
            · rw [hr2_eq, hr2_1, List.length_append, List.length_singleton, hs1Len]
              dsimp only; omega
            · intro i hi
              rw [hr2_eq, hr2_1]
              have hlt : i < (st1.instrs.foldl execStackInstr (x, [])).1.length := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                ← List.getD_eq_getElem?_getD]
              exact hs1Pref i hi
            · intro j' hj' idx hget
              rw [hr2_eq, hr2_1]
              by_cases hjj : j' = j
              · subst hjj
                rw [list_getD_set_eq _ _ _ _ hj1] at hget
                cases hget
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
                have hsub : n + st1.nextIdx -
                    (st1.instrs.foldl execStackInstr (x, [])).1.length = 0 := by omega
                rw [hsub]
                simp [show n + j = w by omega]
              · rw [list_getD_set_ne _ _ _ hjj] at hget
                have hidx_lt : idx < st1.nextIdx := hi1 j' hj' idx hget
                have hlt : n + idx < (st1.instrs.foldl execStackInstr (x, [])).1.length := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                  ← List.getD_eq_getElem?_getD]
                exact hs1Vis j' hj' idx hget
            · intro i hi
              rw [hr2_eq, hr2_1]
              have hlt : i < (st1.instrs.foldl execStackInstr (x, [])).1.length := by
                have h0len : (st.instrs.foldl execStackInstr (x, [])).1.length = n + st.nextIdx :=
                  hsem.1
                have hle : st.nextIdx ≤ st1.nextIdx := by
                  have := congrArg (List.countP (fun | .push _ => false | .apply _ => true)) hex1
                  rw [List.countP_append, happCnt, ha1] at this; omega
                omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                ← List.getD_eq_getElem?_getD]
              exact hpref1 i hi
            · rw [hr2_eq]; exact hr2_2
        have hgate_eval : ∀ x : List Bool, x.length = n →
            (evalCode Boolean.interpretation false x gates).getD w false =
              Boolean.interpretation gates[j].1 fun a =>
                gates[j].2[a.val]?.elim false
                  ((evalCode Boolean.interpretation false x gates).getD · false) := by
          intro x hxn
          have h := evalCode_getD_gate x gates (by rwa [hxn]) hj
          rwa [hxn, show n + j = w by omega] at h
        cases hop : (gates.getD j (.const false, [])).1 with
        | const c =>
          dsimp only; rw [← hop]
          refine hfinish st [] ⟨hvLen, hnext, happCnt, hpushBd, hidxBd⟩
            (fun _ _ _ h => h) (fun _ _ _ => rfl) hvis (by simp) (by simp) fun x hxn hsem => ?_
          have hge := hgate_eval x hxn
          have hop' : gates[j].1 = .const c := by rwa [hg_eq] at hop
          rw [hop'] at hge
          exact ⟨hsem, fun _ _ => rfl,
            by rw [hop, hge]; simp [execStackInstr, interpretation_const],
            by rw [hop, hge]; simp [execStackInstr, interpretation_const]⟩
        | not =>
          dsimp only
          have hop' : gates[j].1 = .not := by rwa [hg_eq] at hop
          have hlen1 : gates[j].2.length = 1 := by rw [harity, hop']
          set a0 := (gates.getD j (.const false, [])).2.getD 0 0
          have ha0_eq : gates[j].2[0]? = some a0 := by
            have h0 : 0 < gates[j].2.length := by omega
            rw [List.getElem?_eq_getElem h0]
            simp only [a0, hg_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
              Option.getD_some]
          have ha0_lt : a0 < w := by
            have := hwires a0 (List.mem_of_getElem? ha0_eq); omega
          obtain ⟨hinv1, hmono1, hhi1, ⟨e1, hex1, hcnt1⟩, hsem1⟩ :=
            ih a0 ha0_lt (by omega) st ⟨hvLen, hnext, happCnt, hpushBd, hidxBd⟩
          have hvis_j : (dfsVisit n gates a0 st).visited.getD j none = none :=
            (hhi1 j hj (by omega)).trans hvis
          simp only [ha0_lt, ↓reduceDIte]; rw [← hop]
          refine hfinish (dfsVisit n gates a0 st) e1 hinv1 hmono1
            (fun j' hj' hlt => hhi1 j' hj' (by omega)) hvis_j hex1 (by omega)
            fun x hxn hsem => ?_
          obtain ⟨hs1, hp1, hstk1⟩ := hsem1 x hxn hsem
          have hge := hgate_eval x hxn
          rw [hop'] at hge
          simp only [interpretation_not, Fin.val_zero, ha0_eq, Option.elim_some] at hge
          exact ⟨hs1, hp1, by rw [hop, hge]; simp [execStackInstr, hstk1],
            by rw [hop, hge]; simp [execStackInstr, hstk1]⟩
        | and =>
          dsimp only
          have hop' : gates[j].1 = .and := by rwa [hg_eq] at hop
          have hlen2 : gates[j].2.length = 2 := by rw [harity, hop']
          set a0 := (gates.getD j (.const false, [])).2.getD 0 0
          set a1 := (gates.getD j (.const false, [])).2.getD 1 0
          have ha0_eq : gates[j].2[0]? = some a0 := by
            have h0 : 0 < gates[j].2.length := by omega
            rw [List.getElem?_eq_getElem h0]
            simp only [a0, hg_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
              Option.getD_some]
          have ha1_eq : gates[j].2[1]? = some a1 := by
            have h1 : 1 < gates[j].2.length := by omega
            rw [List.getElem?_eq_getElem h1]
            simp only [a1, hg_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
              Option.getD_some]
          have ha0_lt : a0 < w := by
            have := hwires a0 (List.mem_of_getElem? ha0_eq); omega
          have ha1_lt : a1 < w := by
            have := hwires a1 (List.mem_of_getElem? ha1_eq); omega
          obtain ⟨hinv1, hmono1, hhi1, ⟨e1, hex1, hcnt1⟩, hsem1⟩ :=
            ih a0 ha0_lt (by omega) st ⟨hvLen, hnext, happCnt, hpushBd, hidxBd⟩
          obtain ⟨hinv2, hmono2, hhi2, ⟨e2, hex2, hcnt2⟩, hsem2⟩ :=
            ih a1 ha1_lt (by omega) (dfsVisit n gates a0 st) hinv1
          have hvis_j : (dfsVisit n gates a1 (dfsVisit n gates a0 st)).visited.getD j none = none :=
            (hhi2 j hj (by omega)).trans ((hhi1 j hj (by omega)).trans hvis)
          simp only [ha0_lt, ha1_lt, ↓reduceDIte]; rw [← hop]
          refine hfinish (dfsVisit n gates a1 (dfsVisit n gates a0 st)) (e1 ++ e2) hinv2
            (fun j' hj' idx h => hmono2 j' hj' idx (hmono1 j' hj' idx h))
            (fun j' hj' hlt => (hhi2 j' hj' (by omega)).trans (hhi1 j' hj' (by omega)))
            hvis_j (by rw [hex2, hex1, List.append_assoc])
            (by simp only [List.countP_append]; omega)
            fun x hxn hsem => ?_
          obtain ⟨hs1, hp1, hstk1⟩ := hsem1 x hxn hsem
          obtain ⟨hs2, hp2, hstk2⟩ := hsem2 x hxn hs1
          have hge := hgate_eval x hxn
          rw [hop'] at hge
          simp only [interpretation_and, Fin.val_zero, Fin.val_one, ha0_eq, ha1_eq,
            Option.elim_some] at hge
          have hp12 : ∀ i < (st.instrs.foldl execStackInstr (x, [])).1.length,
              ((dfsVisit n gates a1 (dfsVisit n gates a0 st)).instrs.foldl
                execStackInstr (x, [])).1.getD i false =
                (st.instrs.foldl execStackInstr (x, [])).1.getD i false := by
            intro i hi
            have hle1 : st.nextIdx ≤ (dfsVisit n gates a0 st).nextIdx := by
              have := congrArg (List.countP (fun | .push _ => false | .apply _ => true)) hex1
              rw [List.countP_append, happCnt, hinv1.2.2.1] at this; omega
            have hi1 : i < ((dfsVisit n gates a0 st).instrs.foldl
                execStackInstr (x, [])).1.length := by have := hsem.1; have := hs1.1; omega
            exact (hp2 i hi1).trans (hp1 i hi)
          exact ⟨hs2, hp12,
            by rw [hop, hge]; simp [execStackInstr, hstk2, hstk1],
            by rw [hop, hge]; simp [execStackInstr, hstk2, hstk1]⟩
        | or =>
          dsimp only
          have hop' : gates[j].1 = .or := by rwa [hg_eq] at hop
          have hlen2 : gates[j].2.length = 2 := by rw [harity, hop']
          set a0 := (gates.getD j (.const false, [])).2.getD 0 0
          set a1 := (gates.getD j (.const false, [])).2.getD 1 0
          have ha0_eq : gates[j].2[0]? = some a0 := by
            have h0 : 0 < gates[j].2.length := by omega
            rw [List.getElem?_eq_getElem h0]
            simp only [a0, hg_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
              Option.getD_some]
          have ha1_eq : gates[j].2[1]? = some a1 := by
            have h1 : 1 < gates[j].2.length := by omega
            rw [List.getElem?_eq_getElem h1]
            simp only [a1, hg_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
              Option.getD_some]
          have ha0_lt : a0 < w := by
            have := hwires a0 (List.mem_of_getElem? ha0_eq); omega
          have ha1_lt : a1 < w := by
            have := hwires a1 (List.mem_of_getElem? ha1_eq); omega
          obtain ⟨hinv1, hmono1, hhi1, ⟨e1, hex1, hcnt1⟩, hsem1⟩ :=
            ih a0 ha0_lt (by omega) st ⟨hvLen, hnext, happCnt, hpushBd, hidxBd⟩
          obtain ⟨hinv2, hmono2, hhi2, ⟨e2, hex2, hcnt2⟩, hsem2⟩ :=
            ih a1 ha1_lt (by omega) (dfsVisit n gates a0 st) hinv1
          have hvis_j : (dfsVisit n gates a1 (dfsVisit n gates a0 st)).visited.getD j none = none :=
            (hhi2 j hj (by omega)).trans ((hhi1 j hj (by omega)).trans hvis)
          simp only [ha0_lt, ha1_lt, ↓reduceDIte]; rw [← hop]
          refine hfinish (dfsVisit n gates a1 (dfsVisit n gates a0 st)) (e1 ++ e2) hinv2
            (fun j' hj' idx h => hmono2 j' hj' idx (hmono1 j' hj' idx h))
            (fun j' hj' hlt => (hhi2 j' hj' (by omega)).trans (hhi1 j' hj' (by omega)))
            hvis_j (by rw [hex2, hex1, List.append_assoc])
            (by simp only [List.countP_append]; omega)
            fun x hxn hsem => ?_
          obtain ⟨hs1, hp1, hstk1⟩ := hsem1 x hxn hsem
          obtain ⟨hs2, hp2, hstk2⟩ := hsem2 x hxn hs1
          have hge := hgate_eval x hxn
          rw [hop'] at hge
          simp only [interpretation_or, Fin.val_zero, Fin.val_one, ha0_eq, ha1_eq,
            Option.elim_some] at hge
          have hp12 : ∀ i < (st.instrs.foldl execStackInstr (x, [])).1.length,
              ((dfsVisit n gates a1 (dfsVisit n gates a0 st)).instrs.foldl
                execStackInstr (x, [])).1.getD i false =
                (st.instrs.foldl execStackInstr (x, [])).1.getD i false := by
            intro i hi
            have hle1 : st.nextIdx ≤ (dfsVisit n gates a0 st).nextIdx := by
              have := congrArg (List.countP (fun | .push _ => false | .apply _ => true)) hex1
              rw [List.countP_append, happCnt, hinv1.2.2.1] at this; omega
            have hi1 : i < ((dfsVisit n gates a0 st).instrs.foldl
                execStackInstr (x, [])).1.length := by have := hsem.1; have := hs1.1; omega
            exact (hp2 i hi1).trans (hp1 i hi)
          exact ⟨hs2, hp12,
            by rw [hop, hge]; simp [execStackInstr, hstk2, hstk1],
            by rw [hop, hge]; simp [execStackInstr, hstk2, hstk1]⟩

/-- Wire bit width used by the Frandsen–Miltersen stack-program encoding at input length `n`:
`Nat.clog 2 (n + 2 ^ n / n)`. -/
@[expose] def stackWireWidth (n : ℕ) : ℕ :=
  Nat.clog 2 (n + 2 ^ n / n)

/-- Upper bound `stackWireWidth n ≤ n + 1` for all `n`. -/
theorem stackWireWidth_le (n : ℕ) : stackWireWidth n ≤ n + 1 := by
  unfold stackWireWidth
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · decide
  · have hdiv : 2 ^ n / n ≤ 2 ^ n := Nat.div_le_self _ _
    have hn : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    rw [pow_succ']
    omega

/-- Bit-length characterization of `stackWireWidth n`. -/
theorem stackWireWidth_eq_ite_length_bits (n : ℕ) :
    stackWireWidth n =
      if n + 2 ^ n / n ≤ 1 then 0 else (n + 2 ^ n / n - 1).bits.length := by
  unfold stackWireWidth
  set k := n + 2 ^ n / n
  split_ifs with hk
  · interval_cases k <;> decide
  · have hkm : 0 < k - 1 := by omega
    have hbits : (k - 1).bits.length = Nat.log 2 (k - 1) + 1 := by
      have hle : ∀ m : ℕ, m.bits.length ≤ Nat.log 2 m + 1 := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · simp
          · rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
            · have hq : 0 < q := by omega
              rw [Nat.bit0_bits q hq.ne', List.length_cons]
              have hlog : Nat.log 2 (2 * q) = Nat.log 2 q + 1 := by
                rw [mul_comm, Nat.log_mul_base (by decide) hq.ne']
              have := ih q (by omega); omega
            · rw [Nat.bit1_bits q, List.length_cons]
              rcases Nat.eq_zero_or_pos q with rfl | hq
              · simp
              · have hlog : Nat.log 2 q + 1 ≤ Nat.log 2 (2 * q + 1) := by
                  rw [← Nat.log_mul_base (by decide) hq.ne', mul_comm]
                  exact Nat.log_mono_right (by omega)
                have := ih q (by omega); omega
      have h1 := hle (k - 1)
      have h2 : k - 1 < 2 ^ (k - 1).bits.length := by
        have := natOfFixedBits_lt_two_pow (k - 1).bits
        rwa [natOfFixedBits_bits] at this
      have h3 := Nat.log_lt_of_lt_pow hkm.ne' h2
      omega
    have hle1 : Nat.clog 2 k ≤ Nat.log 2 (k - 1) + 1 := by
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k - 1)
      omega
    have hle2 : Nat.log 2 (k - 1) + 1 ≤ Nat.clog 2 k := by
      by_contra hgt
      have hclog_le : Nat.clog 2 k ≤ Nat.log 2 (k - 1) := by omega
      have hpow : k ≤ 2 ^ Nat.log 2 (k - 1) :=
        (Nat.le_pow_clog (by decide) k).trans (Nat.pow_le_pow_right (by decide) hclog_le)
      have hpow2 : 2 ^ Nat.log 2 (k - 1) ≤ k - 1 := Nat.pow_log_le_self 2 hkm.ne'
      omega
    omega

/-- **Exact Frandsen–Miltersen bit budget**: for all `n ≥ 256`, every size-`(2 ^ n / n)` circuit
stack program fits inside `2 ^ n - 1` bits. -/
theorem stackBits_budget_lt_two_pow {n : ℕ} (hn : 256 ≤ n) :
    (2 ^ n / n + 1) * (5 + stackWireWidth n) ≤ 2 ^ n - 1 := by
  have hnsq : n * n ≤ 2 ^ n := by
    have haux : ∀ m : ℕ, 4 ≤ m → m * m ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le (show 4 ≤ m + 1 from hm) with h4 | hgt
        · obtain rfl : m = 3 := by omega
          decide
        · have := ih (by omega)
          rw [pow_succ']
          nlinarith
    exact haux n (by omega)
  have hn_le_s : n ≤ 2 ^ n / n := (Nat.le_div_iff_mul_le (by omega)).mpr hnsq
  have hs_le : 2 ^ n / n ≤ 2 ^ (n - 8) := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have h256 : 256 * 2 ^ (n - 8) = 2 ^ n := by
      rw [show 256 = 2 ^ 8 by decide, ← pow_add, show 8 + (n - 8) = n by omega]
    have : 256 * 2 ^ (n - 8) ≤ n * 2 ^ (n - 8) := Nat.mul_le_mul_right _ hn
    omega
  have hsum_le : n + 2 ^ n / n ≤ 2 ^ (n - 7) := by
    rw [show n - 7 = (n - 8) + 1 by omega, pow_succ']
    omega
  have hclog : stackWireWidth n ≤ n - 7 :=
    (Nat.clog_mono_right 2 hsum_le).trans_eq (Nat.clog_pow 2 (n - 7) (by decide))
  have hmul : (2 ^ n / n) * n ≤ 2 ^ n := Nat.div_mul_le_self (2 ^ n) n
  have h2s : 2 * (2 ^ n / n) ≥ n + 2 := by omega
  have hbound : (2 ^ n / n + 1) * (5 + stackWireWidth n) ≤
      (2 ^ n / n + 1) * (n - 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hexp : (2 ^ n / n + 1) * (n - 2) + 2 * (2 ^ n / n) + 2 =
      (2 ^ n / n) * n + n := by
    zify [show 2 ≤ n by omega]; ring
  omega

/-- Compile any single-output De Morgan circuit `c` on `n` inputs to a fixed-length
`(2 ^ n - 1)`-bit stack program. -/
def encodeCircuitStack (n : ℕ) (c : Circuit Boolean.signature n 1) : List Bool :=
  let st := dfsVisit n c.program.code (c.outputs 0).toNat
    ⟨List.replicate c.program.code.length none, 0, []⟩
  let raw := encodeStackInstrs (stackWireWidth n) st.instrs
  (raw ++ List.replicate (2 ^ n - 1) false).take (2 ^ n - 1)

/-- `encodeCircuitStack n c` always has exact bit length `2 ^ n - 1`. -/
@[simp] theorem length_encodeCircuitStack (n : ℕ) (c : Circuit Boolean.signature n 1) :
    (encodeCircuitStack n c).length = 2 ^ n - 1 := by
  simp only [encodeCircuitStack, List.length_take, List.length_append, List.length_replicate]
  omega

private lemma length_encodeStackInstrs (b : ℕ) (instrs : List StackInstr) :
    (encodeStackInstrs b instrs).length =
      4 * instrs.countP (fun | .push _ => false | .apply _ => true) +
      (1 + b) * instrs.countP (fun | .push _ => true | .apply _ => false) + 4 := by
  unfold encodeStackInstrs
  rw [List.length_append]
  have h4 : ([false, true, true, true] : List Bool).length = 4 := rfl
  rw [h4]
  congr 1
  induction instrs with
  | nil => simp
  | cons ins instrs ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    cases ins with
    | push w =>
      simp only [encodeStackInstr, List.length_cons, length_fixedBits, List.countP_cons,
        ↓reduceIte, Bool.false_eq_true]
      ring
    | apply op =>
      simp only [encodeStackInstr, List.length_cons, length_encodeOpBits, List.countP_cons,
        ↓reduceIte, Bool.false_eq_true]
      ring

/-- **Correctness of Frandsen–Miltersen stack-program encoding**: for every `n ≥ 256` and every
single-output De Morgan circuit `c` on `n` inputs with `c.size ≤ 2 ^ n / n`, evaluating
`encodeCircuitStack n c` on `List.ofFn x` recovers `c.eval Boolean.interpretation x 0`. -/
theorem evalStackBits_encodeCircuitStack {n : ℕ} (hn : 256 ≤ n)
    (c : Circuit Boolean.signature n 1) (hsize : c.size ≤ 2 ^ n / n) (x : Fin n → Bool) :
    evalStackBits (stackWireWidth n) (encodeCircuitStack n c) (List.ofFn x) =
      c.eval Boolean.interpretation x 0 := by
  have hisCode : Program.IsCodeFrom Boolean.signature n 0 c.program.code :=
    Program.isSome_ofCode_iff.mp (by rw [Program.ofCode_code]; rfl)
  have hcodeLen : c.program.code.length = c.size := Program.length_code c.program
  have houtLt : (c.outputs 0).toNat < n + c.program.code.length := by
    rw [hcodeLen]; exact Wire.toNat_lt (c.outputs 0)
  set init : DFSState := ⟨List.replicate c.program.code.length none, 0, []⟩
  set st := dfsVisit n c.program.code (c.outputs 0).toNat init
  obtain ⟨hinv, _, _, ⟨extra, hex, hcnt⟩, hsem⟩ :=
    dfsVisit_spec n c.program.code hisCode (c.outputs 0).toNat houtLt init
      (dfsInv_init n c.program.code)
  have hst_instrs : st.instrs = extra := by simpa [init] using hex
  have hnext_le : st.nextIdx ≤ c.size := by
    have := countSome_le_length st.visited
    have h1 : st.visited.length = c.program.code.length := hinv.1
    have h2 : st.nextIdx = countSome st.visited := hinv.2.1
    omega
  have happ_le : st.instrs.countP (fun | .push _ => false | .apply _ => true) ≤ 2 ^ n / n := by
    have h3 : st.instrs.countP (fun | .push _ => false | .apply _ => true) = st.nextIdx :=
      hinv.2.2.1
    omega
  have hpush_le : st.instrs.countP (fun | .push _ => true | .apply _ => false) ≤ 2 ^ n / n + 1 := by
    rw [hst_instrs]; rw [hst_instrs] at happ_le; omega
  have hraw_len : (encodeStackInstrs (stackWireWidth n) st.instrs).length ≤ 2 ^ n - 1 := by
    rw [length_encodeStackInstrs]
    have hbud := stackBits_budget_lt_two_pow hn
    have h1 : 4 * st.instrs.countP (fun | .push _ => false | .apply _ => true) +
        (1 + stackWireWidth n) * st.instrs.countP (fun | .push _ => true | .apply _ => false) + 4 ≤
        (2 ^ n / n + 1) * (5 + stackWireWidth n) := by
      have hm1 : (1 + stackWireWidth n) *
          st.instrs.countP (fun | .push _ => true | .apply _ => false) ≤
          (1 + stackWireWidth n) * (2 ^ n / n + 1) := Nat.mul_le_mul_left _ hpush_le
      nlinarith
    exact h1.trans hbud
  have hlen_instrs_le : st.instrs.length + 1 ≤ 2 ^ n - 1 := by
    have htotal : st.instrs.length =
        st.instrs.countP (fun | .push _ => true | .apply _ => false) +
        st.instrs.countP (fun | .push _ => false | .apply _ => true) := by
      clear hraw_len hpush_le happ_le hcnt hex hst_instrs hinv hsem
      induction st.instrs with
      | nil => simp
      | cons ins l ih =>
        cases ins <;> simp [ih] <;> omega
    have hraw_ge : st.instrs.length + 4 ≤
        (encodeStackInstrs (stackWireWidth n) st.instrs).length := by
      rw [length_encodeStackInstrs, htotal]; nlinarith
    omega
  have henc_eq : encodeCircuitStack n c =
      encodeStackInstrs (stackWireWidth n) st.instrs ++
        List.replicate (2 ^ n - 1 - (encodeStackInstrs (stackWireWidth n) st.instrs).length)
          false := by
    simp only [encodeCircuitStack, st, init, List.take_append,
      List.take_of_length_le hraw_len, List.take_replicate]
    congr 2; omega
  have hvalid : ∀ ins ∈ st.instrs, ∀ w, ins = .push w → w < 2 ^ stackWireWidth n := by
    intro ins hins w hw
    have hlt : w < n + st.nextIdx := hinv.2.2.2.1 ins hins w hw
    have hpow : n + 2 ^ n / n ≤ 2 ^ stackWireWidth n := Nat.le_pow_clog (by decide) _
    omega
  have hsemInit : DFSSemInv n c.program.code (List.ofFn x) init := by
    refine ⟨by simp [init], fun _ _ => rfl, fun j _ idx h => ?_⟩
    rw [List.getD_eq_getElem?_getD] at h
    by_cases hj : j < c.program.code.length
    · simp [init, hj] at h
    · rw [List.getElem?_eq_none (by simp [init]; omega)] at h; simp at h
  obtain ⟨_, _, hstk⟩ := hsem (List.ofFn x) (List.length_ofFn) hsemInit
  unfold evalStackBits
  rw [length_encodeCircuitStack, henc_eq,
    iterate_evalStackBitStep_encodeStackInstrs _ st.instrs _ (List.ofFn x) [] (2 ^ n - 1)
      hlen_instrs_le hvalid]
  change (st.instrs.foldl execStackInstr (List.ofFn x, [])).2.headD false = _
  rw [hstk, List.headD_cons]
  exact (Circuit.eval_eq_evalOutput c x 0).symm

/-! ### Multi-tape Turing machine complexity of stack-program evaluation -/

private lemma length_encList_bool_stk (l : List Bool) :
    (encList encBool l).length = 3 * l.length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a l ih =>
    rw [encList_cons, List.length_append, length_frame, encBool_apply, List.length_singleton, ih,
      List.length_cons]
    omega

private lemma evalStackBitStep_bounds (st : ((List Bool × List Bool) × List Bool) × ℕ) :
    (evalStackBitStep st).1.1.1.length ≤ st.1.1.1.length ∧
    (evalStackBitStep st).1.1.2.length ≤ st.1.1.2.length + 1 ∧
    (evalStackBitStep st).1.2.length ≤ st.1.2.length + 1 ∧
    (evalStackBitStep st).2 = st.2 := by
  generalize hr : evalStackBitStep st = r
  unfold evalStackBitStep at hr
  dsimp only at hr
  split_ifs at hr <;> subst hr <;> simp [List.length_drop] <;> omega

private lemma iterate_evalStackBitStep_bounds (k : ℕ)
    (st : ((List Bool × List Bool) × List Bool) × ℕ) :
    (evalStackBitStep^[k] st).1.1.1.length ≤ st.1.1.1.length ∧
    (evalStackBitStep^[k] st).1.1.2.length ≤ st.1.1.2.length + k ∧
    (evalStackBitStep^[k] st).1.2.length ≤ st.1.2.length + k ∧
    (evalStackBitStep^[k] st).2 = st.2 := by
  induction k generalizing st with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2, h3, h4⟩ := evalStackBitStep_bounds st
    obtain ⟨k1, k2, k3, k4⟩ := ih (evalStackBitStep st)
    omega

private abbrev encStackState : ((List Bool × List Bool) × List Bool) × ℕ ↪ List Bool :=
  encPair (encPair (encPair (encList encBool) (encList encBool)) (encList encBool)) encUnary

private lemma length_encNat_le_log_add_one (n : ℕ) :
    (encNat n).length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [encNat_apply]
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk : 0 < k := by omega
        rw [encNat_apply, Nat.bit0_bits k hk.ne', List.length_cons]
        have hih := ih k (by omega)
        have hlog : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
          rw [mul_comm, Nat.log_mul_base (by decide) hk.ne']
        rw [encNat_apply] at hih; omega
      · rw [encNat_apply, Nat.bit1_bits k, List.length_cons]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hih := ih k (by omega)
          have hlog : Nat.log 2 k + 1 ≤ Nat.log 2 (2 * k + 1) := by
            rw [← Nat.log_mul_base (by decide) hk.ne', mul_comm]
            exact Nat.log_mono_right (by omega)
          rw [encNat_apply] at hih; omega

private lemma length_encNat_natOfFixedBits_le (l : List Bool) :
    (encNat (natOfFixedBits l)).length ≤ l.length := by
  rcases Nat.eq_zero_or_pos (natOfFixedBits l) with h0 | hpos
  · simp [h0, encNat_apply]
  · have h1 := length_encNat_le_log_add_one (natOfFixedBits l)
    have h2 := Nat.log_lt_of_lt_pow hpos.ne' (natOfFixedBits_lt_two_pow l)
    omega

private theorem computableInO_evalStackBitStep :
    ComputableInO evalStackBitStep encStackState encStackState
      (fun st => st.1.1.1.length + (st.1.1.2.length + 1) * (st.2 + 1) + st.1.2.length + st.2 + 1)
      (fun st => st.1.1.1.length + st.1.1.2.length + st.1.2.length + st.2 + 1) := by
  have hid := ComputableInO.id' (encMid := encStackState)
  have htriple := ComputableInO.fst
    (encPair (encPair (encList encBool) (encList encBool)) (encList encBool)) encUnary
  have hb := ComputableInO.snd
    (encPair (encPair (encList encBool) (encList encBool)) (encList encBool)) encUnary
  have hpair := (ComputableInO.fst (encPair (encList encBool) (encList encBool))
    (encList encBool)).comp_linear htriple
  have hstk := (ComputableInO.snd (encPair (encList encBool) (encList encBool))
    (encList encBool)).comp_linear htriple
  have hrem := (ComputableInO.fst (encList encBool) (encList encBool)).comp_linear hpair
  have hsaved := (ComputableInO.snd (encList encBool) (encList encBool)).comp_linear hpair
  have hEmpty := ComputableInO.isEmpty' hrem
  have hHead := (ComputableInO.headD' (enc := encBool) false).comp_linear hrem
  have hTail := (ComputableInO.tail' (enc := encBool)).comp_linear hrem
  have hTail2 := (ComputableInO.tail' (enc := encBool)).comp_linear hTail
  have hTail3 := (ComputableInO.tail' (enc := encBool)).comp_linear hTail2
  have hb0 := (ComputableInO.headD' (enc := encBool) false).comp_linear hTail
  have hb1 := (ComputableInO.headD' (enc := encBool) false).comp_linear hTail2
  have hb2 := (ComputableInO.headD' (enc := encBool) false).comp_linear hTail3
  have h1b : ComputableInO (fun st : ((List Bool × List Bool) × List Bool) × ℕ => 1 + st.2)
      encStackState encUnary
      (fun st => (encStackState st).length) (fun st => (encStackState st).length) :=
    (ComputableInO.unarySucc'.comp_linear hb).of_enc_eq
      (g := fun st => 1 + st.2) (encC := encUnary) (fun st => by simp [Nat.add_comm])
  have hw := computableInO_natOfFixedBits.comp_linear (hTail.take' hb)
  have hval := computableInO_listBool_getD.comp (hsaved.prod hw)
  have hPush := (((hrem.drop' h1b).prod hsaved).prod
    ((ComputableInO.cons' (enc := encBool)).comp_linear (hval.prod hstk))).prod hb
  have hc4 := ComputableInO.constZero (encIn := encStackState) (encMid := encUnary) 4
  have hDrop4 := hrem.drop' hc4
  have hStkHead := (ComputableInO.headD' (enc := encBool) false).comp_linear hstk
  have hStkTail := (ComputableInO.tail' (enc := encBool)).comp_linear hstk
  have hStkHead2 := (ComputableInO.headD' (enc := encBool) false).comp_linear hStkTail
  have hStkTail2 := (ComputableInO.tail' (enc := encBool)).comp_linear hStkTail
  have hNotA := ComputableInO.not' hStkHead
  have hAndV := ComputableInO.and' hStkHead2 hStkHead
  have hOrV := ComputableInO.or' hStkHead2 hStkHead
  have hcF := ComputableInO.constZero (encIn := encStackState) (encMid := encBool) false
  have hcT := ComputableInO.constZero (encIn := encStackState) (encMid := encBool) true
  have hBrCF := ((hDrop4.prod ((ComputableInO.snoc' (enc := encBool)).comp_linear
    (hsaved.prod hcF))).prod ((ComputableInO.cons' (enc := encBool)).comp_linear
    (hcF.prod hstk))).prod hb
  have hBrCT := ((hDrop4.prod ((ComputableInO.snoc' (enc := encBool)).comp_linear
    (hsaved.prod hcT))).prod ((ComputableInO.cons' (enc := encBool)).comp_linear
    (hcT.prod hstk))).prod hb
  have hBrNot := ((hDrop4.prod ((ComputableInO.snoc' (enc := encBool)).comp_linear
    (hsaved.prod hNotA))).prod ((ComputableInO.cons' (enc := encBool)).comp_linear
    (hNotA.prod hStkTail))).prod hb
  have hBrAnd := ((hDrop4.prod ((ComputableInO.snoc' (enc := encBool)).comp_linear
    (hsaved.prod hAndV))).prod ((ComputableInO.cons' (enc := encBool)).comp_linear
    (hAndV.prod hStkTail2))).prod hb
  have hBrOr := ((hDrop4.prod ((ComputableInO.snoc' (enc := encBool)).comp_linear
    (hsaved.prod hOrV))).prod ((ComputableInO.cons' (enc := encBool)).comp_linear
    (hOrV.prod hStkTail2))).prod hb
  have hHalt := (((ComputableInO.constZero (encIn := encStackState) (encMid := encList encBool)
    []).prod hsaved).prod hstk).prod hb
  have hC0 := ComputableInO.and' (ComputableInO.and' (ComputableInO.not' hb0)
    (ComputableInO.not' hb1)) (ComputableInO.not' hb2)
  have hC1 := ComputableInO.and' (ComputableInO.and' hb0 (ComputableInO.not' hb1))
    (ComputableInO.not' hb2)
  have hC2 := ComputableInO.and' (ComputableInO.and' (ComputableInO.not' hb0) hb1)
    (ComputableInO.not' hb2)
  have hC3 := ComputableInO.and' (ComputableInO.and' hb0 hb1) (ComputableInO.not' hb2)
  have hC4 := ComputableInO.and' (ComputableInO.and' (ComputableInO.not' hb0)
    (ComputableInO.not' hb1)) hb2
  have hApp := hC0.ite hBrCF (hC1.ite hBrCT (hC2.ite hBrNot
    (hC3.ite hBrAnd (hC4.ite hBrOr hHalt))))
  have hAll := hEmpty.ite hid (hHead.ite hPush hApp)
  refine hAll.mono 4096 (fun st => ?_) (fun st => ?_)
  · have hlenW : (encNat (natOfFixedBits (st.1.1.1.tail.take st.2))).length ≤ st.2 :=
      (length_encNat_natOfFixedBits_le _).trans (List.length_take_le _ _)
    have hmul : (st.1.1.2.length + 1) *
        ((encNat (natOfFixedBits (st.1.1.1.tail.take st.2))).length + 1) ≤
        (st.1.1.2.length + 1) * (st.2 + 1) := Nat.mul_le_mul_left _ (by omega)
    have hsav : st.1.1.2.length ≤ (st.1.1.2.length + 1) * (st.2 + 1) := by nlinarith
    simp only [Function.comp_apply, encStackState, length_encPair, length_encList_bool_stk,
      encUnary_apply, List.length_replicate, List.length_tail]
    split_ifs <;> omega
  · have hlenW : (encNat (natOfFixedBits (st.1.1.1.tail.take st.2))).length ≤ st.2 :=
      (length_encNat_natOfFixedBits_le _).trans (List.length_take_le _ _)
    simp only [Function.comp_apply, encStackState, length_encPair, length_encList_bool_stk,
      encUnary_apply, List.length_replicate, List.length_tail]
    split_ifs <;> omega

/-- **Multi-tape Turing machine evaluation of stack programs**: `evalStackBits b w x` runs in time
`O((|w| + 1) * (|w| + (|x| + |w| + 1) * (b + 1) + (Nat.log 2 |w| + 1)^2 + 1))`. On length-`2^n - 1`
stack programs with `b = stackWireWidth n ≤ n` and `|x| = n`, this runs in `2^{O(n)}` time. -/
theorem computableInO_evalStackBits :
    ComputableInO (fun p : ℕ × List Bool × List Bool => evalStackBits p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool
      (fun p => (p.2.1.length + 1) *
        (p.2.1.length + (p.2.2.length + p.2.1.length + 1) * (p.1 + 1) +
          (Nat.log 2 p.2.1.length + 1) ^ 2 + 1))
      (fun p => p.2.1.length + p.2.2.length + p.1 + 1) := by
  have hb := ComputableInO.fst encUnary (encPair encBits encBits)
  have hwx := ComputableInO.snd encUnary (encPair encBits encBits)
  have hwBits := (ComputableInO.fst encBits encBits).comp_linear hwx
  have hxBits := (ComputableInO.snd encBits encBits).comp_linear hwx
  have hw := ComputableInDegree.bitsToList.inO_one.comp_linear hwBits
  have hx := ComputableInDegree.bitsToList.inO_one.comp_linear hxBits
  have hsteps := ComputableInO.lengthNat.comp hwBits
  have hnil := ComputableInO.constZero
    (encIn := encPair encUnary (encPair encBits encBits)) (encMid := encList encBool) []
  have hinit := ((hw.prod hx).prod hnil).prod hb
  have hiter := ComputableInO.iterate
    (encB := encStackState) hsteps hinit computableInO_evalStackBitStep
    (R := fun p => p.2.1.length + (p.2.2.length + p.2.1.length + 1) * (p.1 + 1) +
      p.2.1.length + p.1 + 1)
    (Q := fun p => p.2.1.length + (p.2.2.length + p.2.1.length) + p.2.1.length + p.1 + 1)
    (B := fun p => 48 * (p.2.1.length + p.2.2.length) + p.1 + 20)
    (fun p k hk => by
      simp only [Function.comp_apply] at hk
      obtain ⟨h1, h2, h3, h4⟩ := iterate_evalStackBitStep_bounds k (((p.2.1, p.2.2), []), p.1)
      simp only [List.length_nil] at h1 h2 h3 h4
      have hmul : ((evalStackBitStep^[k] (((p.2.1, p.2.2), []), p.1)).1.1.2.length + 1) *
          ((evalStackBitStep^[k] (((p.2.1, p.2.2), []), p.1)).2 + 1) ≤
          (p.2.2.length + p.2.1.length + 1) * (p.1 + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      simp only [Function.comp_apply]
      omega)
    (fun p k hk => by
      simp only [Function.comp_apply] at hk
      obtain ⟨h1, h2, h3, h4⟩ := iterate_evalStackBitStep_bounds k (((p.2.1, p.2.2), []), p.1)
      simp only [Function.comp_apply, List.length_nil] at h1 h2 h3 h4 ⊢
      omega)
    (fun p k hk => by
      simp only [Function.comp_apply] at hk
      obtain ⟨h1, h2, h3, h4⟩ := iterate_evalStackBitStep_bounds k (((p.2.1, p.2.2), []), p.1)
      simp only [Function.comp_apply, encStackState, length_encPair, length_encList_bool_stk,
        encUnary_apply, List.length_replicate, List.length_nil] at h1 h2 h3 h4 ⊢
      omega)
  have hfin : ComputableInO
      (fun st : ((List Bool × List Bool) × List Bool) × ℕ => st.1.2.headD false)
      encStackState encBool
      (fun st => (encStackState st).length) (fun st => (encStackState st).length) :=
    (ComputableInO.headD' (enc := encBool) false).comp_linear
      ((ComputableInO.snd (encPair (encList encBool) (encList encBool))
        (encList encBool)).comp_linear
        (ComputableInO.fst
          (encPair (encPair (encList encBool) (encList encBool)) (encList encBool)) encUnary))
  refine (hfin.comp_linear hiter).mono 128 (fun p => ?_) (fun p => ?_)
  · have hencW := length_encNat_le_log_add_one p.2.1.length
    have hsq : ((encNat p.2.1.length).length + 1) ^ 2 ≤
        4 * (Nat.log 2 p.2.1.length + 1) ^ 2 := by nlinarith
    have hp1 : p.1 ≤ (p.2.2.length + p.2.1.length + 1) * (p.1 + 1) := by nlinarith
    have hinner : p.2.1.length + (p.2.2.length + p.2.1.length + 1) * (p.1 + 1) +
        p.2.1.length + p.1 + 1 + (48 * (p.2.1.length + p.2.2.length) + p.1 + 20) +
        ((encNat p.2.1.length).length + 1) ^ 2 ≤
        96 * (p.2.1.length + (p.2.2.length + p.2.1.length + 1) * (p.1 + 1) +
          (Nat.log 2 p.2.1.length + 1) ^ 2 + 1) := by nlinarith
    have hmul : (p.2.1.length + 1) * (p.2.1.length + (p.2.2.length + p.2.1.length + 1) *
        (p.1 + 1) + p.2.1.length + p.1 + 1 + (48 * (p.2.1.length + p.2.2.length) + p.1 + 20) +
        ((encNat p.2.1.length).length + 1) ^ 2) ≤
        96 * ((p.2.1.length + 1) * (p.2.1.length + (p.2.2.length + p.2.1.length + 1) *
          (p.1 + 1) + (Nat.log 2 p.2.1.length + 1) ^ 2 + 1)) := by
      calc _ ≤ (p.2.1.length + 1) * (96 * (p.2.1.length + (p.2.2.length + p.2.1.length + 1) *
            (p.1 + 1) + (Nat.log 2 p.2.1.length + 1) ^ 2 + 1)) := Nat.mul_le_mul_left _ hinner
        _ = _ := by ring
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
      encBits_apply]
    nlinarith
  · have := length_encNat_le_log_add_one p.2.1.length
    have := Nat.log_le_self 2 p.2.1.length
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
      encBits_apply]
    omega

end

end CslibFrontier.Circuit

