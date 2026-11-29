/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.UniformCircuits
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Output
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Space simulation of log-space uniform `NC` circuits

This module formalizes deterministic depth-bounded space simulation of log-space uniform Boolean
circuits and derives the resulting complexity-class inclusions together with concrete examples in
log-space uniform `NC¹`:

* a log-space binary-indexed lookup for framed lists (`computableInLogSpace_listGetElem?_binary`),
  combining a capped binary-to-unary counter program with unary list indexing;
* a constant-width depth-first stack evaluator for valid fan-in-2 De Morgan circuits that stores
  only `O(1)` bits per active tree level (recomputing the current wire index along the path from
  the output wire via log-space gate lookups) and runs in space `O(depth(C) + log |enc(C, x)|)`;
* **Borodin's space simulation theorem** (`LUniformNC_subset_DSPACE`): for every `k ≥ 1`,
  `LUniformNC k ⊆ DSPACE encBits (fun n => Nat.log2 n ^ k)`;
* **Log-space and polynomial-time corollaries**: `LUniformNC 1 ⊆ L encBits`,
  `LUniformNC 1 ⊆ P encBits`, and `DSPACE encBits (fun n => Nat.log2 n ^ k) ⊆ PSPACE encBits`;
* **Concrete log-space uniform `NC¹` families**: a general query-machine uniformity criterion for
  unary-indexed gate generators (`isLogSpaceUniform_of_unaryGateGen`), proving log-space uniformity
  of the heap-indexed `AND`/`OR` trees (`allOnesLang_mem_LUniformNC_one`) and of an explicit
  heap-indexed De Morgan XOR tree for `parity` (`parity_mem_LUniformNC_one`), which combines with
  `Cslib.Circuits.Boolean.parity_notMem_AC0` to yield `¬ LUniformNC 1 ⊆ AC0`.
-/

@[expose] public section

namespace Cslib.Logic.BoundedArithmetic

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM

/-! ### Binary-indexed list lookup in logarithmic space -/

section BinaryLookup

open CounterProgram CounterProgram.Instr CounterProgram.Expr

/-- Counter program computing `min i w.length` in unary from `frame w ++ i.bits`.
Registers: `0` stores `w.length`, `1` stores bit index `j` (reused as unary emission counter),
`2` stores `2 ^ j`, and `3` stores the accumulated value `min i w.length`. -/
private def binaryToUnaryCappedProgram : CounterProgram where
  code :=
    [read (mul (const 2) (reg 0)) 1 2 2,
     assign 0 (add (reg 0) (const 1)) 0,
     assign 2 (const 1) 3,
     read (add (add (mul (const 2) (reg 0)) (const 1)) (reg 1)) 4 6 9,
     lt (reg 0) (reg 2) 10 5,
     assign 3 (add (reg 3) (reg 2)) 7,
     lt (reg 0) (reg 2) 10 7,
     assign 2 (mul (const 2) (reg 2)) 8,
     assign 1 (add (reg 1) (const 1)) 3,
     lt (reg 3) (reg 0) 11 10,
     assign 3 (reg 0) 11,
     assign 1 (const 0) 12,
     lt (reg 1) (reg 3) 13 15,
     emit true 14,
     assign 1 (add (reg 1) (const 1)) 12,
     halt []]
  registers := 4

private theorem bounded4_regs {B a₀ a₁ a₂ a₃ : ℕ}
    (h₀ : a₀ ≤ B) (h₁ : a₁ ≤ B) (h₂ : a₂ ≤ B) (h₃ : a₃ ≤ B) :
    ∀ r ∈ [a₀, a₁, a₂, a₃], r ≤ B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private def valBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * valBits bs

private theorem valBits_lt_two_pow : ∀ bs : List Bool, valBits bs < 2 ^ bs.length
  | [] => by simp [valBits]
  | b :: bs => by
    have ih := valBits_lt_two_pow bs
    simp only [valBits, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private theorem valBits_bits (n : ℕ) : valBits n.bits = n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rfl
    · rw [Nat.bit0_bits m hm.ne', valBits, valBits_bits m]
      simp
  · rw [Nat.bit1_bits m, valBits, valBits_bits m]
    simp [Nat.add_comm]
termination_by n

private theorem valBits_take_succ :
    ∀ (bs : List Bool) (j : ℕ) (hj : j < bs.length),
      valBits (bs.take (j + 1)) = valBits (bs.take j) + (if bs[j] then 2 ^ j else 0)
  | [], _, hj => absurd hj (by simp)
  | b :: bs, 0, _ => by
    simp only [List.take_succ_cons, List.take_zero, valBits, List.getElem_cons_zero, pow_zero]
    cases b <;> simp
  | b :: bs, j + 1, hj => by
    have hj' : j < bs.length := Nat.lt_of_succ_lt_succ hj
    simp only [List.take_succ_cons, valBits, List.getElem_cons_succ, valBits_take_succ bs j hj',
      pow_succ]
    cases bs[j]
    · simp
    · simp; omega

private theorem binaryToUnaryCapped_emit {X : List Bool} {B n p m : ℕ}
    (hn : n ≤ B) (hp : p ≤ B) (hm : m ≤ B) :
    ∀ j ≤ m,
      binaryToUnaryCappedProgram.ReachesOut X (binaryToUnaryCappedProgram.Active B)
        (12, [n, j, p, m]) (15, [n, m, p, m]) (List.replicate (m - j) true) := by
  intro j hj
  induction h : m - j generalizing j with
  | zero =>
    obtain rfl : j = m := by omega
    refine CounterProgram.ReachesOut.lt (by rfl) (bounded4_regs hn (by omega) hp hm) ?_
    simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, lt_irrefl, ↓reduceIte]
    exact CounterProgram.ReachesOut.refl _
  | succ d ih =>
    have hlt : j < m := by omega
    have hb := bounded4_regs (B := B) hn (by omega : j ≤ B) hp hm
    refine CounterProgram.ReachesOut.lt (by rfl) hb ?_
    simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, hlt, ↓reduceIte]
    refine CounterProgram.ReachesOut.emit (by rfl) hb ?_
    have hstep : binaryToUnaryCappedProgram.ReachesOut X (binaryToUnaryCappedProgram.Active B)
        (14, [n, j, p, m]) (15, [n, m, p, m]) (List.replicate (m - (j + 1)) true) := by
      refine CounterProgram.ReachesOut.assign (by rfl) hb ?_
      simpa [show m - (j + 1) = d by omega] using ih (j + 1) (by omega) (by omega)
    simpa [List.replicate_succ, show m - (j + 1) = d by omega] using hstep

private theorem binaryToUnaryCapped_run (w : List Bool) (i : ℕ) {B : ℕ}
    (hB : 2 * w.length + 1 + i.bits.length + 1 ≤ B) :
    ∃ s, binaryToUnaryCappedProgram.ReachesOut (frame w ++ i.bits)
        (binaryToUnaryCappedProgram.Active B) binaryToUnaryCappedProgram.init s
        (List.replicate (min i w.length) true) ∧
      binaryToUnaryCappedProgram.instr s.1 = .halt [] ∧
      ∀ r ∈ s.2, r ≤ B := by
  set X := frame w ++ i.bits
  have hfinish : ∀ p r3 : ℕ, p ≤ B → r3 ≤ B →
      binaryToUnaryCappedProgram.ReachesOut X (binaryToUnaryCappedProgram.Active B)
        (11, [w.length, r3, p, min i w.length])
        (15, [w.length, min i w.length, p, min i w.length])
        (List.replicate (min i w.length) true) := fun p r3 hp hr3 => by
    refine CounterProgram.ReachesOut.assign (by rfl)
      (bounded4_regs (by omega) hr3 hp (by omega)) ?_
    simpa using binaryToUnaryCapped_emit (X := X) (B := B) (n := w.length) (p := p)
      (m := min i w.length) (by omega) hp (by omega) 0 (Nat.zero_le _)
  have scan : ∀ j ≤ w.length,
      binaryToUnaryCappedProgram.Reaches X (binaryToUnaryCappedProgram.Running B)
        (0, [j, 0, 0, 0]) (2, [w.length, 0, 0, 0]) := by
    intro j hj
    induction h : w.length - j generalizing j with
    | zero =>
      obtain rfl : j = w.length := by omega
      refine CounterProgram.Reaches.read (by rfl)
        (bounded4_regs (by omega) (by omega) (by omega) (by omega)) ?_
      simpa [X, getElem?_frame_append_length, readLabel] using
        CounterProgram.Reaches.refl (2, [w.length, 0, 0, 0])
    | succ _ ih =>
      refine CounterProgram.Reaches.read (by rfl)
        (bounded4_regs (by omega) (by omega) (by omega) (by omega)) ?_
      simp only [X, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
        (getElem?_frame_append w i.bits (show j < w.length by omega)).1, readLabel]
      refine CounterProgram.Reaches.assign (by rfl)
        (bounded4_regs (by omega) (by omega) (by omega) (by omega)) ?_
      simpa using ih (j + 1) (by omega) (by omega)
  have setPow : binaryToUnaryCappedProgram.Reaches X (binaryToUnaryCappedProgram.Running B)
      (2, [w.length, 0, 0, 0]) (3, [w.length, 0, 2 ^ 0, valBits (i.bits.take 0)]) := by
    refine CounterProgram.Reaches.assign (by rfl)
      (bounded4_regs (by omega) (by omega) (by omega) (by omega)) ?_
    simpa [valBits] using CounterProgram.Reaches.refl (3, [w.length, 0, 1, 0])
  have loop : ∀ j ≤ i.bits.length, 2 ^ j ≤ 2 * w.length + 1 →
      valBits (i.bits.take j) ≤ 2 * w.length →
      ∃ s, binaryToUnaryCappedProgram.ReachesOut X (binaryToUnaryCappedProgram.Active B)
          (3, [w.length, j, 2 ^ j, valBits (i.bits.take j)]) s
          (List.replicate (min i w.length) true) ∧
        binaryToUnaryCappedProgram.instr s.1 = .halt [] ∧
        ∀ r ∈ s.2, r ≤ B := by
    intro j hj
    induction h : i.bits.length - j generalizing j with
    | zero =>
      intro hpow hrem
      obtain rfl : j = i.bits.length := by omega
      have hval_eq : valBits (i.bits.take i.bits.length) = i := by
        rw [List.take_length, valBits_bits]
      rw [hval_eq] at hrem ⊢
      have hb := bounded4_regs (B := B) (a₀ := w.length) (a₁ := i.bits.length)
        (a₂ := 2 ^ i.bits.length) (a₃ := i) (by omega) (by omega) (by omega) (by omega)
      have h3 : binaryToUnaryCappedProgram.Reaches X (binaryToUnaryCappedProgram.Running B)
          (3, [w.length, i.bits.length, 2 ^ i.bits.length, i])
          (9, [w.length, i.bits.length, 2 ^ i.bits.length, i]) := by
        refine CounterProgram.Reaches.read (by rfl) hb ?_
        simpa [X, getElem?_frame_append_boundary, readLabel] using
          CounterProgram.Reaches.refl (9, [w.length, i.bits.length, 2 ^ i.bits.length, i])
      refine ⟨(15, [w.length, min i w.length, 2 ^ i.bits.length, min i w.length]), ?_, rfl,
        bounded4_regs (by omega) (by omega) (by omega) (by omega)⟩
      by_cases hiw : i < w.length
      · have hmin : min i w.length = i := Nat.min_eq_left hiw.le
        have h9 : binaryToUnaryCappedProgram.Reaches X (binaryToUnaryCappedProgram.Running B)
            (9, [w.length, i.bits.length, 2 ^ i.bits.length, i])
            (11, [w.length, i.bits.length, 2 ^ i.bits.length, min i w.length]) := by
          refine CounterProgram.Reaches.lt (by rfl) hb ?_
          simpa [hiw, hmin] using CounterProgram.Reaches.refl _
        simpa using ((h3.trans h9).reachesOut.mono fun _ h => h).trans
          (hfinish (2 ^ i.bits.length) i.bits.length (by omega) (by omega))
      · have hmin : min i w.length = w.length := Nat.min_eq_right (by omega)
        have h9 : binaryToUnaryCappedProgram.Reaches X (binaryToUnaryCappedProgram.Running B)
            (9, [w.length, i.bits.length, 2 ^ i.bits.length, i])
            (11, [w.length, i.bits.length, 2 ^ i.bits.length, min i w.length]) := by
          refine CounterProgram.Reaches.lt (by rfl) hb ?_
          simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, hiw, ↓reduceIte]
          refine CounterProgram.Reaches.assign (by rfl) hb ?_
          simpa [hmin] using CounterProgram.Reaches.refl _
        simpa using ((h3.trans h9).reachesOut.mono fun _ h => h).trans
          (hfinish (2 ^ i.bits.length) i.bits.length (by omega) (by omega))
    | succ _ ih =>
      intro hpow hrem
      have hj_lt : j < i.bits.length := by omega
      have hb := bounded4_regs (B := B) (a₀ := w.length) (a₁ := j) (a₂ := 2 ^ j)
        (a₃ := valBits (i.bits.take j)) (by omega) (by omega) (by omega) (by omega)
      by_cases hgt : w.length < 2 ^ j
      · have hj_sz : j < i.size := Nat.size_eq_bits_len i ▸ hj_lt
        have hi_ge : 2 ^ j ≤ i := Nat.lt_size.mp hj_sz
        have hmin : min i w.length = w.length := Nat.min_eq_right (by omega)
        refine ⟨(15, [w.length, min i w.length, 2 ^ j, min i w.length]), ?_, rfl,
          bounded4_regs (by omega) (by omega) (by omega) (by omega)⟩
        have hto11 : binaryToUnaryCappedProgram.Reaches X (binaryToUnaryCappedProgram.Running B)
            (3, [w.length, j, 2 ^ j, valBits (i.bits.take j)])
            (11, [w.length, j, 2 ^ j, min i w.length]) := by
          refine CounterProgram.Reaches.read (by rfl) hb ?_
          simp only [X, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
            List.getD_cons_succ, getElem?_frame_append_boundary, List.getElem?_eq_getElem hj_lt]
          cases i.bits[j] <;> dsimp only [readLabel] <;>
          · refine CounterProgram.Reaches.lt (by rfl) hb ?_
            simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, hgt, ↓reduceIte]
            refine CounterProgram.Reaches.assign (by rfl) hb ?_
            simpa [hmin] using CounterProgram.Reaches.refl _
        simpa using (hto11.reachesOut.mono fun _ h => h).trans
          (hfinish (2 ^ j) j (by omega) (by omega))
      · have hpow_le_w : 2 ^ j ≤ w.length := by omega
        have hnext_pow : 2 ^ (j + 1) ≤ 2 * w.length + 1 := by
          rw [pow_succ]
          omega
        have hnext_rem : valBits (i.bits.take (j + 1)) ≤ 2 * w.length := by
          have hv := valBits_lt_two_pow (i.bits.take (j + 1))
          have htl : (i.bits.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
          rw [htl, pow_succ] at hv
          omega
        obtain ⟨s, hs, hout, hsB⟩ := ih (j + 1) (by omega) (by omega) hnext_pow hnext_rem
        refine ⟨s, ?_, hout, hsB⟩
        have hb7 := bounded4_regs (B := B) (a₀ := w.length) (a₁ := j) (a₂ := 2 ^ j)
          (a₃ := valBits (i.bits.take (j + 1))) (by omega) (by omega) (by omega) (by omega)
        have hb8 := bounded4_regs (B := B) (a₀ := w.length) (a₁ := j) (a₂ := 2 ^ (j + 1))
          (a₃ := valBits (i.bits.take (j + 1))) (by omega) (by omega) (by omega) (by omega)
        have hstep : binaryToUnaryCappedProgram.Reaches X (binaryToUnaryCappedProgram.Running B)
            (3, [w.length, j, 2 ^ j, valBits (i.bits.take j)])
            (3, [w.length, j + 1, 2 ^ (j + 1), valBits (i.bits.take (j + 1))]) := by
          have htail7 : binaryToUnaryCappedProgram.Reaches X (binaryToUnaryCappedProgram.Running B)
              (7, [w.length, j, 2 ^ j, valBits (i.bits.take (j + 1))])
              (3, [w.length, j + 1, 2 ^ (j + 1), valBits (i.bits.take (j + 1))]) := by
            refine CounterProgram.Reaches.assign (by rfl) hb7 ?_
            have hmul : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
            simp only [eval_mul, eval_const, eval_reg, List.getD_cons_succ, List.getD_cons_zero,
              List.set_cons_succ, List.set_cons_zero, hmul]
            refine CounterProgram.Reaches.assign (by rfl) hb8 ?_
            simpa using CounterProgram.Reaches.refl _
          refine CounterProgram.Reaches.read (by rfl) hb ?_
          simp only [X, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
            List.getD_cons_succ, getElem?_frame_append_boundary, List.getElem?_eq_getElem hj_lt]
          have hstep_val := (valBits_take_succ i.bits j hj_lt).symm
          cases htb : i.bits[j]
          · simp only [htb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hstep_val
            dsimp only [readLabel]
            refine CounterProgram.Reaches.lt (by rfl) hb ?_
            simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, hgt, ↓reduceIte]
            rwa [hstep_val]
          · simp only [htb, ↓reduceIte] at hstep_val
            dsimp only [readLabel]
            refine CounterProgram.Reaches.lt (by rfl) hb ?_
            simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, hgt, ↓reduceIte]
            refine CounterProgram.Reaches.assign (by rfl) hb ?_
            simpa only [eval_add, eval_reg, List.getD_cons_succ, List.getD_cons_zero,
              List.set_cons_succ, List.set_cons_zero, hstep_val] using htail7
        simpa using (hstep.reachesOut.mono fun _ h => h).trans hs
  obtain ⟨s, hs, hout, hsB⟩ := loop 0 (Nat.zero_le _) (by simp) (by simp [valBits])
  have hpre := (((scan 0 (Nat.zero_le _)).trans setPow).reachesOut.mono fun _ h => h).trans hs
  refine ⟨s, ?_, hout, hsB⟩
  simpa [CounterProgram.init, binaryToUnaryCappedProgram, List.replicate] using hpre

/-- Converting a binary natural number capped at the length of a paired bit word into unary is
computable in logarithmic space. -/
theorem computableInLogSpace_binaryToUnaryCapped :
    ComputableInLogSpace (fun p : List Bool × ℕ => min p.2 p.1.length)
      (encPair encBits encNat) encUnary := by
  refine binaryToUnaryCappedProgram.computableInLogSpace_of_reachesOut 1 fun ⟨w, i⟩ => ?_
  rw [pow_one, encPair_apply, encBits_apply, encNat_apply]
  obtain ⟨s, hs, hhalt, hregs⟩ := binaryToUnaryCapped_run w i
    (B := (frame w ++ i.bits).length + 1) (by rw [List.length_append, length_frame])
  exact ⟨s, _, [], hs, hhalt, by simp [encUnary_apply], hregs⟩

/-- Looking up an element of a framed list at a binary index is computable in logarithmic space. -/
theorem computableInLogSpace_listGetElem?_binary {α : Type} (enc : α ↪ List Bool) :
    ComputableInLogSpace (fun p : List α × ℕ => p.1[p.2]?)
      (encPair (encList enc) encNat) (encOption enc) := by
  have hcast : ComputableInLogSpace (fun p : List α × ℕ => (encList enc p.1, p.2))
      (encPair (encList enc) encNat) (encPair encBits encNat) :=
    ComputableInLogSpace.of_eq fun _ => rfl
  have hidx : ComputableInLogSpace (fun p : List α × ℕ => min p.2 (encList enc p.1).length)
      (encPair (encList enc) encNat) encUnary :=
    computableInLogSpace_binaryToUnaryCapped.comp hcast
  have hlookup := (ComputableInLogSpace.getElem? enc).comp
    (ComputableInLogSpace.pair (ComputableInLogSpace.fst (encList enc) encNat) hidx)
  refine hlookup.congr_fun fun ⟨l, i⟩ => ?_
  have hlen : l.length ≤ (encList enc l).length :=
    SizedListEncoding.length_le (encA := enc) (encL := encList enc) l
  by_cases hi : i < l.length
  · simp [Function.comp_apply, Nat.min_eq_left (by omega : i ≤ (encList enc l).length)]
  · simp only [Function.comp_apply]
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end BinaryLookup

/-! ### Linear-space list reversal -/

section ListReverse

/-- Reversing a framed list is computable in work space linear in the encoded list length. -/
private theorem listReverse_inSpace {α : Type} [Inhabited α] (enc : α ↪ List Bool) :
    ComputableInSpace (List.reverse : List α → List α) (encList enc) (encList enc)
      fun l => (encList enc l).length := by
  let step : List α × List α → List α × List α := fun p =>
    if p.1.isEmpty then ([], p.2) else (p.1.tail, p.1.headD default :: p.2)
  have hstep : ComputableInSpace step (encPair (encList enc) (encList enc))
      (encPair (encList enc) (encList enc))
      fun p => (encPair (encList enc) (encList enc) p).length := by
    have h1 := ComputableInSpace.fst (encList enc) (encList enc)
    have h2 := ComputableInSpace.snd (encList enc) (encList enc)
    exact (ComputableInSpace.budget_ite (ComputableInSpace.budget_isEmpty h1)
      (ComputableInSpace.budget_prod (ComputableInSpace.budget_const []) h2)
      (ComputableInSpace.budget_prod (ComputableInSpace.budget_tail h1)
        (ComputableInSpace.budget_cons (ComputableInSpace.budget_headD default h1) h2))).of_enc_eq
      fun _ => rfl
  have hiter_eq : ∀ (l : List α) (k : ℕ), k ≤ l.length →
      step^[k] (l, []) = (l.drop k, (l.take k).reverse) := by
    intro l k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hlt : k < l.length := by omega
      have hdrop : l.drop k = l[k] :: l.drop (k + 1) := List.drop_eq_getElem_cons hlt
      simp only [step, hdrop, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        List.headD_cons]
      rw [List.take_succ_eq_append_getElem hlt, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
  have hlen_rev : ∀ (xs : List α), (encList enc xs.reverse).length = (encList enc xs).length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.reverse_cons, encList_cons]
      have happ : encList enc (xs.reverse ++ [x]) = encList enc xs.reverse ++ encList enc [x] := by
        change (xs.reverse ++ [x]).flatMap (frame ∘ enc) =
          xs.reverse.flatMap (frame ∘ enc) ++ [x].flatMap (frame ∘ enc)
        exact List.flatMap_append
      rw [happ, List.length_append, List.length_append, ih, encList_cons, encList_nil,
        List.append_nil, Nat.add_comm]
  have hlen_split : ∀ (l : List α) (k : ℕ),
      (encList enc (l.drop k)).length + (encList enc (l.take k)).length =
        (encList enc l).length := by
    intro l k
    have happ : encList enc (l.take k ++ l.drop k) =
        encList enc (l.take k) ++ encList enc (l.drop k) := by
      change (l.take k ++ l.drop k).flatMap (frame ∘ enc) =
        (l.take k).flatMap (frame ∘ enc) ++ (l.drop k).flatMap (frame ∘ enc)
      exact List.flatMap_append
    have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
    conv_rhs => rw [hsplit, happ, List.length_append]
    omega
  have hiter : ComputableInSpace (fun l : List α => step^[l.length] (l, []))
      (encList enc) (encPair (encList enc) (encList enc)) fun l => (encList enc l).length :=
    ComputableInSpace.budget_iterate
      (ComputableInSpace.budget_length (ComputableInSpace.budget_id (.refl _)))
      (ComputableInSpace.budget_prod (ComputableInSpace.budget_id (.refl _))
        (ComputableInSpace.budget_const []))
      hstep
      (B := fun l => 2 * (encList enc l).length + 1)
      (fun l k hk => by
        rw [hiter_eq l k hk, length_encPair, hlen_rev]
        have hs := hlen_split l k
        dsimp only
        omega)
      ⟨3, fun l => by dsimp only; omega⟩
  refine (ComputableInSpace.snd' hiter).of_enc_eq fun l => ?_
  rw [hiter_eq l l.length le_rfl, List.take_length]

end ListReverse

/-! ### Valid single-output Boolean circuits and constant-width DFS evaluation -/

section BorodinEvaluator

/-- A valid serialized single-output De Morgan circuit paired with an input bitstring of the exact
matching input arity. -/
abbrev ValidCircuitInput : Type :=
  { p : (List (Boolean.Op × List ℕ) × List ℕ) × List Bool //
    ∃ C : Circuit Boolean.signature p.2.length 1, p.1 = C.code }

/-- Encoding of a valid circuit-input pair via the standard circuit-code and bitstring encodings. -/
def encValidCircuit : ValidCircuitInput ↪ List Bool :=
  (Function.Embedding.subtype _).trans (encPair Boolean.encCode encBits)

/-- Package a log-space uniform single-output De Morgan circuit family with an input word as a
`ValidCircuitInput`. -/
def mkValidCircuit (C : (n : ℕ) → Circuit Boolean.signature n 1) (x : List Bool) :
    ValidCircuitInput :=
  ⟨((C x.length).code, x), ⟨C x.length, rfl⟩⟩

/-- Generating `mkValidCircuit C x` from `x` is computable in logarithmic space whenever `C` is
log-space uniform. -/
theorem computableInLogSpace_mkValidCircuit {C : (n : ℕ) → Circuit Boolean.signature n 1}
    (hU : IsLogSpaceUniform Boolean.encOp C) :
    ComputableInLogSpace (mkValidCircuit C) encBits encValidCircuit := by
  have hlen : ComputableInLogSpace (fun x : List Bool => x.length) encBits encUnary :=
    (ComputableInLogSpace.bitsMap (fun _ => true)).congr fun x => by
      simp [encUnary_apply, encBits_apply]
  have hpair : ComputableInLogSpace (fun x : List Bool => ((C x.length).code, x))
      encBits (encPair Boolean.encCode encBits) :=
    ComputableInLogSpace.pair (hU.comp hlen) ComputableInLogSpace.id
  exact hpair.congr fun _ => rfl

/-- Finite type instance for De Morgan gate operations. -/
private instance finiteBooleanOp : Finite Boolean.Op :=
  Finite.of_injective
    (fun op : Boolean.Op =>
      (⟨op.toNat, by cases op with | const b => cases b <;> decide | _ => decide⟩ : Fin 5))
    fun a b h => by
      have h' : a.toNat = b.toNat := congrArg Fin.val h
      cases a with
      | const x => cases x <;> cases b with
        | const y => cases y <;> simp_all [Boolean.Op.toNat]
        | not => simp [Boolean.Op.toNat] at h'
        | and => simp [Boolean.Op.toNat] at h'
        | or => simp [Boolean.Op.toNat] at h'
      | not => cases b with
        | const y => cases y <;> simp [Boolean.Op.toNat] at h'
        | not => rfl
        | and => simp [Boolean.Op.toNat] at h'
        | or => simp [Boolean.Op.toNat] at h'
      | and => cases b with
        | const y => cases y <;> simp [Boolean.Op.toNat] at h'
        | not => simp [Boolean.Op.toNat] at h'
        | and => rfl
        | or => simp [Boolean.Op.toNat] at h'
      | or => cases b with
        | const y => cases y <;> simp [Boolean.Op.toNat] at h'
        | not => simp [Boolean.Op.toNat] at h'
        | and => simp [Boolean.Op.toNat] at h'
        | or => rfl

/-- The sum of the input length and gate count is bounded by the encoded length of a valid
circuit-input pair. -/
private theorem validCircuit_sizes_le (a : ValidCircuitInput) :
    a.1.2.length + a.1.1.1.length ≤ (encValidCircuit a).length := by
  rcases a with ⟨⟨⟨gs, outs⟩, x⟩, _⟩
  have hgs := SizedListEncoding.length_le (encA := Boolean.encGate)
    (encL := encList Boolean.encGate) gs
  have h1 := length_encPair (enc₁ := Boolean.encCode) (enc₂ := encBits) ((gs, outs), x)
  have h2 := length_encPair (enc₁ := encList Boolean.encGate) (enc₂ := encList encNat) (gs, outs)
  change x.length + gs.length ≤ (encPair Boolean.encCode encBits ((gs, outs), x)).length
  rw [h1]
  dsimp only [Boolean.encCode, Circuit.encCode]
  rw [h2]
  dsimp only [encBits_apply]
  omega

/-- Every gate in `p.code` has all its input wires `< n + g`. -/
private theorem wire_lt_of_mem_program_code {n g : ℕ} (p : Program Boolean.signature n g) :
    ∀ l ∈ p.code, ∀ w ∈ l.2, w < n + g := by
  induction p with
  | empty => intro l hl; simp [Program.code_empty] at hl
  | gate q line ih =>
    intro l hl w hw
    rw [Program.code_gate, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact (ih l hl w hw).trans (by omega)
    · simp only [Line.code, List.mem_ofFn] at hw
      obtain ⟨i, rfl⟩ := hw
      exact (Wire.toNat_lt (line.wires i)).trans (by omega)

/-- The `k`-th gate code in `p.code` equals `(p.lines ⟨k, hk⟩).code`. -/
private theorem program_code_getElem {n g : ℕ} (p : Program Boolean.signature n g)
    (k : ℕ) (hk : k < g) :
    p.code[k]? = some (p.lines ⟨k, hk⟩).code := by
  induction p with
  | empty => omega
  | gate q line ih =>
    rename_i g'
    by_cases hlt : k < g'
    · rw [Program.code_gate, List.getElem?_append_left (by rw [q.length_code]; exact hlt),
        ih hlt]
      have hcast : (⟨k, hk⟩ : Fin (g' + 1)) = (⟨k, hlt⟩ : Fin g').castSucc := rfl
      rw [hcast, Program.lines_gate_castSucc, Line.code_mapWires_castSucc]
    · have hkeq : k = g' := by omega
      subst hkeq
      rw [Program.code_gate, List.getElem?_append_right (by rw [q.length_code]), q.length_code,
        Nat.sub_self, List.getElem?_cons_zero]
      have hlast : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [hlast, Program.lines_gate_last, Line.code_mapWires_castSucc]

/-- A DFS stack frame recording the parent gate type and (for the right branch of a binary gate)
the already-evaluated left child value. Only `7` values exist, so each frame uses `O(1)` bits. -/
inductive EvalFrame : Type
  | unaryNot
  | leftAnd
  | rightAnd (lhs : Bool)
  | leftOr
  | rightOr (lhs : Bool)
  deriving DecidableEq

instance : Inhabited EvalFrame := ⟨.unaryNot⟩

private def evalFrameToFin7 : EvalFrame → Fin 7
  | .unaryNot => 0
  | .leftAnd => 1
  | .rightAnd false => 2
  | .rightAnd true => 3
  | .leftOr => 4
  | .rightOr false => 5
  | .rightOr true => 6

private instance finiteEvalFrame : Finite EvalFrame :=
  Finite.of_injective evalFrameToFin7 fun a b h => by
    cases a with
    | unaryNot =>
      cases b with
      | rightAnd x => cases x <;> simp_all [evalFrameToFin7]
      | rightOr x => cases x <;> simp_all [evalFrameToFin7]
      | _ => simp_all [evalFrameToFin7]
    | leftAnd =>
      cases b with
      | rightAnd x => cases x <;> simp_all [evalFrameToFin7]
      | rightOr x => cases x <;> simp_all [evalFrameToFin7]
      | _ => simp_all [evalFrameToFin7]
    | rightAnd x =>
      cases x <;> cases b with
      | rightAnd y => cases y <;> simp_all [evalFrameToFin7]
      | rightOr y => cases y <;> simp_all [evalFrameToFin7]
      | _ => simp_all [evalFrameToFin7]
    | leftOr =>
      cases b with
      | rightAnd x => cases x <;> simp_all [evalFrameToFin7]
      | rightOr x => cases x <;> simp_all [evalFrameToFin7]
      | _ => simp_all [evalFrameToFin7]
    | rightOr x =>
      cases x <;> cases b with
      | rightAnd y => cases y <;> simp_all [evalFrameToFin7]
      | rightOr y => cases y <;> simp_all [evalFrameToFin7]
      | _ => simp_all [evalFrameToFin7]

/-- Fixed finite encoding for DFS stack frames (`O(1)` bits per frame). -/
private noncomputable def encFrame : EvalFrame ↪ List Bool :=
  encFinite EvalFrame

/-- Whether a stack frame selects the second child (`index 1`) of its parent gate. -/
def EvalFrame.isRightChild : EvalFrame → Bool
  | .rightAnd _ | .rightOr _ => true
  | .unaryNot | .leftAnd | .leftOr => false

/-- Finite summary of inspecting a single wire of a De Morgan circuit. -/
private inductive InspectResult : Type
  | val (b : Bool)
  | isNot
  | isAnd
  | isOr
  deriving DecidableEq

private def inspectResultToFin5 : InspectResult → Fin 5
  | .val false => 0
  | .val true => 1
  | .isNot => 2
  | .isAnd => 3
  | .isOr => 4

private instance finiteInspectResult : Finite InspectResult :=
  Finite.of_injective inspectResultToFin5 fun a b h => by
    cases a with
    | val x =>
      cases x <;> cases b with
      | val y => cases y <;> simp_all [inspectResultToFin5]
      | _ => simp_all [inspectResultToFin5]
    | isNot =>
      cases b with
      | val y => cases y <;> simp_all [inspectResultToFin5]
      | _ => simp_all [inspectResultToFin5]
    | isAnd =>
      cases b with
      | val y => cases y <;> simp_all [inspectResultToFin5]
      | _ => simp_all [inspectResultToFin5]
    | isOr =>
      cases b with
      | val y => cases y <;> simp_all [inspectResultToFin5]
      | _ => simp_all [inspectResultToFin5]

private noncomputable def encInspectResult : InspectResult ↪ List Bool :=
  encFinite InspectResult

/-- Input bitstring length of a `ValidCircuitInput`. -/
private def validInputLen (a : ValidCircuitInput) : ℕ := a.1.2.length

/-- First output wire index of a `ValidCircuitInput`. -/
private def validOutput0 (a : ValidCircuitInput) : ℕ := a.1.1.2.headD 0

/-- Look up child `0` or `1` of gate `gateIdx` in a `ValidCircuitInput`. -/
private def lookupGateChild (p : (ℕ × Bool) × ValidCircuitInput) : ℕ :=
  match p.2.1.1.1[p.1.1]? with
  | some g => (g.2[if p.1.2 then 1 else 0]?).getD 0
  | none => 0

/-- Look up the operation of gate `gateIdx` in a `ValidCircuitInput`. -/
private def inspectGate (p : ℕ × ValidCircuitInput) : InspectResult :=
  match p.2.1.1.1[p.1]? with
  | some (.const b, _) => .val b
  | some (.not, _) => .isNot
  | some (.and, _) => .isAnd
  | some (.or, _) => .isOr
  | none => .val false

/-- Look up input bit `w` of a `ValidCircuitInput`. -/
private def lookupInputBit (p : ℕ × ValidCircuitInput) : Bool :=
  (p.2.1.2[p.1]?).getD false

/-- Step down one edge from wire `w` along DFS frame `f`. -/
private def wireStep (f : EvalFrame) (w : ℕ) (a : ValidCircuitInput) : ℕ :=
  if w < a.1.2.length then w
  else lookupGateChild ((w - a.1.2.length, f.isRightChild), a)

/-- Recompute the wire currently visited by DFS stack `stack` (head = deepest frame) by walking
from the circuit's output wire along `stack.reverse`. -/
private def wireAtPath (stack : List EvalFrame) (a : ValidCircuitInput) : ℕ :=
  stack.reverse.foldl (fun w f => wireStep f w a) (validOutput0 a)

/-- Inspect wire `w` in a valid circuit-input pair, returning a `5`-valued summary. -/
private def inspectWire (w : ℕ) (a : ValidCircuitInput) : InspectResult :=
  if w < a.1.2.length then .val (lookupInputBit (w, a))
  else inspectGate (w - a.1.2.length, a)

/-- One step of the constant-width DFS circuit evaluator on state `(stack, retVal)`. -/
private def dfsStep (p : (List EvalFrame × Option Bool) × ValidCircuitInput) :
    Option (List EvalFrame × Option Bool) :=
  match p.1.2 with
  | none =>
    match inspectWire (wireAtPath p.1.1 p.2) p.2 with
    | .val b => some (p.1.1, some b)
    | .isNot => some (.unaryNot :: p.1.1, none)
    | .isAnd => some (.leftAnd :: p.1.1, none)
    | .isOr => some (.leftOr :: p.1.1, none)
  | some b =>
    match p.1.1 with
    | [] => none
    | .unaryNot :: rest => some (rest, some (!b))
    | .leftAnd :: rest => some (.rightAnd b :: rest, none)
    | .rightAnd lhs :: rest => some (rest, some (lhs && b))
    | .leftOr :: rest => some (.rightOr b :: rest, none)
    | .rightOr lhs :: rest => some (rest, some (lhs || b))

private theorem validOutput0_le_length (a : ValidCircuitInput) :
    validOutput0 a ≤ (encValidCircuit a).length := by
  obtain ⟨C, hC⟩ := a.2
  have hs := validCircuit_sizes_le a
  have hout : validOutput0 a = (C.outputs 0).toNat := by
    simp [validOutput0, hC, Circuit.code]
  have hlt : (C.outputs 0).toNat < a.1.2.length + C.size := Wire.toNat_lt (C.outputs 0)
  have hlen : a.1.1.1.length = C.size := by rw [hC]; exact C.program.length_code
  omega

private theorem lookupGateChild_le_length (p : (ℕ × Bool) × ValidCircuitInput) :
    lookupGateChild p ≤ (encValidCircuit p.2).length := by
  obtain ⟨C, hC⟩ := p.2.2
  have hs := validCircuit_sizes_le p.2
  have hlen : p.2.1.1.1.length = C.size := by rw [hC]; exact C.program.length_code
  unfold lookupGateChild
  cases hg : p.2.1.1.1[p.1.1]? with
  | none => exact Nat.zero_le _
  | some g =>
    dsimp only
    cases hw : g.2[if p.1.2 then 1 else 0]? with
    | none => exact Nat.zero_le _
    | some w =>
      have hmemg : g ∈ C.program.code := by
        have : g ∈ p.2.1.1.1 := List.mem_of_getElem? hg
        rwa [hC] at this
      have hlt := wire_lt_of_mem_program_code C.program g hmemg w (List.mem_of_getElem? hw)
      dsimp only [Option.getD]
      omega

private theorem wireStep_le_of_le (f : EvalFrame) (w : ℕ) (a : ValidCircuitInput)
    (hw : w ≤ (encValidCircuit a).length) :
    wireStep f w a ≤ (encValidCircuit a).length := by
  unfold wireStep
  split_ifs
  · exact hw
  · exact lookupGateChild_le_length ((w - a.1.2.length, f.isRightChild), a)

private theorem wireAtPath_le_length (stack : List EvalFrame) (a : ValidCircuitInput) :
    wireAtPath stack a ≤ (encValidCircuit a).length := by
  unfold wireAtPath
  suffices ∀ (fs : List EvalFrame) (w : ℕ), w ≤ (encValidCircuit a).length →
      fs.foldl (fun w f => wireStep f w a) w ≤ (encValidCircuit a).length from
    this stack.reverse (validOutput0 a) (validOutput0_le_length a)
  intro fs
  induction fs with
  | nil => intro w hw; exact hw
  | cons f fs ih =>
    intro w hw
    exact ih (wireStep f w a) (wireStep_le_of_le f w a hw)

private theorem wireAtPath_nil (a : ValidCircuitInput) :
    wireAtPath [] a = validOutput0 a := rfl

private theorem wireAtPath_cons (f : EvalFrame) (stack : List EvalFrame) (a : ValidCircuitInput) :
    wireAtPath (f :: stack) a = wireStep f (wireAtPath stack a) a := by
  simp [wireAtPath, List.reverse_cons, List.foldl_append]

/-! #### Space certificates for the DFS primitives -/

private theorem validInputLen_inSpace :
    ComputableInSpace validInputLen encValidCircuit encNat
      fun a => Nat.log2 (encValidCircuit a).length := by
  have hlog : ComputableInLogSpace validInputLen encValidCircuit encNat :=
    (computableInLogSpace_bitsLength.comp
      (ComputableInLogSpace.snd Boolean.encCode encBits)).comp
      (ComputableInLogSpace.of_eq (f := Subtype.val) fun _ => rfl)
  refine hlog.inSpace_of_length_log ⟨1, fun a => ?_⟩
  have hle : validInputLen a ≤ (encValidCircuit a).length :=
    (Nat.le_add_right _ _).trans (validCircuit_sizes_le a)
  simpa using length_encNat_le_log2 hle

private theorem validOutput0_inSpace :
    ComputableInSpace validOutput0 encValidCircuit encNat
      fun a => Nat.log2 (encValidCircuit a).length := by
  have houts : ComputableInLogSpace (fun a : ValidCircuitInput => a.1.1.2)
      encValidCircuit (encList encNat) :=
    ((ComputableInLogSpace.snd (encList Boolean.encGate) (encList encNat)).comp
      (ComputableInLogSpace.fst Boolean.encCode encBits)).comp
      (ComputableInLogSpace.of_eq (f := Subtype.val) fun _ => rfl)
  have hlog : ComputableInLogSpace validOutput0 encValidCircuit encNat :=
    (ComputableInLogSpace.listHeadD 0).comp houts
  refine hlog.inSpace_of_length_log ⟨1, fun a => ?_⟩
  simpa using length_encNat_le_log2 (validOutput0_le_length a)

private theorem lookupGateChild_inSpace :
    ComputableInSpace lookupGateChild (encPair (encPair encNat encBool) encValidCircuit) encNat
      fun p => (encPair encNat encBool p.1).length + Nat.log2 (encValidCircuit p.2).length := by
  let P := (ℕ × Bool) × ValidCircuitInput
  let encP : P ↪ List Bool := encPair (encPair encNat encBool) encValidCircuit
  have hgs : ComputableInLogSpace (fun p : P => p.2.1.1.1) encP (encList Boolean.encGate) :=
    ((ComputableInLogSpace.fst (encList Boolean.encGate) (encList encNat)).comp
      ((ComputableInLogSpace.fst Boolean.encCode encBits).comp
        ((ComputableInLogSpace.of_eq (f := Subtype.val) fun _ => rfl).comp
          (ComputableInLogSpace.snd (encPair encNat encBool) encValidCircuit))))
  have hidx : ComputableInLogSpace (fun p : P => p.1.1) encP encNat :=
    (ComputableInLogSpace.fst encNat encBool).comp
      (ComputableInLogSpace.fst (encPair encNat encBool) encValidCircuit)
  have hright : ComputableInLogSpace (fun p : P => p.1.2) encP encBool :=
    (ComputableInLogSpace.snd encNat encBool).comp
      (ComputableInLogSpace.fst (encPair encNat encBool) encValidCircuit)
  have hgateOpt : ComputableInLogSpace (fun p : P => p.2.1.1.1[p.1.1]?) encP
      (encOption Boolean.encGate) :=
    (computableInLogSpace_listGetElem?_binary Boolean.encGate).comp
      (ComputableInLogSpace.pair hgs hidx)
  have hargs : ComputableInLogSpace
      (fun p : P => (p.2.1.1.1[p.1.1]?.getD (Boolean.Op.const false, [])).2)
      encP (encList encNat) :=
    (ComputableInLogSpace.snd Boolean.encOp (encList encNat)).comp
      ((ComputableInLogSpace.optionGetD (encOut := encPair Boolean.encOp (encList encNat))
        (Boolean.Op.const false, [])).comp hgateOpt)
  have hchildIdx : ComputableInLogSpace (fun p : P => if p.1.2 then (1 : ℕ) else 0) encP encUnary :=
    ((ComputableInLogSpace.of_finite (fun b : Bool => if b then (1 : ℕ) else 0) :
        ComputableInLogSpace _ encBool encUnary)).comp hright
  have hlog : ComputableInLogSpace lookupGateChild encP encNat := by
    refine ((ComputableInLogSpace.optionGetD 0).comp
      ((ComputableInLogSpace.getElem? encNat).comp
        (ComputableInLogSpace.pair hargs hchildIdx))).congr_fun fun p => ?_
    simp only [Function.comp_apply, lookupGateChild]
    cases p.2.1.1.1[p.1.1]? with
    | none => cases p.1.2 <;> rfl
    | some g => rfl
  refine hlog.inSpace_context ⟨1, fun p => ?_⟩
  have hle := length_encNat_le_log2 (lookupGateChild_le_length p)
  dsimp only
  omega

private theorem inspectGate_inSpace :
    ComputableInSpace inspectGate (encPair encNat encValidCircuit) encInspectResult
      fun p => (encNat p.1).length + Nat.log2 (encValidCircuit p.2).length := by
  let P := ℕ × ValidCircuitInput
  let encP : P ↪ List Bool := encPair encNat encValidCircuit
  have hgs : ComputableInLogSpace (fun p : P => p.2.1.1.1) encP (encList Boolean.encGate) :=
    ((ComputableInLogSpace.fst (encList Boolean.encGate) (encList encNat)).comp
      ((ComputableInLogSpace.fst Boolean.encCode encBits).comp
        ((ComputableInLogSpace.of_eq (f := Subtype.val) fun _ => rfl).comp
          (ComputableInLogSpace.snd encNat encValidCircuit))))
  have hidx : ComputableInLogSpace (fun p : P => p.1) encP encNat :=
    ComputableInLogSpace.fst encNat encValidCircuit
  have hgateOpt : ComputableInLogSpace (fun p : P => p.2.1.1.1[p.1]?) encP
      (encOption Boolean.encGate) :=
    (computableInLogSpace_listGetElem?_binary Boolean.encGate).comp
      (ComputableInLogSpace.pair hgs hidx)
  have hopOpt : ComputableInLogSpace (fun p : P => (p.2.1.1.1[p.1]?).map Prod.fst) encP
      (encOption Boolean.encOp) := by
    have hisSome : ComputableInLogSpace (Option.isSome : Option (Boolean.Op × List ℕ) → Bool)
        (encOption Boolean.encGate) encBool :=
      ComputableInLogSpace.of_isEmpty_ite false
        (fun o ho => by cases o <;> simp_all)
        ((ComputableInLogSpace.const true).congr_fun fun o => by
          cases ho : o.1 with
          | none =>
            have hprop := o.2
            rw [ho] at hprop
            simp at hprop
          | some _ => simp [ho])
    have hnone : ComputableInLogSpace (fun p : P => p.2.1.1.1[p.1]?.isSome) encP encBool :=
      hisSome.comp hgateOpt
    have hsomeOp : ComputableInLogSpace
        (fun p : P => some ((p.2.1.1.1[p.1]?.getD (Boolean.Op.const false, [])).1)) encP
        (encOption Boolean.encOp) :=
      ComputableInLogSpace.optionSome.comp
        ((ComputableInLogSpace.fst Boolean.encOp (encList encNat)).comp
          ((ComputableInLogSpace.optionGetD (encOut := encPair Boolean.encOp (encList encNat))
            (Boolean.Op.const false, [])).comp hgateOpt))
    refine (ComputableInLogSpace.ite hnone hsomeOp (ComputableInLogSpace.const none)).congr_fun
      fun p => ?_
    cases p.2.1.1.1[p.1]? <;> rfl
  let decodeOp : Option Boolean.Op → InspectResult
    | some (.const b) => .val b
    | some .not => .isNot
    | some .and => .isAnd
    | some .or => .isOr
    | none => .val false
  have hlog : ComputableInLogSpace inspectGate encP encInspectResult := by
    refine ((ComputableInLogSpace.of_finite decodeOp).comp hopOpt).congr_fun fun p => ?_
    simp only [Function.comp_apply, inspectGate]
    cases hg : p.2.1.1.1[p.1]? with
    | none => rfl
    | some g =>
      rcases g with ⟨op, ws⟩
      cases op <;> rfl
  obtain ⟨cR, hcR⟩ : ∃ cR, ∀ r : InspectResult, (encInspectResult r).length ≤ cR := by
    classical
    let _ : Fintype InspectResult := Fintype.ofFinite InspectResult
    exact ⟨Finset.univ.sup (fun r => (encInspectResult r).length),
      fun r => Finset.le_sup (f := fun r => (encInspectResult r).length) (Finset.mem_univ r)⟩
  refine hlog.inSpace_context ⟨cR, fun p => ?_⟩
  have h1 := hcR (inspectGate p)
  dsimp only
  nlinarith

private theorem lookupInputBit_inSpace :
    ComputableInSpace lookupInputBit (encPair encNat encValidCircuit) encBool
      fun p => (encNat p.1).length + Nat.log2 (encValidCircuit p.2).length := by
  let P := ℕ × ValidCircuitInput
  let encP : P ↪ List Bool := encPair encNat encValidCircuit
  have hx : ComputableInLogSpace (fun p : P => p.2.1.2) encP encBits :=
    (ComputableInLogSpace.snd Boolean.encCode encBits).comp
      ((ComputableInLogSpace.of_eq (f := Subtype.val) fun _ => rfl).comp
        (ComputableInLogSpace.snd encNat encValidCircuit))
  have hw : ComputableInLogSpace (fun p : P => p.1) encP encNat :=
    ComputableInLogSpace.fst encNat encValidCircuit
  have hlog : ComputableInLogSpace lookupInputBit encP encBool :=
    (ComputableInLogSpace.optionGetD false).comp
      (computableInLogSpace_bitsGetElem?.comp (ComputableInLogSpace.pair hx hw))
  refine hlog.inSpace_context ⟨1, fun p => ?_⟩
  simp only [encBool_apply, List.length_singleton]
  omega

private theorem wireStep_inSpace :
    ComputableInSpace (fun p : (ℕ × EvalFrame) × ValidCircuitInput => wireStep p.1.2 p.1.1 p.2)
      (encPair (encPair encNat encFrame) encValidCircuit) encNat
      fun p => (encPair encNat encFrame p.1).length + Nat.log2 (encValidCircuit p.2).length := by
  let P := (ℕ × EvalFrame) × ValidCircuitInput
  let encP : P ↪ List Bool := encPair (encPair encNat encFrame) encValidCircuit
  let S (p : P) : ℕ := (encPair encNat encFrame p.1).length + Nat.log2 (encValidCircuit p.2).length
  have hreg : ComputableInSpace (fun p : P => p.1) encP (encPair encNat encFrame) S :=
    (ComputableInLogSpace.fst (encPair encNat encFrame) encValidCircuit).inSpace_context
      ⟨1, fun p => by dsimp only; omega⟩
  have hw : ComputableInSpace (fun p : P => p.1.1) encP encNat S := hreg.fst'
  have hf : ComputableInSpace (fun p : P => p.1.2) encP encFrame S := hreg.snd'
  have hn : ComputableInSpace (fun p : P => validInputLen p.2) encP encNat S :=
    validInputLen_inSpace.comp_logSpace_context (S := fun a => Nat.log2 (encValidCircuit a).length)
      (ComputableInLogSpace.snd (encPair encNat encFrame) encValidCircuit)
      ⟨1, fun p => by dsimp only; omega⟩ (fun _ => le_rfl)
  have hsub : ComputableInSpace (fun p : P => (p.1.1 - p.2.1.2.length, p.1.2.isRightChild))
      encP (encPair encNat encBool) S :=
    ComputableInSpace.budget_prod (ComputableInSpace.budget_natSub hw hn)
      (ComputableInSpace.budget_finite EvalFrame.isRightChild hf)
  have hlook : ComputableInSpace
      (fun q : (ℕ × Bool) × P => lookupGateChild (q.1, q.2.2))
      (encPair (encPair encNat encBool) encP) encNat
      fun q => (encPair encNat encBool q.1).length + S q.2 := by
    have hrearr : ComputableInLogSpace (fun q : (ℕ × Bool) × P => (q.1, q.2.2))
        (encPair (encPair encNat encBool) encP)
        (encPair (encPair encNat encBool) encValidCircuit) :=
      ComputableInLogSpace.pair
        (ComputableInLogSpace.fst (encPair encNat encBool) encP)
        ((ComputableInLogSpace.snd (encPair encNat encFrame) encValidCircuit).comp
          (ComputableInLogSpace.snd (encPair encNat encBool) encP))
    exact (lookupGateChild_inSpace.comp_logSpace hrearr).weaken ⟨5, fun q => by
      have hlog := log2_length_encPair_le (encPair encNat encBool) encP q
      have hlog2 := log2_length_encPair_le (encPair encNat encFrame) encValidCircuit q.2
      dsimp only [S, encP] at *
      omega⟩
  have hgate : ComputableInSpace
      (fun p : P => lookupGateChild ((p.1.1 - p.2.1.2.length, p.1.2.isRightChild), p.2))
      encP encNat S := by
    refine (ComputableInSpace.bindWith hsub hlook).weaken ⟨5, fun p => ?_⟩
    have hlog := log2_length_encPair_le (encPair encNat encFrame) encValidCircuit p
    change S p + S p + Nat.log2 (encPair (encPair encNat encFrame) encValidCircuit p).length ≤
      5 * (S p + 1)
    dsimp only [S] at hlog ⊢
    omega
  refine (ComputableInSpace.budget_ite (ComputableInSpace.budget_natLt hw hn) hw hgate).of_enc_eq
    fun p => ?_
  by_cases h : p.1.1 < p.2.1.2.length <;> simp [wireStep, validInputLen, h]

private theorem wireAtPath_inSpace :
    ComputableInSpace (fun p : List EvalFrame × ValidCircuitInput => wireAtPath p.1 p.2)
      (encPair (encList encFrame) encValidCircuit) encNat
      fun p => (encList encFrame p.1).length + Nat.log2 (encValidCircuit p.2).length := by
  let A := List EvalFrame × ValidCircuitInput
  let encA : A ↪ List Bool := encPair (encList encFrame) encValidCircuit
  let R := ℕ × List EvalFrame
  let encR : R ↪ List Bool := encPair encNat (encList encFrame)
  let SA (a : A) : ℕ := (encList encFrame a.1).length + Nat.log2 (encValidCircuit a.2).length
  let init (a : A) : R := (validOutput0 a.2, a.1.reverse)
  let step (q : R × A) : Option R :=
    if q.1.2.isEmpty then none
    else some (wireStep (q.1.2.headD default) q.1.1 q.2.2, q.1.2.tail)
  have hinit : ComputableInSpace init encA encR SA := by
    have h0 : ComputableInSpace (fun a : A => validOutput0 a.2) encA encNat SA :=
      validOutput0_inSpace.comp_logSpace_context (S := fun a => Nat.log2 (encValidCircuit a).length)
        (ComputableInLogSpace.snd (encList encFrame) encValidCircuit)
        ⟨1, fun a => by dsimp only; omega⟩ (fun _ => le_rfl)
    have hrev : ComputableInSpace (fun a : A => a.1.reverse) encA (encList encFrame) SA :=
      ComputableInSpace.budget_comp_linear (listReverse_inSpace encFrame)
        ((ComputableInLogSpace.fst (encList encFrame) encValidCircuit).inSpace_context
          ⟨1, fun a => by dsimp only; omega⟩)
    exact ComputableInSpace.budget_prod h0 hrev
  have hstep : ComputableInSpace step (encPair encR encA) (encOption encR)
      fun q => (encR q.1).length + SA q.2 := by
    let Q := R × A
    let encQ : Q ↪ List Bool := encPair encR encA
    let TQ (q : Q) : ℕ := (encR q.1).length + SA q.2
    have hlogA : ∀ a : A, Nat.log2 (encA a).length ≤ 2 * SA a + 2 := fun a => by
      have h := log2_length_encPair_le (encList encFrame) encValidCircuit a
      dsimp only [encA, SA] at *
      omega
    have hr : ComputableInSpace (fun q : Q => q.1) encQ encR TQ :=
      ((ComputableInLogSpace.fst encR encA).inSpace_context
          ⟨1, fun q => by dsimp only; omega⟩).weaken
        ⟨3, fun q => by
          have := hlogA q.2
          dsimp only [TQ]
          omega⟩
    have hw : ComputableInSpace (fun q : Q => q.1.1) encQ encNat TQ := hr.fst'
    have hrem : ComputableInSpace (fun q : Q => q.1.2) encQ (encList encFrame) TQ := hr.snd'
    have hwf : ComputableInSpace (fun q : Q => (q.1.1, q.1.2.headD default))
        encQ (encPair encNat encFrame) TQ :=
      ComputableInSpace.budget_prod hw (ComputableInSpace.budget_headD default hrem)
    have hws_ctx : ComputableInSpace
        (fun x : (ℕ × EvalFrame) × Q => wireStep x.1.2 x.1.1 x.2.2.2)
        (encPair (encPair encNat encFrame) encQ) encNat
        fun x => (encPair encNat encFrame x.1).length + TQ x.2 := by
      have hrearr : ComputableInLogSpace (fun x : (ℕ × EvalFrame) × Q => (x.1, x.2.2.2))
          (encPair (encPair encNat encFrame) encQ)
          (encPair (encPair encNat encFrame) encValidCircuit) :=
        ComputableInLogSpace.pair
          (ComputableInLogSpace.fst (encPair encNat encFrame) encQ)
          ((ComputableInLogSpace.snd (encList encFrame) encValidCircuit).comp
            ((ComputableInLogSpace.snd encR encA).comp
              (ComputableInLogSpace.snd (encPair encNat encFrame) encQ)))
      exact (wireStep_inSpace.comp_logSpace hrearr).weaken ⟨8, fun x => by
        have h1 := log2_length_encPair_le (encPair encNat encFrame) encQ x
        have h2 := log2_length_encPair_le encR encA x.2
        have h3 := hlogA x.2.2
        dsimp only [TQ, SA, encQ] at *
        omega⟩
    have hnextW : ComputableInSpace
        (fun q : Q => wireStep (q.1.2.headD default) q.1.1 q.2.2) encQ encNat TQ := by
      refine (ComputableInSpace.bindWith hwf hws_ctx).weaken ⟨6, fun q => ?_⟩
      have h1 := log2_length_encPair_le encR encA q
      have h2 := hlogA q.2
      change TQ q + TQ q + Nat.log2 (encPair encR encA q).length ≤ 6 * (TQ q + 1)
      dsimp only [TQ] at h1 ⊢
      omega
    exact (ComputableInSpace.budget_ite (ComputableInSpace.budget_isEmpty hrem)
      (ComputableInSpace.budget_const none)
      (ComputableInSpace.budget_optionSome
        (ComputableInSpace.budget_prod hnextW (ComputableInSpace.budget_tail hrem)))).of_enc_eq
      fun _ => rfl
  let r (a : A) (j : ℕ) : R :=
    ((a.1.reverse.take j).foldl (fun w f => wireStep f w a.2) (validOutput0 a.2),
      a.1.reverse.drop j)
  have hlen_rev : ∀ (xs : List EvalFrame),
      (encList encFrame xs.reverse).length = (encList encFrame xs).length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.reverse_cons, encList_cons]
      have happ : encList encFrame (xs.reverse ++ [x]) =
          encList encFrame xs.reverse ++ encList encFrame [x] := by
        change (xs.reverse ++ [x]).flatMap (frame ∘ encFrame) =
          xs.reverse.flatMap (frame ∘ encFrame) ++ [x].flatMap (frame ∘ encFrame)
        exact List.flatMap_append
      rw [happ, List.length_append, List.length_append, ih, encList_cons, encList_nil,
        List.append_nil, Nat.add_comm]
  have hlen_drop : ∀ (xs : List EvalFrame) (j : ℕ),
      (encList encFrame (xs.drop j)).length ≤ (encList encFrame xs).length := by
    intro xs j
    have hsplit : xs = xs.take j ++ xs.drop j := (List.take_append_drop j xs).symm
    have happ : encList encFrame (xs.take j ++ xs.drop j) =
        encList encFrame (xs.take j) ++ encList encFrame (xs.drop j) := by
      change (xs.take j ++ xs.drop j).flatMap (frame ∘ encFrame) =
        (xs.take j).flatMap (frame ∘ encFrame) ++ (xs.drop j).flatMap (frame ∘ encFrame)
      exact List.flatMap_append
    conv_rhs => rw [hsplit, happ, List.length_append]
    omega
  have hr_wire_le : ∀ (a : A) (j : ℕ), (r a j).1 ≤ (encValidCircuit a.2).length := by
    intro a j
    dsimp only [r]
    suffices ∀ (fs : List EvalFrame) (w : ℕ), w ≤ (encValidCircuit a.2).length →
        fs.foldl (fun w f => wireStep f w a.2) w ≤ (encValidCircuit a.2).length from
      this (a.1.reverse.take j) (validOutput0 a.2) (validOutput0_le_length a.2)
    intro fs
    induction fs with
    | nil => intro w hw; exact hw
    | cons f fs ih => intro w hw; exact ih _ (wireStep_le_of_le f w a.2 hw)
  have hloop := ComputableInSpace.loopWith (encA := encA) (encR := encR) (step := step)
    (init := init) (S := SA) (B := fun a => 4 * SA a + 3) r (fun a => a.1.length)
    hinit hstep
    (fun a => by simp [r, init])
    (fun a j hj => by
      have hlt : j < a.1.reverse.length := by simpa using hj
      have hdrop : a.1.reverse.drop j = a.1.reverse[j] :: a.1.reverse.drop (j + 1) :=
        List.drop_eq_getElem_cons hlt
      simp only [r, step, hdrop, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, List.take_succ_eq_append_getElem hlt,
        List.foldl_append, List.foldl_cons, List.foldl_nil])
    (fun a => by
      have hnil : a.1.reverse.drop a.1.length = [] := by simp
      simp [r, step, hnil])
    (fun a j _ => by
      have hwlen : (encNat (r a j).1).length ≤ Nat.log2 (encValidCircuit a.2).length + 1 :=
        length_encNat_le_log2 (hr_wire_le a j)
      have hremlen : (encList encFrame (r a j).2).length ≤ (encList encFrame a.1).length :=
        (hlen_drop a.1.reverse j).trans (hlen_rev a.1).le
      change (encPair encNat (encList encFrame) (r a j)).length + SA a ≤ 4 * SA a + 3
      rw [length_encPair]
      dsimp only [SA] at *
      omega)
  refine (hloop.fst'.of_enc_eq fun a => ?_).weaken ⟨8, fun a => ?_⟩
  · have htake : a.1.reverse.take a.1.length = a.1.reverse := by simp
    simp [r, wireAtPath, htake]
  · have hlog := log2_length_encPair_le (encList encFrame) encValidCircuit a
    dsimp only [SA, encA] at *
    omega

private theorem inspectWire_inSpace :
    ComputableInSpace (fun p : ℕ × ValidCircuitInput => inspectWire p.1 p.2)
      (encPair encNat encValidCircuit) encInspectResult
      fun p => (encNat p.1).length + Nat.log2 (encValidCircuit p.2).length := by
  let P := ℕ × ValidCircuitInput
  let encP : P ↪ List Bool := encPair encNat encValidCircuit
  let SP (p : P) : ℕ := (encNat p.1).length + Nat.log2 (encValidCircuit p.2).length
  have hw : ComputableInSpace (fun p : P => p.1) encP encNat SP :=
    (ComputableInLogSpace.fst encNat encValidCircuit).inSpace_context
      ⟨1, fun p => by dsimp only; omega⟩
  have hn : ComputableInSpace (fun p : P => validInputLen p.2) encP encNat SP :=
    validInputLen_inSpace.comp_logSpace_context (S := fun a => Nat.log2 (encValidCircuit a).length)
      (ComputableInLogSpace.snd encNat encValidCircuit)
      ⟨1, fun p => by dsimp only; omega⟩ (fun _ => le_rfl)
  have hbit : ComputableInSpace (fun p : P => InspectResult.val (lookupInputBit p))
      encP encInspectResult SP :=
    ComputableInSpace.budget_finite InspectResult.val lookupInputBit_inSpace
  have hsub : ComputableInSpace (fun p : P => p.1 - p.2.1.2.length) encP encNat SP :=
    ComputableInSpace.budget_natSub hw hn
  have hgate_ctx : ComputableInSpace (fun q : ℕ × P => inspectGate (q.1, q.2.2))
      (encPair encNat encP) encInspectResult fun q => (encNat q.1).length + SP q.2 := by
    have hrearr : ComputableInLogSpace (fun q : ℕ × P => (q.1, q.2.2))
        (encPair encNat encP) (encPair encNat encValidCircuit) :=
      ComputableInLogSpace.pair (ComputableInLogSpace.fst encNat encP)
        ((ComputableInLogSpace.snd encNat encValidCircuit).comp
          (ComputableInLogSpace.snd encNat encP))
    exact (inspectGate_inSpace.comp_logSpace hrearr).weaken ⟨5, fun q => by
      have h1 := log2_length_encPair_le encNat encP q
      have h2 := log2_length_encPair_le encNat encValidCircuit q.2
      dsimp only [SP, encP] at *
      omega⟩
  have hgate : ComputableInSpace (fun p : P => inspectGate (p.1 - p.2.1.2.length, p.2))
      encP encInspectResult SP := by
    refine (ComputableInSpace.bindWith hsub hgate_ctx).weaken ⟨5, fun p => ?_⟩
    have h1 := log2_length_encPair_le encNat encValidCircuit p
    change SP p + SP p + Nat.log2 (encPair encNat encValidCircuit p).length ≤ 5 * (SP p + 1)
    dsimp only [SP] at h1 ⊢
    omega
  refine (ComputableInSpace.budget_ite (ComputableInSpace.budget_natLt hw hn) hbit hgate).of_enc_eq
    fun p => ?_
  by_cases h : p.1 < p.2.1.2.length <;> simp [inspectWire, validInputLen, h]

private theorem dfsStep_inSpace :
    ComputableInSpace dfsStep
      (encPair (encPair (encList encFrame) (encOption encBool)) encValidCircuit)
      (encOption (encPair (encList encFrame) (encOption encBool)))
      fun p => (encPair (encList encFrame) (encOption encBool) p.1).length +
        Nat.log2 (encValidCircuit p.2).length := by
  let S := List EvalFrame × Option Bool
  let encS : S ↪ List Bool := encPair (encList encFrame) (encOption encBool)
  let P := S × ValidCircuitInput
  let encP : P ↪ List Bool := encPair encS encValidCircuit
  let TP (p : P) : ℕ := (encS p.1).length + Nat.log2 (encValidCircuit p.2).length
  have hs : ComputableInSpace (fun p : P => p.1) encP encS TP :=
    (ComputableInLogSpace.fst encS encValidCircuit).inSpace_context
      ⟨1, fun p => by dsimp only; omega⟩
  have hstack : ComputableInSpace (fun p : P => p.1.1) encP (encList encFrame) TP := hs.fst'
  have hret : ComputableInSpace (fun p : P => p.1.2) encP (encOption encBool) TP := hs.snd'
  have hb : ComputableInSpace (fun p : P => p.1.2.getD false) encP encBool TP :=
    ComputableInSpace.budget_optionGetD false hret
  have hhead : ComputableInSpace (fun p : P => p.1.1.headD default) encP encFrame TP :=
    ComputableInSpace.budget_headD default hstack
  have htail : ComputableInSpace (fun p : P => p.1.1.tail) encP (encList encFrame) TP :=
    ComputableInSpace.budget_tail hstack
  -- Branch 1: `retVal = none` (descend using `wireAtPath` + `inspectWire`)
  have hwire : ComputableInSpace (fun p : P => wireAtPath p.1.1 p.2) encP encNat TP := by
    have hrearr : ComputableInLogSpace (fun p : P => (p.1.1, p.2))
        encP (encPair (encList encFrame) encValidCircuit) :=
      ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst (encList encFrame) (encOption encBool)).comp
          (ComputableInLogSpace.fst encS encValidCircuit))
        (ComputableInLogSpace.snd encS encValidCircuit)
    exact (wireAtPath_inSpace.comp_logSpace hrearr).weaken ⟨3, fun p => by
      have hlog := log2_length_encPair_le encS encValidCircuit p
      have hpair := length_encPair (enc₁ := encList encFrame) (enc₂ := encOption encBool) p.1
      change (encList encFrame p.1.1).length + Nat.log2 (encValidCircuit p.2).length +
          Nat.log2 (encPair encS encValidCircuit p).length ≤ 3 * (TP p + 1)
      dsimp only [TP, encS] at hlog hpair ⊢
      omega⟩
  have hinsp_ctx : ComputableInSpace (fun q : ℕ × P => inspectWire q.1 q.2.2)
      (encPair encNat encP) encInspectResult fun q => (encNat q.1).length + TP q.2 := by
    have hrearr : ComputableInLogSpace (fun q : ℕ × P => (q.1, q.2.2))
        (encPair encNat encP) (encPair encNat encValidCircuit) :=
      ComputableInLogSpace.pair (ComputableInLogSpace.fst encNat encP)
        ((ComputableInLogSpace.snd encS encValidCircuit).comp
          (ComputableInLogSpace.snd encNat encP))
    exact (inspectWire_inSpace.comp_logSpace hrearr).weaken ⟨5, fun q => by
      have h1 := log2_length_encPair_le encNat encP q
      have h2 := log2_length_encPair_le encS encValidCircuit q.2
      dsimp only [TP, encP] at *
      omega⟩
  have hinsp : ComputableInSpace (fun p : P => inspectWire (wireAtPath p.1.1 p.2) p.2)
      encP encInspectResult TP := by
    refine (ComputableInSpace.bindWith hwire hinsp_ctx).weaken ⟨5, fun p => ?_⟩
    have h1 := log2_length_encPair_le encS encValidCircuit p
    change TP p + TP p + Nat.log2 (encPair encS encValidCircuit p).length ≤ 5 * (TP p + 1)
    dsimp only [TP] at h1 ⊢
    omega
  have hdescIsVal : ComputableInSpace (fun p : P =>
      match inspectWire (wireAtPath p.1.1 p.2) p.2 with | .val _ => true | _ => false)
      encP encBool TP :=
    ComputableInSpace.budget_finite
      (fun r : InspectResult => match r with | .val _ => true | _ => false) hinsp
  have hdescVal : ComputableInSpace (fun p : P =>
      match inspectWire (wireAtPath p.1.1 p.2) p.2 with | .val b => b | _ => false)
      encP encBool TP :=
    ComputableInSpace.budget_finite
      (fun r : InspectResult => match r with | .val b => b | _ => false) hinsp
  have hdescPush : ComputableInSpace (fun p : P =>
      match inspectWire (wireAtPath p.1.1 p.2) p.2 with
      | .isNot => EvalFrame.unaryNot
      | .isAnd => EvalFrame.leftAnd
      | _ => EvalFrame.leftOr) encP encFrame TP :=
    ComputableInSpace.budget_finite
      (fun r : InspectResult => match r with
        | .isNot => EvalFrame.unaryNot | .isAnd => EvalFrame.leftAnd | _ => EvalFrame.leftOr)
      hinsp
  have hbranchNone : ComputableInSpace (fun p : P =>
      match inspectWire (wireAtPath p.1.1 p.2) p.2 with
      | .val b => some (p.1.1, some b)
      | .isNot => some (.unaryNot :: p.1.1, none)
      | .isAnd => some (.leftAnd :: p.1.1, none)
      | .isOr => some (.leftOr :: p.1.1, none)) encP (encOption encS) TP := by
    refine (ComputableInSpace.budget_ite hdescIsVal
      (ComputableInSpace.budget_optionSome
        (ComputableInSpace.budget_prod hstack (ComputableInSpace.budget_optionSome hdescVal)))
      (ComputableInSpace.budget_optionSome
        (ComputableInSpace.budget_prod (ComputableInSpace.budget_cons hdescPush hstack)
          (ComputableInSpace.budget_const none)))).of_enc_eq fun p => ?_
    cases inspectWire (wireAtPath p.1.1 p.2) p.2 <;> rfl
  -- Branch 2: `retVal = some b` (pop/advance frame)
  have hfb := ComputableInSpace.budget_prod hhead hb
  have hisSwitch : ComputableInSpace (fun p : P =>
      match p.1.1.headD default with | .leftAnd | .leftOr => true | _ => false) encP encBool TP :=
    ComputableInSpace.budget_finite
      (fun f : EvalFrame => match f with | .leftAnd | .leftOr => true | _ => false) hhead
  have hswitchFrame : ComputableInSpace (fun p : P =>
      match p.1.1.headD default with
      | .leftAnd => EvalFrame.rightAnd (p.1.2.getD false)
      | _ => EvalFrame.rightOr (p.1.2.getD false)) encP encFrame TP :=
    ComputableInSpace.budget_finite
      (fun x : EvalFrame × Bool => match x.1 with
        | .leftAnd => EvalFrame.rightAnd x.2 | _ => EvalFrame.rightOr x.2) hfb
  have hpopVal : ComputableInSpace (fun p : P =>
      match p.1.1.headD default with
      | .unaryNot => !(p.1.2.getD false)
      | .rightAnd lhs => lhs && p.1.2.getD false
      | .rightOr lhs => lhs || p.1.2.getD false
      | _ => false) encP encBool TP :=
    ComputableInSpace.budget_finite
      (fun x : EvalFrame × Bool => match x.1 with
        | .unaryNot => !x.2
        | .rightAnd lhs => lhs && x.2
        | .rightOr lhs => lhs || x.2
        | _ => false) hfb
  have hbranchSome : ComputableInSpace (fun p : P =>
      let b := p.1.2.getD false
      match p.1.1 with
      | [] => none
      | .unaryNot :: rest => some (rest, some (!b))
      | .leftAnd :: rest => some (.rightAnd b :: rest, none)
      | .rightAnd lhs :: rest => some (rest, some (lhs && b))
      | .leftOr :: rest => some (.rightOr b :: rest, none)
      | .rightOr lhs :: rest => some (rest, some (lhs || b))) encP (encOption encS) TP := by
    refine (ComputableInSpace.budget_ite (ComputableInSpace.budget_isEmpty hstack)
      (ComputableInSpace.budget_const none)
      (ComputableInSpace.budget_ite hisSwitch
        (ComputableInSpace.budget_optionSome
          (ComputableInSpace.budget_prod (ComputableInSpace.budget_cons hswitchFrame htail)
            (ComputableInSpace.budget_const none)))
        (ComputableInSpace.budget_optionSome
          (ComputableInSpace.budget_prod htail
            (ComputableInSpace.budget_optionSome hpopVal))))).of_enc_eq fun p => ?_
    cases p.1.1 with
    | nil => rfl
    | cons f rest => cases f <;> rfl
  refine (ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hret)
    hbranchSome hbranchNone).of_enc_eq fun p => ?_
  rcases p with ⟨⟨st, rv⟩, a⟩
  cases rv with
  | none =>
    simp only [dfsStep, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    cases inspectWire (wireAtPath st a) a <;> rfl
  | some b =>
    simp only [dfsStep, Option.isSome_some, Option.getD_some, ↓reduceIte]
    cases st with
    | nil => rfl
    | cons f rest => cases f <;> rfl

/-! #### Exactness and depth-bounded stack height of the DFS evaluator -/

/-- One transition of the DFS evaluator, staying fixed once `dfsStep` returns `none`. -/
private def dfsIter (a : ValidCircuitInput) (s : List EvalFrame × Option Bool) :
    List EvalFrame × Option Bool :=
  (dfsStep (s, a)).getD s

/-- Helper combining two consecutive non-halting segments of `dfsIter`. -/
private theorem dfsIter_concat {a : ValidCircuitInput} {s₀ s₁ s₂ : List EvalFrame × Option Bool}
    {N₁ N₂ B : ℕ}
    (h1 : (∀ j < N₁, (dfsStep ((dfsIter a)^[j] s₀, a)).isSome) ∧
      (dfsIter a)^[N₁] s₀ = s₁ ∧ ∀ j ≤ N₁, ((dfsIter a)^[j] s₀).1.length ≤ B)
    (h2 : (∀ j < N₂, (dfsStep ((dfsIter a)^[j] s₁, a)).isSome) ∧
      (dfsIter a)^[N₂] s₁ = s₂ ∧ ∀ j ≤ N₂, ((dfsIter a)^[j] s₁).1.length ≤ B) :
    (∀ j < N₁ + N₂, (dfsStep ((dfsIter a)^[j] s₀, a)).isSome) ∧
      (dfsIter a)^[N₁ + N₂] s₀ = s₂ ∧ ∀ j ≤ N₁ + N₂, ((dfsIter a)^[j] s₀).1.length ≤ B := by
  refine ⟨fun j hj => ?_, ?_, fun j hj => ?_⟩
  · by_cases hlt : j < N₁
    · exact h1.1 j hlt
    · have := h2.1 (j - N₁) (by omega)
      rwa [← h1.2.1, ← Function.iterate_add_apply, show j - N₁ + N₁ = j by omega] at this
  · rw [Nat.add_comm N₁ N₂, Function.iterate_add_apply, h1.2.1, h2.2.1]
  · by_cases hle : j ≤ N₁
    · exact h1.2.2 j hle
    · have := h2.2.2 (j - N₁) (by omega)
      rwa [← h1.2.1, ← Function.iterate_add_apply, show j - N₁ + N₁ = j by omega] at this

/-- Single-step segment of `dfsIter`. -/
private theorem dfsIter_one {a : ValidCircuitInput} {s₀ s₁ : List EvalFrame × Option Bool} {B : ℕ}
    (hstep : dfsStep (s₀, a) = some s₁) (hb0 : s₀.1.length ≤ B) (hb1 : s₁.1.length ≤ B) :
    (∀ j < 1, (dfsStep ((dfsIter a)^[j] s₀, a)).isSome) ∧
      (dfsIter a)^[1] s₀ = s₁ ∧ ∀ j ≤ 1, ((dfsIter a)^[j] s₀).1.length ≤ B := by
  refine ⟨fun j hj => ?_, ?_, fun j hj => ?_⟩
  · obtain rfl : j = 0 := by omega
    simp [hstep]
  · simp [dfsIter, hstep]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · exact hb0
    · simpa [dfsIter, hstep] using hb1

/-- Exact correctness and stack-depth bound of the constant-width DFS evaluator on every wire
`w` of a valid circuit `C`: starting at `(stack, none)` pointing to `w`, the evaluator returns
`(stack, some (trace w))` while pushing at most `wireDepths w` additional stack frames. -/
private theorem dfsRun_wire_spec (a : ValidCircuitInput)
    (C : Circuit Boolean.signature a.1.2.length 1) (hC : a.1.1 = C.code) :
    ∀ (d : ℕ) (w : Wire a.1.2.length C.size) (stack : List EvalFrame),
      C.program.wireDepths w ≤ d →
      wireAtPath stack a = w.toNat →
      ∃ N,
        (∀ j < N, (dfsStep ((dfsIter a)^[j] (stack, none), a)).isSome) ∧
        (dfsIter a)^[N] (stack, none) =
          (stack, some (C.program.trace Boolean.interpretation (fun i => a.1.2[i.val]) w)) ∧
        ∀ j ≤ N, ((dfsIter a)^[j] (stack, none)).1.length ≤ stack.length + d := by
  intro d
  induction d with
  | zero =>
    intro w stack hwd hpath
    cases w with
    | input i =>
      have hinsp : inspectWire (wireAtPath stack a) a = .val a.1.2[i.val] := by
        rw [hpath, Wire.toNat_input]
        simp only [inspectWire, i.isLt, ↓reduceIte, lookupInputBit,
          List.getElem?_eq_getElem i.isLt, Option.getD_some]
      have hstep : dfsStep ((stack, none), a) = some (stack, some a.1.2[i.val]) := by
        simp [dfsStep, hinsp]
      exact ⟨1, dfsIter_one hstep (by dsimp; omega) (by dsimp; omega)⟩
    | gate j =>
      rw [Program.wireDepths_gateWire, Program.depths_eq_depth_lines, Line.depth] at hwd
      omega
  | succ d ih =>
    intro w stack hwd hpath
    cases w with
    | input i =>
      have hinsp : inspectWire (wireAtPath stack a) a = .val a.1.2[i.val] := by
        rw [hpath, Wire.toNat_input]
        simp only [inspectWire, i.isLt, ↓reduceIte, lookupInputBit,
          List.getElem?_eq_getElem i.isLt, Option.getD_some]
      have hstep : dfsStep ((stack, none), a) = some (stack, some a.1.2[i.val]) := by
        simp [dfsStep, hinsp]
      exact ⟨1, dfsIter_one hstep (by dsimp; omega) (by dsimp; omega)⟩
    | gate j =>
      have hge : ¬ (a.1.2.length + j.val < a.1.2.length) := by omega
      have hsub : a.1.2.length + j.val - a.1.2.length = j.val := Nat.add_sub_cancel_left _ _
      have hcodej : a.1.1.1[j.val]? = some (C.program.lines j).code := by
        rw [hC]; exact program_code_getElem C.program j.val j.isLt
      have hchildDepth : ∀ u : Fin (Boolean.signature.Arity (C.program.lines j).op),
          C.program.wireDepths ((C.program.lines j).wires u) ≤ d := by
        rw [Program.wireDepths_gateWire, Program.depths_eq_depth_lines] at hwd
        exact (Line.depth_le_add_one_iff _ _).mp hwd
      have htrace : C.program.trace Boolean.interpretation (fun i => a.1.2[i.val]) (Wire.gate j) =
          Boolean.interpretation (C.program.lines j).op
            (fun u => C.program.trace Boolean.interpretation (fun i => a.1.2[i.val])
              ((C.program.lines j).wires u)) := by
        rw [Program.trace_gate]
      rcases hline : C.program.lines j with ⟨op, ws⟩
      have hcd : ∀ u : Fin (Boolean.signature.Arity op), C.program.wireDepths (ws u) ≤ d := by
        revert hchildDepth; rw [hline]; intro h; exact h
      rw [hline] at hcodej htrace
      dsimp only at htrace
      cases op with
      | const b =>
        have hinsp : inspectWire (wireAtPath stack a) a = .val b := by
          rw [hpath, Wire.toNat_gate]
          simp [inspectWire, hge, hsub, inspectGate, hcodej, Line.code]
        have hstep : dfsStep ((stack, none), a) = some (stack, some b) := by
          simp [dfsStep, hinsp]
        refine ⟨1, ?_⟩
        rw [htrace]
        exact dfsIter_one hstep (by dsimp; omega) (by dsimp; omega)
      | not =>
        have hinsp : inspectWire (wireAtPath stack a) a = .isNot := by
          rw [hpath, Wire.toNat_gate]
          simp [inspectWire, hge, hsub, inspectGate, hcodej, Line.code]
        have hs0 : dfsStep ((stack, none), a) = some (.unaryNot :: stack, none) := by
          simp [dfsStep, hinsp]
        have hpath0 : wireAtPath (.unaryNot :: stack) a = (ws 0).toNat := by
          rw [wireAtPath_cons, hpath, Wire.toNat_gate]
          simp [wireStep, hge, hsub, lookupGateChild, hcodej, EvalFrame.isRightChild, Line.code]
        obtain ⟨N₀, h0⟩ := ih (ws 0) (.unaryNot :: stack) (hcd 0) hpath0
        have h0' : (∀ j < N₀, (dfsStep ((dfsIter a)^[j] (.unaryNot :: stack, none), a)).isSome) ∧
            (dfsIter a)^[N₀] (.unaryNot :: stack, none) =
              (.unaryNot :: stack, some (C.program.trace Boolean.interpretation
                (fun i => a.1.2[i.val]) (ws 0))) ∧
            ∀ j ≤ N₀, ((dfsIter a)^[j] (.unaryNot :: stack, none)).1.length ≤
              stack.length + (d + 1) :=
          ⟨h0.1, h0.2.1, fun j hj => (h0.2.2 j hj).trans (by simp; omega)⟩
        have hs1 : dfsStep ((.unaryNot :: stack,
              some (C.program.trace Boolean.interpretation (fun i => a.1.2[i.val]) (ws 0))), a) =
            some (stack, some (!(C.program.trace Boolean.interpretation
              (fun i => a.1.2[i.val]) (ws 0)))) := rfl
        have hseg1 := dfsIter_concat (dfsIter_one hs0 (by dsimp; omega) (by simp)) h0'
        have hseg2 := dfsIter_concat hseg1 (dfsIter_one hs1 (by simp) (by dsimp; omega))
        refine ⟨1 + N₀ + 1, ?_⟩
        rw [htrace]
        exact hseg2
      | and =>
        have hinsp : inspectWire (wireAtPath stack a) a = .isAnd := by
          rw [hpath, Wire.toNat_gate]
          simp [inspectWire, hge, hsub, inspectGate, hcodej, Line.code]
        have hs0 : dfsStep ((stack, none), a) = some (.leftAnd :: stack, none) := by
          simp [dfsStep, hinsp]
        have hpath0 : wireAtPath (.leftAnd :: stack) a = (ws 0).toNat := by
          rw [wireAtPath_cons, hpath, Wire.toNat_gate]
          simp [wireStep, hge, hsub, lookupGateChild, hcodej, EvalFrame.isRightChild, Line.code]
        obtain ⟨N₀, h0⟩ := ih (ws 0) (.leftAnd :: stack) (hcd 0) hpath0
        set v₀ := C.program.trace Boolean.interpretation (fun i => a.1.2[i.val]) (ws 0)
        have h0' : (∀ j < N₀, (dfsStep ((dfsIter a)^[j] (.leftAnd :: stack, none), a)).isSome) ∧
            (dfsIter a)^[N₀] (.leftAnd :: stack, none) = (.leftAnd :: stack, some v₀) ∧
            ∀ j ≤ N₀, ((dfsIter a)^[j] (.leftAnd :: stack, none)).1.length ≤
              stack.length + (d + 1) :=
          ⟨h0.1, h0.2.1, fun j hj => (h0.2.2 j hj).trans (by simp; omega)⟩
        have hs1 : dfsStep ((.leftAnd :: stack, some v₀), a) =
            some (.rightAnd v₀ :: stack, none) := rfl
        have hpath1 : wireAtPath (.rightAnd v₀ :: stack) a = (ws 1).toNat := by
          rw [wireAtPath_cons, hpath, Wire.toNat_gate]
          simp [wireStep, hge, hsub, lookupGateChild, hcodej, EvalFrame.isRightChild, Line.code]
        obtain ⟨N₁, h1⟩ := ih (ws 1) (.rightAnd v₀ :: stack) (hcd 1) hpath1
        set v₁ := C.program.trace Boolean.interpretation (fun i => a.1.2[i.val]) (ws 1)
        have h1' : (∀ j < N₁,
              (dfsStep ((dfsIter a)^[j] (.rightAnd v₀ :: stack, none), a)).isSome) ∧
            (dfsIter a)^[N₁] (.rightAnd v₀ :: stack, none) = (.rightAnd v₀ :: stack, some v₁) ∧
            ∀ j ≤ N₁, ((dfsIter a)^[j] (.rightAnd v₀ :: stack, none)).1.length ≤
              stack.length + (d + 1) :=
          ⟨h1.1, h1.2.1, fun j hj => (h1.2.2 j hj).trans (by simp; omega)⟩
        have hs2 : dfsStep ((.rightAnd v₀ :: stack, some v₁), a) =
            some (stack, some (v₀ && v₁)) := rfl
        have hseg1 := dfsIter_concat (dfsIter_one hs0 (by dsimp; omega) (by simp)) h0'
        have hseg2 := dfsIter_concat hseg1 (dfsIter_one hs1 (by simp) (by simp))
        have hseg3 := dfsIter_concat hseg2 h1'
        have hseg4 := dfsIter_concat hseg3 (dfsIter_one hs2 (by simp) (by dsimp; omega))
        refine ⟨1 + N₀ + 1 + N₁ + 1, ?_⟩
        rw [htrace]
        exact hseg4
      | or =>
        have hinsp : inspectWire (wireAtPath stack a) a = .isOr := by
          rw [hpath, Wire.toNat_gate]
          simp [inspectWire, hge, hsub, inspectGate, hcodej, Line.code]
        have hs0 : dfsStep ((stack, none), a) = some (.leftOr :: stack, none) := by
          simp [dfsStep, hinsp]
        have hpath0 : wireAtPath (.leftOr :: stack) a = (ws 0).toNat := by
          rw [wireAtPath_cons, hpath, Wire.toNat_gate]
          simp [wireStep, hge, hsub, lookupGateChild, hcodej, EvalFrame.isRightChild, Line.code]
        obtain ⟨N₀, h0⟩ := ih (ws 0) (.leftOr :: stack) (hcd 0) hpath0
        set v₀ := C.program.trace Boolean.interpretation (fun i => a.1.2[i.val]) (ws 0)
        have h0' : (∀ j < N₀, (dfsStep ((dfsIter a)^[j] (.leftOr :: stack, none), a)).isSome) ∧
            (dfsIter a)^[N₀] (.leftOr :: stack, none) = (.leftOr :: stack, some v₀) ∧
            ∀ j ≤ N₀, ((dfsIter a)^[j] (.leftOr :: stack, none)).1.length ≤
              stack.length + (d + 1) :=
          ⟨h0.1, h0.2.1, fun j hj => (h0.2.2 j hj).trans (by simp; omega)⟩
        have hs1 : dfsStep ((.leftOr :: stack, some v₀), a) =
            some (.rightOr v₀ :: stack, none) := rfl
        have hpath1 : wireAtPath (.rightOr v₀ :: stack) a = (ws 1).toNat := by
          rw [wireAtPath_cons, hpath, Wire.toNat_gate]
          simp [wireStep, hge, hsub, lookupGateChild, hcodej, EvalFrame.isRightChild, Line.code]
        obtain ⟨N₁, h1⟩ := ih (ws 1) (.rightOr v₀ :: stack) (hcd 1) hpath1
        set v₁ := C.program.trace Boolean.interpretation (fun i => a.1.2[i.val]) (ws 1)
        have h1' : (∀ j < N₁,
              (dfsStep ((dfsIter a)^[j] (.rightOr v₀ :: stack, none), a)).isSome) ∧
            (dfsIter a)^[N₁] (.rightOr v₀ :: stack, none) = (.rightOr v₀ :: stack, some v₁) ∧
            ∀ j ≤ N₁, ((dfsIter a)^[j] (.rightOr v₀ :: stack, none)).1.length ≤
              stack.length + (d + 1) :=
          ⟨h1.1, h1.2.1, fun j hj => (h1.2.2 j hj).trans (by simp; omega)⟩
        have hs2 : dfsStep ((.rightOr v₀ :: stack, some v₁), a) =
            some (stack, some (v₀ || v₁)) := rfl
        have hseg1 := dfsIter_concat (dfsIter_one hs0 (by dsimp; omega) (by simp)) h0'
        have hseg2 := dfsIter_concat hseg1 (dfsIter_one hs1 (by simp) (by simp))
        have hseg3 := dfsIter_concat hseg2 h1'
        have hseg4 := dfsIter_concat hseg3 (dfsIter_one hs2 (by simp) (by dsimp; omega))
        refine ⟨1 + N₀ + 1 + N₁ + 1, ?_⟩
        rw [htrace]
        exact hseg4

/-- Semantic value of a valid single-output Boolean circuit input. -/
private noncomputable def evalValidCircuit (a : ValidCircuitInput) : Bool :=
  (Classical.choose a.2).eval Boolean.interpretation (fun i => a.1.2[i.val]) 0

/-- Depth of a valid single-output Boolean circuit input. -/
private noncomputable def validCircuitDepth (a : ValidCircuitInput) : ℕ :=
  (Classical.choose a.2).depth

/-- Evaluating `evalValidCircuit` is independent of which circuit realization of the code is
chosen, because `dfsRun_wire_spec` depends only on the serialized code `a`. -/
private theorem evalValidCircuit_eq (a : ValidCircuitInput)
    (C : Circuit Boolean.signature a.1.2.length 1) (hC : a.1.1 = C.code) :
    evalValidCircuit a = C.eval Boolean.interpretation (fun i => a.1.2[i.val]) 0 := by
  have h1 := dfsRun_wire_spec a (Classical.choose a.2) (Classical.choose_spec a.2)
    (Classical.choose a.2).depth ((Classical.choose a.2).outputs 0) []
    ((Circuit.depth_le_iff (c := Classical.choose a.2)).mp le_rfl 0)
    (by simp [wireAtPath_nil, validOutput0, Classical.choose_spec a.2, Circuit.code])
  have h2 := dfsRun_wire_spec a C hC C.depth (C.outputs 0) []
    ((Circuit.depth_le_iff (c := C)).mp le_rfl 0)
    (by simp [wireAtPath_nil, validOutput0, hC, Circuit.code])
  obtain ⟨N₁, h1s, h1e, -⟩ := h1
  obtain ⟨N₂, h2s, h2e, -⟩ := h2
  have hhalt1 : dfsStep ((dfsIter a)^[N₁] ([], none), a) = none := by rw [h1e]; rfl
  have hhalt2 : dfsStep ((dfsIter a)^[N₂] ([], none), a) = none := by rw [h2e]; rfl
  have hNeq : N₁ = N₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h2s N₁ hlt; rw [hhalt1] at this; simp at this
    · have := h1s N₂ hgt; rw [hhalt2] at this; simp at this
  subst hNeq
  have hpair := h1e.symm.trans h2e
  exact Option.some.inj (Prod.mk.inj hpair).2

/-- **Depth-bounded space evaluation of valid De Morgan circuits**: `evalValidCircuit` runs in work
space `O(depth(C) + log |enc(C, x)|)`. -/
private theorem evalValidCircuit_inSpace :
    ComputableInSpace evalValidCircuit encValidCircuit encBool
      fun a => validCircuitDepth a + Nat.log2 (encValidCircuit a).length := by
  let S := List EvalFrame × Option Bool
  let encS : S ↪ List Bool := encPair (encList encFrame) (encOption encBool)
  obtain ⟨cF, hcF⟩ : ∃ cF, ∀ f : EvalFrame, (encFrame f).length ≤ cF := by
    classical
    let _ : Fintype EvalFrame := Fintype.ofFinite EvalFrame
    exact ⟨Finset.univ.sup (fun f => (encFrame f).length),
      fun f => Finset.le_sup (f := fun f => (encFrame f).length) (Finset.mem_univ f)⟩
  have hstack_enc : ∀ stack : List EvalFrame,
      (encList encFrame stack).length ≤ (2 * cF + 1) * stack.length := by
    intro stack
    induction stack with
    | nil => simp
    | cons f rest ih =>
      simp only [encList_cons, List.length_append, length_frame, List.length_cons]
      have hf := hcF f
      nlinarith
  have hex : ∀ a : ValidCircuitInput, ∃ N,
      (∀ j < N, (dfsStep ((dfsIter a)^[j] ([], none), a)).isSome) ∧
      (dfsIter a)^[N] ([], none) = ([], some (evalValidCircuit a)) ∧
      ∀ j ≤ N, ((dfsIter a)^[j] ([], none)).1.length ≤ validCircuitDepth a := fun a => by
    have hspec := dfsRun_wire_spec a (Classical.choose a.2) (Classical.choose_spec a.2)
      (Classical.choose a.2).depth ((Classical.choose a.2).outputs 0) []
      ((Circuit.depth_le_iff (c := Classical.choose a.2)).mp le_rfl 0)
      (by simp [wireAtPath_nil, validOutput0, Classical.choose_spec a.2, Circuit.code])
    simpa [evalValidCircuit, validCircuitDepth, Circuit.eval] using hspec
  choose N hNsome hNend hNlen using hex
  have hinit : ComputableInSpace
      (fun _ : ValidCircuitInput => (([] : List EvalFrame), (none : Option Bool)))
      encValidCircuit encS (fun _ => 0) :=
    ComputableInSpace.budget_const ([], none)
  have hloop := ComputableInSpace.loopWith (encA := encValidCircuit) (encR := encS)
    (step := dfsStep) (init := fun _ => ([], none)) (S := fun _ => 0)
    (B := fun a => (4 * cF + 2) * validCircuitDepth a + 3 + Nat.log2 (encValidCircuit a).length)
    (fun a j => (dfsIter a)^[j] ([], none)) N
    hinit dfsStep_inSpace
    (fun _ => rfl)
    (fun a j hj => by
      obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (hNsome a j hj)
      rw [Function.iterate_succ_apply', hs']
      simp [dfsIter, hs'])
    (fun a => by rw [hNend a]; rfl)
    (fun a j hj => by
      have hlen := hNlen a j hj
      have hst := hstack_enc ((dfsIter a)^[j] ([], none)).1
      have hopt : (encOption encBool ((dfsIter a)^[j] ([], none)).2).length ≤ 2 := by
        cases ((dfsIter a)^[j] ([], none)).2 <;> simp [encOption, encBool_apply]
      change (encPair (encList encFrame) (encOption encBool)
          ((dfsIter a)^[j] ([], none))).length + Nat.log2 (encValidCircuit a).length ≤ _
      rw [length_encPair]
      nlinarith)
  have hout := ComputableInSpace.budget_optionGetD false hloop.snd'
  refine (hout.of_enc_eq fun a => by simp [hNend a]).weaken ⟨4 * cF + 6, fun a => ?_⟩
  dsimp only
  nlinarith

end BorodinEvaluator

/-! ### Borodin's Theorem and space-class inclusions -/

section BorodinTheorem

/-- Helper: `(Nat.log2 n + 1) ^ k ≤ 2 ^ k * (Nat.log2 n ^ k) + 2 ^ k` for all `n, k`. -/
private theorem log2_add_one_pow_le (n k : ℕ) :
    (Nat.log2 n + 1) ^ k ≤ 2 ^ k * Nat.log2 n ^ k + 2 ^ k := by
  by_cases h0 : Nat.log2 n = 0
  · rw [h0]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [Nat.zero_add, one_pow]
    omega
  · have h1 : Nat.log2 n + 1 ≤ 2 * Nat.log2 n := by omega
    calc (Nat.log2 n + 1) ^ k ≤ (2 * Nat.log2 n) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ k * Nat.log2 n ^ k := Nat.mul_pow 2 (Nat.log2 n) k
      _ ≤ 2 ^ k * Nat.log2 n ^ k + 2 ^ k := Nat.le_add_right _ _

/-- **Borodin's space simulation theorem**: for every `k ≥ 1`, every language decided by a
log-space uniform `NC^k` circuit family is decidable in deterministic space `O(log^k n)`. -/
theorem LUniformNC_subset_DSPACE {k : ℕ} (hk : 1 ≤ k) :
    LUniformNC k ⊆ DSPACE encBits (fun n => Nat.log2 n ^ k) := by
  rintro L ⟨c, C, hU, hC⟩
  have hmk := computableInLogSpace_mkValidCircuit hU
  have heval := evalValidCircuit_inSpace.comp_logSpace hmk
  obtain ⟨M, d, hlen_poly⟩ := hmk.polyBounded_length.exists_le
  -- Bound `Nat.log2 (encValidCircuit (mkValidCircuit C x)).length` by `O(Nat.log2 x.length + 1)`.
  have hlog_mk : ∃ E : ℕ, ∀ x : List Bool,
      Nat.log2 (encValidCircuit (mkValidCircuit C x)).length ≤ E * (Nat.log2 x.length + 1) := by
    refine ⟨Nat.size (M + 1) + d, fun x => ?_⟩
    have hpow : (x.length + 1) ^ d ≤ 2 ^ (d * (Nat.log2 x.length + 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_log2_self d
    have hlt : (encValidCircuit (mkValidCircuit C x)).length <
        2 ^ ((Nat.size (M + 1) + d) * (Nat.log2 x.length + 1)) := by
      have hpos : 0 < (x.length + 1) ^ d := Nat.pow_pos (Nat.succ_pos _)
      calc (encValidCircuit (mkValidCircuit C x)).length
          ≤ M * (x.length + 1) ^ d := hlen_poly x
        _ < (M + 1) * (x.length + 1) ^ d := by nlinarith
        _ < 2 ^ Nat.size (M + 1) * 2 ^ (d * (Nat.log2 x.length + 1)) :=
            Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self _) hpow (Nat.two_pow_pos _)
        _ = 2 ^ (Nat.size (M + 1) + d * (Nat.log2 x.length + 1)) := (pow_add ..).symm
        _ ≤ 2 ^ ((Nat.size (M + 1) + d) * (Nat.log2 x.length + 1)) :=
            Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rcases Nat.eq_zero_or_pos (encValidCircuit (mkValidCircuit C x)).length with h0 | hpos
    · simp [h0]
    · exact Nat.le_of_lt ((Nat.log2_lt hpos.ne').mpr hlt)
  obtain ⟨E, hE⟩ := hlog_mk
  -- Bound the depth of the chosen circuit realization in `validCircuitDepth`.
  have hdepth_le : ∀ x : List Bool,
      validCircuitDepth (mkValidCircuit C x) ≤ c * (Nat.log2 x.length + 1) ^ k := fun x => by
    have hsame_code : (Classical.choose (mkValidCircuit C x).2).code = (C x.length).code :=
      (Classical.choose_spec (mkValidCircuit C x).2).symm
    have hlines_lt : ∀ {n g : ℕ} (p : Program Boolean.signature n g) (j : Fin g)
        (op : Boolean.Op) (ws : Fin (Boolean.signature.Arity op) → Wire n g)
        (u : Fin (Boolean.signature.Arity op)) (j' : Fin g),
        p.lines j = ⟨op, ws⟩ → ws u = Wire.gate j' → j'.val < j.val := by
      intro n g p j op ws u j' hl hw
      have hcore : ∀ {g : ℕ} (p : Program Boolean.signature n g) (j : Fin g)
          (u : Fin (Boolean.signature.Arity (p.lines j).op)) (j' : Fin g),
          (p.lines j).wires u = Wire.gate j' → j'.val < j.val := by
        intro g p
        induction p with
        | empty => intro j; exact j.elim0
        | gate q line ih =>
          intro j
          cases j using Fin.lastCases with
          | last =>
            rw [Program.lines_gate_last]
            intro u j' hw
            change Wire.Renaming.castSucc.apply (line.wires u) = Wire.gate j' at hw
            cases hlu : line.wires u with
            | input _ => rw [hlu] at hw; cases hw
            | gate j₀ =>
              rw [hlu] at hw
              change Wire.gate j₀.castSucc = Wire.gate j' at hw
              have hjeq := Wire.gate.inj hw
              rw [← hjeq]
              simp
          | cast j₀ =>
            rw [Program.lines_gate_castSucc]
            intro u j' hw
            change Wire.Renaming.castSucc.apply ((q.lines j₀).wires u) = Wire.gate j' at hw
            cases hlu : (q.lines j₀).wires u with
            | input _ => rw [hlu] at hw; cases hw
            | gate j₁ =>
              rw [hlu] at hw
              change Wire.gate j₁.castSucc = Wire.gate j' at hw
              have hjeq := Wire.gate.inj hw
              rw [← hjeq]
              simpa using ih j₀ u j₁ hlu
      have := hcore p j
      rw [hl] at this
      exact this u j' hw
    -- Every valid circuit with the same code has the same depth.
    have hprog_eq : ∀ {n g₁ g₂ : ℕ} (p₁ : Program Boolean.signature n g₁)
        (p₂ : Program Boolean.signature n g₂), p₁.code = p₂.code →
        ∃ (heq : g₁ = g₂), ∀ (j : Fin g₁), p₁.depths j = p₂.depths (Fin.cast heq j) := by
      intro n g₁ g₂ p₁ p₂ hpc
      have hg : g₁ = g₂ := by rw [← p₁.length_code, ← p₂.length_code, hpc]
      subst hg
      refine ⟨rfl, fun j => ?_⟩
      induction hj : j.val using Nat.strong_induction_on generalizing j with
      | _ m ih =>
        simp only [Fin.cast_refl, id_eq]
        rw [Program.depths_eq_depth_lines, Program.depths_eq_depth_lines]
        have hline_code : (p₁.lines j).code = (p₂.lines j).code := by
          have h1 := program_code_getElem p₁ j.val j.isLt
          have h2 := program_code_getElem p₂ j.val j.isLt
          rw [hpc] at h1
          exact Option.some.inj (h1.symm.trans h2)
        have hop : (p₁.lines j).op = (p₂.lines j).op := congrArg Prod.fst hline_code
        rcases hl1 : p₁.lines j with ⟨op₁, ws₁⟩
        rcases hl2 : p₂.lines j with ⟨op₂, ws₂⟩
        rw [hl1, hl2] at hop hline_code
        dsimp only at hop
        subst hop
        have hws : ∀ u, (ws₁ u).toNat = (ws₂ u).toNat := fun u => by
          have h2 := congrArg Prod.snd hline_code
          have h3 := congrArg (fun l : List ℕ => l[u.val]?) h2
          simpa [Line.code, u.isLt] using h3
        have hws_eq : ws₁ = ws₂ := funext fun u => Wire.toNat_injective (hws u)
        subst hws_eq
        rw [← Line.depthWith_one, ← Line.depthWith_one, Line.depthWith_eq_sup,
          Line.depthWith_eq_sup]
        congr 1
        congr 1
        funext u
        dsimp only
        cases hw : ws₁ u with
        | input _ => rfl
        | gate j' =>
          have hj' : j'.val < m := by
            have hlt := hlines_lt p₁ j op₁ ws₁ u j' hl1 hw
            omega
          simpa [Program.wireDepths_gateWire] using ih j'.val hj' j' rfl
    have hcode1 : (Classical.choose (mkValidCircuit C x).2).program.code =
        (C x.length).program.code :=
      congrArg Prod.fst hsame_code
    have hcode2 : (Classical.choose (mkValidCircuit C x).2).code.2 = (C x.length).code.2 :=
      congrArg Prod.snd hsame_code
    obtain ⟨hg, hdepths⟩ := hprog_eq _ _ hcode1
    have hout_eq : ((Classical.choose (mkValidCircuit C x).2).outputs 0).toNat =
        ((C x.length).outputs 0).toNat := by
      have h0 := congrArg (fun l : List ℕ => l.headD 0) hcode2
      simpa [Circuit.code] using h0
    have hd_eq : validCircuitDepth (mkValidCircuit C x) = (C x.length).depth := by
      unfold validCircuitDepth
      refine le_antisymm ?_ ?_
      · rw [Circuit.depth_le_iff]; intro o
        rw [Subsingleton.elim o 0]
        simp only [Circuit.outputDepths, Function.comp_apply]
        have hle := (Circuit.depth_le_iff (c := C x.length)).mp le_rfl 0
        simp only [Circuit.outputDepths, Function.comp_apply] at hle
        cases hw1 : (Classical.choose (mkValidCircuit C x).2).outputs 0 with
        | input _ => simp
        | gate j₁ =>
          cases hw2 : (C x.length).outputs 0 with
          | input i₂ =>
            rw [hw1, hw2, Wire.toNat_gate, Wire.toNat_input] at hout_eq
            dsimp only [mkValidCircuit] at hout_eq
            omega
          | gate j₂ =>
            rw [hw1, hw2, Wire.toNat_gate, Wire.toNat_gate] at hout_eq
            dsimp only [mkValidCircuit] at hout_eq
            have hj : Fin.cast hg j₁ = j₂ := Fin.ext (by dsimp; omega)
            rw [Program.wireDepths_gateWire, hdepths j₁, hj]
            rw [hw2, Program.wireDepths_gateWire] at hle
            exact hle
      · rw [Circuit.depth_le_iff]; intro o
        rw [Subsingleton.elim o 0]
        simp only [Circuit.outputDepths, Function.comp_apply]
        have hle :=
          (Circuit.depth_le_iff (c := Classical.choose (mkValidCircuit C x).2)).mp le_rfl 0
        simp only [Circuit.outputDepths, Function.comp_apply] at hle
        cases hw2 : (C x.length).outputs 0 with
        | input _ => simp
        | gate j₂ =>
          cases hw1 : (Classical.choose (mkValidCircuit C x).2).outputs 0 with
          | input i₁ =>
            rw [hw1, hw2, Wire.toNat_input, Wire.toNat_gate] at hout_eq
            dsimp only [mkValidCircuit] at hout_eq
            omega
          | gate j₁ =>
            rw [hw1, hw2, Wire.toNat_gate, Wire.toNat_gate] at hout_eq
            dsimp only [mkValidCircuit] at hout_eq
            have hj : Fin.cast hg j₁ = j₂ := Fin.ext (by dsimp; omega)
            rw [Program.wireDepths_gateWire, ← hj]
            rw [hw1, Program.wireDepths_gateWire] at hle
            exact (hdepths j₁).symm.trans_le hle
    rw [hd_eq, Nat.log2_eq_log_two]
    exact (hC x.length).2
  -- Extract the underlying deterministic Turing machine bound and apply `mem_DSPACE_iff`.
  obtain ⟨time, K, hcomp, -⟩ := heval
  refine (mem_DSPACE_iff (A := (L : Set (List Bool)))).mpr ?_
  refine ⟨K * (c + E + 1) * 2 ^ k, K * ((c + E + 1) * 2 ^ k + 1), time,
    decidableInTimeAndSpace_iff.mpr ⟨fun x => evalValidCircuit (mkValidCircuit C x), ?_, ?_⟩⟩
  · refine hcomp.mono (fun _ => le_rfl) fun x => ?_
    have hd := hdepth_le x
    have hl := hE x
    have hpow1 : Nat.log2 x.length + 1 ≤ (Nat.log2 x.length + 1) ^ k :=
      le_self_pow₀ (by omega) (by omega)
    have hpow2 := log2_add_one_pow_le x.length k
    have hsum : validCircuitDepth (mkValidCircuit C x) +
        Nat.log2 (encValidCircuit (mkValidCircuit C x)).length + Nat.log2 x.length + 1 ≤
        (c + E + 1) * (2 ^ k * Nat.log2 x.length ^ k + 2 ^ k) + 1 := by
      have h1 : E * (Nat.log2 x.length + 1) ≤ E * (Nat.log2 x.length + 1) ^ k :=
        Nat.mul_le_mul_left E hpow1
      have h2 : Nat.log2 x.length ≤ (Nat.log2 x.length + 1) ^ k :=
        (Nat.le_succ _).trans hpow1
      have h3 : validCircuitDepth (mkValidCircuit C x) +
          Nat.log2 (encValidCircuit (mkValidCircuit C x)).length + Nat.log2 x.length ≤
          (c + E + 1) * (Nat.log2 x.length + 1) ^ k := by
        calc validCircuitDepth (mkValidCircuit C x) +
              Nat.log2 (encValidCircuit (mkValidCircuit C x)).length + Nat.log2 x.length
            ≤ c * (Nat.log2 x.length + 1) ^ k + E * (Nat.log2 x.length + 1) ^ k +
                (Nat.log2 x.length + 1) ^ k := by omega
          _ = (c + E + 1) * (Nat.log2 x.length + 1) ^ k := by ring
      have h4 := Nat.mul_le_mul_left (c + E + 1) hpow2
      omega
    have hmul := Nat.mul_le_mul_left K hsum
    have halg : K * ((c + E + 1) * (2 ^ k * Nat.log2 x.length ^ k + 2 ^ k) + 1) =
        K * (c + E + 1) * 2 ^ k * Nat.log2 x.length ^ k + K * ((c + E + 1) * 2 ^ k + 1) := by
      ring
    simpa [encBits_apply, halg] using hmul
  · intro x
    dsimp only
    rw [evalValidCircuit_eq (mkValidCircuit C x) (C x.length) rfl]
    change x ∈ L ↔ (C x.length).eval Boolean.interpretation (fun i => x[i.val]) 0 = true
    have h1 := congrFun ((hC x.length).1 (fun i => x[i.val])) 0
    rw [h1]
    simp only [single, Language.slice, decide_eq_true_eq]
    have hofFn : List.ofFn (fun i : Fin x.length => x[i.val]) = x := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp
    rw [hofFn]

/-- **`L`-uniform `NC¹ ⊆ L`**: log-space uniform `NC¹` is contained in deterministic logarithmic
space. -/
theorem LUniformNC_one_subset_L : LUniformNC 1 ⊆ L encBits := by
  intro L hL
  have h1 : (L : Set (List Bool)) ∈ DSPACE encBits Nat.log2 := by
    have h := LUniformNC_subset_DSPACE (k := 1) le_rfl hL
    have heq : (fun n : ℕ => Nat.log2 n ^ 1) = Nat.log2 := funext fun n => pow_one _
    rw [heq] at h
    exact h
  exact (mem_L_iff_mem_DSPACE (A := (L : Set (List Bool)))).mpr h1

/-- **`L`-uniform `NC¹ ⊆ P`**: log-space uniform `NC¹` is contained in deterministic polynomial
time, via `LUniformNC 1 ⊆ L ⊆ P`. -/
theorem LUniformNC_one_subset_P : LUniformNC 1 ⊆ P encBits :=
  LUniformNC_one_subset_L.trans L_subset_P

/-- **Polylogarithmic deterministic space lies in `PSPACE`**: for every `k`,
`DSPACE(log^k n) ⊆ PSPACE`. -/
theorem DSPACE_polylog_subset_PSPACE (k : ℕ) :
    DSPACE encBits (fun n => Nat.log2 n ^ k) ⊆ PSPACE encBits := by
  refine DSPACE_subset_PSPACE ?_
  have hlog : PolynomiallyBounded (fun n : ℕ => Nat.log2 n) :=
    PolynomiallyBounded.of_forall_le 1 1 fun n => by
      have : Nat.log2 n ≤ n := Nat.log2_le_self n
      simpa using this.trans (Nat.le_succ n)
  exact hlog.pow k

end BorodinTheorem

/-! ### Concrete log-space uniform `NC¹` families and separation from `AC⁰` -/

section LogSpaceUniformExamples

/-- Framing a concatenation of framed gate codes decomposes into a flat map of doubly-framed gates
followed by `[false]`. -/
private theorem frame_encList_append_false {α : Type} (enc : α ↪ List Bool) (l : List α) :
    frame (encList enc l) =
      (l.map fun x => (frame (enc x)).flatMap (fun b => [true, b])).flatten ++ [false] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [encList_cons, List.map_cons, List.flatten_cons, List.append_assoc, ← ih]
    simp only [frame, List.flatMap_append, List.append_assoc]

/-- General query-machine criterion for log-space uniformity of single-output De Morgan circuit
families whose gate list `(List.range (numGates n)).map (gateAt n)` and single output wire
`outWire n` are computed in work space linear in binary `(n, k)` with `numGates n = O(n)`. -/
theorem isLogSpaceUniform_of_unaryGateGen
    (C : (n : ℕ) → Circuit Boolean.signature n 1)
    (numGates : ℕ → ℕ) (outWire : ℕ → ℕ)
    (gateAt : ℕ → ℕ → Boolean.Op × List ℕ)
    (hcode : ∀ n, (C n).code = ((List.range (numGates n)).map (gateAt n), [outWire n]))
    (hnum_bound : ∃ c d, ∀ n, numGates n ≤ c * n + d)
    (hnum : ComputableInSpace numGates encNat encNat fun n => (encNat n).length)
    (hout : ComputableInSpace outWire encNat encNat fun n => (encNat n).length)
    (hgate : ComputableInSpace (fun p : ℕ × ℕ => gateAt p.1 p.2) (encPair encNat encNat)
      Boolean.encGate fun p => (encPair encNat encNat p).length) :
    IsLogSpaceUniform Boolean.encOp C := by
  let S := Fin 3 × ℕ × ℕ
  let encFin3 : Fin 3 ↪ List Bool := encFinite (Fin 3)
  let encS : S ↪ List Bool := encPair encFin3 (encPair encNat encNat)
  let M : Turing.QueryMachine S :=
    { init := (0, 0, 0)
      query := fun s => s.2.1
      next := fun p =>
        match p.1.1.val with
        | 0 =>
          match p.2 with
          | some _ => (0, p.1.2.1 + 1, 0)
          | none => (1, p.1.2.1, 0)
        | 1 =>
          if p.1.2.2 < numGates p.1.2.1 then (1, p.1.2.1, p.1.2.2 + 1)
          else (2, p.1.2.1, p.1.2.2)
        | _ => p.1
      emit := fun p =>
        match p.1.1.val with
        | 0 => []
        | 1 =>
          if p.1.2.2 < numGates p.1.2.1 then
            (frame (Boolean.encGate (gateAt p.1.2.1 p.1.2.2))).flatMap (fun b => [true, b])
          else
            false :: frame (encNat (outWire p.1.2.1))
        | _ => []
      halted := fun s => decide (s.1.val = 2)
      finish := fun _ => [] }
  have hdoubleFrame : ComputableInSpace
      (fun w : List Bool => w.flatMap fun b => [true, b]) encBits encBits
      fun w => (encBits w).length := by
    let step : List Bool × List Bool → List Bool × List Bool := fun p =>
      if p.1.isEmpty then ([], p.2) else (p.1.tail, p.2 ++ [true, p.1.headD false])
    have hstep : ComputableInSpace step (encPair encBits encBits) (encPair encBits encBits)
        fun p => (encPair encBits encBits p).length := by
      have h1 := ComputableInSpace.fst encBits encBits
      have h2 := ComputableInSpace.snd encBits encBits
      have hhead : ComputableInSpace (fun p : List Bool × List Bool => p.1.headD false)
          (encPair encBits encBits) encBool fun p => (encPair encBits encBits p).length :=
        ComputableInSpace.budget_comp_linear
          (ComputableInSpace.of_inO (.of_linear (ListEncoding.headD (enc := encBits) false))) h1
      have hpair2 : ComputableInSpace (fun p : List Bool × List Bool => [true, p.1.headD false])
          (encPair encBits encBits) encBits fun p => (encPair encBits encBits p).length :=
        ComputableInSpace.budget_finite (encC := encBits) (fun b : Bool => [true, b]) hhead
      have hsnoc : ComputableInSpace
          (fun p : List Bool × List Bool => p.2 ++ [true, p.1.headD false])
          (encPair encBits encBits) encBits fun p => (encPair encBits encBits p).length :=
        (h2.append hpair2 fun _ => rfl).weaken (.add (.refl _) (.refl _))
      have htail : ComputableInSpace (fun p : List Bool × List Bool => p.1.tail)
          (encPair encBits encBits) encBits fun p => (encPair encBits encBits p).length :=
        ComputableInSpace.budget_comp_linear
          (ComputableInSpace.of_inO (.of_linear (ListEncoding.tail encBool))) h1
      have hempty : ComputableInSpace (fun p : List Bool × List Bool => p.1.isEmpty)
          (encPair encBits encBits) encBool fun p => (encPair encBits encBits p).length :=
        ComputableInSpace.budget_comp_linear
          (ComputableInSpace.of_inO
            (ComputableInDegree.isEmpty (enc₁ := encBool) (enc := encBits)).inO_one) h1
      exact (ComputableInSpace.budget_ite hempty
        (ComputableInSpace.budget_prod (ComputableInSpace.budget_const []) h2)
        (ComputableInSpace.budget_prod htail hsnoc)).of_enc_eq fun _ => rfl
    have hiter_eq : ∀ (w : List Bool) (k : ℕ), k ≤ w.length →
        step^[k] (w, []) = (w.drop k, (w.take k).flatMap fun b => [true, b]) := by
      intro w k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        have hlt : k < w.length := by omega
        have hdrop : w.drop k = w[k] :: w.drop (k + 1) := List.drop_eq_getElem_cons hlt
        simp only [step, hdrop, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
          List.headD_cons]
        rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append]
        simp
    have hlen_fm : ∀ (xs : List Bool), (xs.flatMap fun b => [true, b]).length = 2 * xs.length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons b xs ih => simp [ih]; omega
    have hlen_bits : ComputableInSpace (fun w : List Bool => w.length) encBits encNat
        fun w => (encBits w).length :=
      (computableInLogSpace_bitsLength.inSpace_of_length_log ⟨1, fun w => by
        simpa only [one_mul, encBits_apply] using length_encNat_le_log2 (le_refl w.length)⟩).weaken
        ⟨1, fun w => by
          simp only [encBits_apply]
          have h2 := Nat.log2_le_self w.length
          omega⟩
    have hiter : ComputableInSpace (fun w : List Bool => step^[w.length] (w, []))
        encBits (encPair encBits encBits) fun w => (encBits w).length :=
      ComputableInSpace.budget_iterate
        hlen_bits
        (ComputableInSpace.budget_prod (ComputableInSpace.budget_id (.refl _))
          (ComputableInSpace.budget_const []))
        hstep
        (B := fun w => 4 * w.length + 1)
        (fun w k hk => by
          rw [hiter_eq w k hk, length_encPair, encBits_apply, encBits_apply, hlen_fm,
            List.length_drop, List.length_take, Nat.min_eq_left hk]
          omega)
        ⟨5, fun w => by simp only [encBits_apply]; omega⟩
    refine (ComputableInSpace.snd' hiter).of_enc_eq fun w => ?_
    rw [hiter_eq w w.length le_rfl, List.take_length]
  have hquery : ComputableInSpace M.query encS encNat fun s => (encS s).length :=
    (ComputableInSpace.fst' (ComputableInSpace.snd encFin3 (encPair encNat encNat))).of_enc_eq
      fun _ => rfl
  have hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length :=
    ComputableInSpace.budget_finite (fun x : Fin 3 => decide (x.val = 2))
      (ComputableInSpace.fst encFin3 (encPair encNat encNat))
  have hfinish : ComputableInSpace M.finish encS encBits fun s => (encS s).length :=
    ComputableInSpace.budget_const []
  have hnext : ComputableInSpace M.next (Turing.QueryMachine.encStateRead encS) encS
      fun p => (Turing.QueryMachine.encStateRead encS p).length := by
    have hp := ComputableInSpace.fst encS (encOption encBool)
    have hb := ComputableInSpace.snd encS (encOption encBool)
    have hph := hp.fst'
    have hnk := hp.snd'
    have hn := hnk.fst'
    have hk := hnk.snd'
    have hph0 := ComputableInSpace.budget_finite (encC := encBool)
      (fun x : Fin 3 => decide (x.val = 0)) hph
    have hph1 := ComputableInSpace.budget_finite (encC := encBool)
      (fun x : Fin 3 => decide (x.val = 1)) hph
    have hlt := ComputableInSpace.budget_natLt hk (ComputableInSpace.budget_comp_linear hnum hn)
    have hb0 : ComputableInSpace _ (Turing.QueryMachine.encStateRead encS) encS
        (fun p => (Turing.QueryMachine.encStateRead encS p).length) :=
      ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hb)
        (ComputableInSpace.budget_prod (ComputableInSpace.budget_const (0 : Fin 3))
          (ComputableInSpace.budget_prod (ComputableInSpace.budget_natSucc hn)
            (ComputableInSpace.budget_const 0)))
        (ComputableInSpace.budget_prod (ComputableInSpace.budget_const (1 : Fin 3))
          (ComputableInSpace.budget_prod hn (ComputableInSpace.budget_const 0)))
    have hb1 : ComputableInSpace _ (Turing.QueryMachine.encStateRead encS) encS
        (fun p => (Turing.QueryMachine.encStateRead encS p).length) :=
      ComputableInSpace.budget_ite hlt
        (ComputableInSpace.budget_prod (ComputableInSpace.budget_const (1 : Fin 3))
          (ComputableInSpace.budget_prod hn (ComputableInSpace.budget_natSucc hk)))
        (ComputableInSpace.budget_prod (ComputableInSpace.budget_const (2 : Fin 3)) hnk)
    refine (ComputableInSpace.budget_ite hph0 hb0
      (ComputableInSpace.budget_ite hph1 hb1 hp)).of_enc_eq fun p => ?_
    rcases p with ⟨⟨⟨ph, hphlt⟩, n, k⟩, ob⟩
    have : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
    rcases this with rfl | rfl | rfl
    · cases ob <;> rfl
    · simp only [M, decide_eq_true_eq, one_ne_zero, ↓reduceIte]
    · rfl
  have hemit : ComputableInSpace M.emit (Turing.QueryMachine.encStateRead encS) encBits
      fun p => (Turing.QueryMachine.encStateRead encS p).length := by
    have hp := ComputableInSpace.fst encS (encOption encBool)
    have hph := hp.fst'
    have hnk := hp.snd'
    have hn := hnk.fst'
    have hk := hnk.snd'
    have hph1 := ComputableInSpace.budget_finite (encC := encBool)
      (fun x : Fin 3 => decide (x.val = 1)) hph
    have hlt := ComputableInSpace.budget_natLt hk (ComputableInSpace.budget_comp_linear hnum hn)
    have hgateBits : ComputableInSpace
        (fun p : S × Option Bool =>
          (frame (Boolean.encGate (gateAt p.1.2.1 p.1.2.2))).flatMap (fun b => [true, b]))
        (Turing.QueryMachine.encStateRead encS) encBits
        fun p => (Turing.QueryMachine.encStateRead encS p).length := by
      have h1 := ComputableInSpace.budget_comp_linear hgate hnk
      have h2 := ComputableInSpace.budget_comp_linear (ComputableInSpace.frame Boolean.encGate) h1
      exact ComputableInSpace.budget_comp_linear hdoubleFrame h2
    have houtBits : ComputableInSpace
        (fun p : S × Option Bool => false :: frame (encNat (outWire p.1.2.1)))
        (Turing.QueryMachine.encStateRead encS) encBits
        fun p => (Turing.QueryMachine.encStateRead encS p).length := by
      have h1 := ComputableInSpace.budget_comp_linear hout hn
      have h2 := ComputableInSpace.budget_comp_linear (ComputableInSpace.frame encNat) h1
      exact ((ComputableInSpace.budget_const (encB := encBits) [false]).append h2
        fun _ => rfl).weaken (.add (.refl _) (.refl _))
    refine (ComputableInSpace.budget_ite hph1
      (ComputableInSpace.budget_ite hlt hgateBits houtBits)
      (ComputableInSpace.budget_const [])).of_enc_eq fun p => ?_
    rcases p with ⟨⟨⟨ph, hphlt⟩, n, k⟩, ob⟩
    have : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rfl
    · simp only [M, decide_eq_true_eq, ↓reduceIte]
    · rfl
  -- Trace Phase 0 (counting unary `n`) and Phase 1 (emitting `numGates n` gates + output wire).
  have hphase0 : ∀ n j, j ≤ n →
      M.run (encUnary n) j = (0, j, 0) := by
    intro n j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Turing.QueryMachine.run_succ, ih (by omega), Turing.QueryMachine.step]
      have hhal : M.halted (0, j, 0) = false := rfl
      have hread : M.read (encUnary n) (0, j, 0) = some true := by
        simp [M, Turing.QueryMachine.read, encUnary_apply, show j < n by omega]
      rw [hhal, hread]
      rfl
  have hphase0_end : ∀ n, M.run (encUnary n) (n + 1) = (1, n, 0) := fun n => by
    rw [Turing.QueryMachine.run_succ, hphase0 n n le_rfl, Turing.QueryMachine.step]
    have hhal : M.halted (0, n, 0) = false := rfl
    have hread : M.read (encUnary n) (0, n, 0) = none := by
      simp [M, Turing.QueryMachine.read, encUnary_apply]
    rw [hhal, hread]
    rfl
  have hphase1 : ∀ n k, k ≤ numGates n →
      M.run (encUnary n) (n + 1 + k) = (1, n, k) := by
    intro n k hk
    induction k with
    | zero => simpa using hphase0_end n
    | succ k ih =>
      rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, Turing.QueryMachine.run_succ,
        ih (by omega), Turing.QueryMachine.step]
      have hhal : M.halted (1, n, k) = false := rfl
      have hlt : k < numGates n := by omega
      rw [hhal]
      simp [M, hlt]
  have hhalt_state : ∀ n, M.run (encUnary n) (n + 1 + numGates n + 1) = (2, n, numGates n) :=
    fun n => by
      rw [Turing.QueryMachine.run_succ, hphase1 n (numGates n) le_rfl, Turing.QueryMachine.step]
      have hhal : M.halted (1, n, numGates n) = false := rfl
      rw [hhal]
      simp [M]
  obtain ⟨cG, dG, hnum_le⟩ := hnum_bound
  obtain ⟨c3, hc3⟩ : ∃ c3, ∀ x : Fin 3, (encFin3 x).length ≤ c3 := by
    classical
    exact ⟨Finset.univ.sup (fun x : Fin 3 => (encFin3 x).length),
      fun x => Finset.le_sup (f := fun x : Fin 3 => (encFin3 x).length) (Finset.mem_univ x)⟩
  refine M.computableInLogSpace hquery hnext hemit hhalted hfinish
    (fun n => n + 1 + numGates n + 1) ?_ ?_ ?_ ?_
  · intro n
    rw [hhalt_state n]
    rfl
  · intro n t ht
    by_cases ht0 : t ≤ n
    · rw [hphase0 n t ht0]; rfl
    · have hk : t - (n + 1) ≤ numGates n := by omega
      have heq : n + 1 + (t - (n + 1)) = t := by omega
      rw [← heq, hphase1 n (t - (n + 1)) hk]
      rfl
  · intro n
    have hpre : ∀ i < n + 1 + numGates n + 1, M.halted (M.run (encUnary n) i) = false := by
      intro i hi
      by_cases hi0 : i ≤ n
      · rw [hphase0 n i hi0]; rfl
      · have hk : i - (n + 1) ≤ numGates n := by omega
        have heq : n + 1 + (i - (n + 1)) = i := by omega
        rw [← heq, hphase1 n (i - (n + 1)) hk]; rfl
    rw [M.output_eq_of_not_halted (encUnary n) hpre, hcode n]
    have hsplit : List.range (n + 1 + numGates n + 1) =
        List.range (n + 1) ++
          ((List.range (numGates n)).map (fun k => n + 1 + k)) ++
          [n + 1 + numGates n] := by
      rw [List.range_succ, List.range_add]
    rw [hsplit, List.map_append, List.map_append, List.flatten_append, List.flatten_append]
    have hzero : ((List.range (n + 1)).map fun i =>
        M.emit (M.run (encUnary n) i, M.read (encUnary n) (M.run (encUnary n) i))).flatten =
        [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      rw [List.mem_map] at hl
      obtain ⟨i, hi, rfl⟩ := hl
      rw [hphase0 n i (Nat.lt_succ_iff.mp (List.mem_range.mp hi))]
      rfl
    have hmid : (((List.range (numGates n)).map fun k => n + 1 + k).map fun i =>
        M.emit (M.run (encUnary n) i, M.read (encUnary n) (M.run (encUnary n) i))).flatten =
        ((List.range (numGates n)).map fun k =>
          (frame (Boolean.encGate (gateAt n k))).flatMap (fun b => [true, b])).flatten := by
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun k hk => ?_
      have hlt : k < numGates n := List.mem_range.mp hk
      dsimp only [Function.comp_apply]
      rw [hphase1 n k hlt.le]
      change (if k < numGates n then
        (frame (Boolean.encGate (gateAt n k))).flatMap (fun b => [true, b])
        else false :: frame (encNat (outWire n))) = _
      simp [hlt]
    have hlast : (([n + 1 + numGates n]).map fun i =>
        M.emit (M.run (encUnary n) i, M.read (encUnary n) (M.run (encUnary n) i))).flatten =
        false :: frame (encNat (outWire n)) := by
      simp only [List.map_singleton, List.flatten_singleton, hphase1 n (numGates n) le_rfl]
      change (if numGates n < numGates n then _ else false :: frame (encNat (outWire n))) = _
      simp
    rw [hzero, hmid, hlast, List.nil_append]
    change frame (encList Boolean.encGate ((List.range (numGates n)).map (gateAt n))) ++
        encList encNat [outWire n] = _ ++ []
    rw [frame_encList_append_false, List.map_map, encList_cons, encList_nil, List.append_nil,
      List.append_nil]
    simp [Function.comp_def, List.append_assoc]
  · refine ⟨2 * c3 + 6 * (Nat.size (cG + dG + 1) + 2) + 10, fun n t ht => ?_⟩
    have hlen_u : (encUnary n).length = n := by simp [encUnary_apply]
    have hnum_lt : ∀ m ≤ cG * n + dG,
        (encNat m).length ≤ (Nat.size (cG + dG + 1) + 1) * (Nat.log2 n + 1) := by
      intro m hm
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      have hlt_n : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
      calc m ≤ cG * n + dG := hm
        _ < (cG + dG + 1) * (n + 1) := by nlinarith
        _ < 2 ^ Nat.size (cG + dG + 1) * 2 ^ (Nat.log2 n + 1) :=
            Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self _) hlt_n (Nat.two_pow_pos _)
        _ = 2 ^ (Nat.size (cG + dG + 1) + (Nat.log2 n + 1)) := (pow_add ..).symm
        _ ≤ 2 ^ ((Nat.size (cG + dG + 1) + 1) * (Nat.log2 n + 1)) :=
            Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hstate_le : ∀ (ph : Fin 3) (a b : ℕ), a ≤ n → b ≤ cG * n + dG →
        (encS (ph, a, b)).length ≤
          (2 * c3 + 6 * (Nat.size (cG + dG + 1) + 2) + 10) *
            (Nat.log2 (encUnary n).length + 1) := by
      intro ph a b ha hb
      have hph := hc3 ph
      have ha' : (encNat a).length ≤ Nat.log2 n + 1 := length_encNat_le_log2 ha
      have hb' := hnum_lt b hb
      have hlogn : 1 ≤ Nat.log2 n + 1 := Nat.le_add_left _ _
      have hp1 := length_encPair (enc₁ := encFin3) (enc₂ := encPair encNat encNat) (ph, (a, b))
      have hp2 := length_encPair (enc₁ := encNat) (enc₂ := encNat) (a, b)
      rw [hlen_u]
      change (encPair encFin3 (encPair encNat encNat) (ph, (a, b))).length ≤ _
      rw [hp1]
      dsimp only
      rw [hp2]
      dsimp only
      nlinarith
    by_cases ht0 : t ≤ n
    · rw [hphase0 n t ht0]
      exact hstate_le 0 t 0 ht0 (Nat.zero_le _)
    · by_cases ht1 : t ≤ n + 1 + numGates n
      · have hk : t - (n + 1) ≤ numGates n := by omega
        have heq : n + 1 + (t - (n + 1)) = t := by omega
        rw [← heq, hphase1 n (t - (n + 1)) hk]
        exact hstate_le 1 n (t - (n + 1)) le_rfl (hk.trans (hnum_le n))
      · have heq : t = n + 1 + numGates n + 1 := by omega
        rw [heq, hhalt_state n]
        exact hstate_le 2 n (numGates n) le_rfl (hnum_le n)

/-- **Log-space uniformity of `heapTreeCircuit`**: the balanced `m`-ary conjunction and disjunction
trees are log-space uniform. -/
theorem isLogSpaceUniform_heapTreeCircuit (isOr : Bool) :
    IsLogSpaceUniform Boolean.encOp (heapTreeCircuit isOr) := by
  let numGates (n : ℕ) : ℕ := if n = 0 then 1 else if n = 1 then 0 else n - 1
  let outWire (n : ℕ) : ℕ := if n = 0 then 0 else if n = 1 then 0 else n + (n - 2)
  let gateAt (n k : ℕ) : Boolean.Op × List ℕ :=
    if n = 0 then (.const (!isOr), [])
    else
      let v := n - 1 - k
      let c0 := if n ≤ 2 * v then 2 * v - n else n + (n - 1 - 2 * v)
      let c1 := if n ≤ 2 * v + 1 then 2 * v + 1 - n else n + (n - 1 - (2 * v + 1))
      (if isOr then .or else .and, [c0, c1])
  have hcode : ∀ n, (heapTreeCircuit isOr n).code =
      ((List.range (numGates n)).map (gateAt n), [outWire n]) := fun n => by
    by_cases h0 : n = 0
    · subst h0
      simp [heapTreeCircuit, numGates, outWire, gateAt, Circuit.code, Circuit.oneGate,
        Program.code_gate, Program.code_empty, Line.code, Wire.toNat_gate]
    · by_cases h1 : n = 1
      · subst h1
        simp [heapTreeCircuit, numGates, outWire, Circuit.code, Circuit.wiring,
          Program.code_empty, Wire.toNat_input]
      · dsimp only [heapTreeCircuit, numGates, outWire, gateAt]
        rw [dite_eq_right h0, dite_eq_right h1]
        simp only [h0, h1, ↓reduceIte, Circuit.code, heapTreeProgram]
        refine Prod.ext ?_ (by simp [Wire.toNat_gate])
        -- `code_heapTreeProgramAux` is private in `UniformCircuits`; prove inline via induction.
        have haux : ∀ (g : ℕ) (hg : g ≤ n - 1),
            (heapTreeProgramAux isOr n g hg).code =
              (List.range g).map fun k =>
                let v := n - 1 - k
                let c0 := if n ≤ 2 * v then 2 * v - n else n + (n - 1 - 2 * v)
                let c1 := if n ≤ 2 * v + 1 then 2 * v + 1 - n else n + (n - 1 - (2 * v + 1))
                (if isOr then Boolean.Op.or else Boolean.Op.and, [c0, c1]) := by
          intro g
          induction g with
          | zero => intro _; rfl
          | succ g ih =>
            intro hg
            simp only [heapTreeProgramAux, Program.code_gate, ih (by omega), List.range_succ,
              List.map_append, List.map_singleton]
            congr 1
            refine congrArg List.singleton ?_
            cases isOr
            · change (Boolean.Op.and,
                  [(if h : n ≤ 2 * (n - 1 - g) then
                      (Wire.input ⟨2 * (n - 1 - g) - n, by omega⟩ : Wire n g)
                    else Wire.gate ⟨n - 1 - 2 * (n - 1 - g), by omega⟩).toNat,
                   (if h : n ≤ 2 * (n - 1 - g) + 1 then
                      (Wire.input ⟨2 * (n - 1 - g) + 1 - n, by omega⟩ : Wire n g)
                    else Wire.gate ⟨n - 1 - (2 * (n - 1 - g) + 1), by omega⟩).toNat]) = _
              simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, List.cons.injEq,
                true_and, and_true]
              constructor <;> split_ifs <;> simp [Wire.toNat]
            · change (Boolean.Op.or,
                  [(if h : n ≤ 2 * (n - 1 - g) then
                      (Wire.input ⟨2 * (n - 1 - g) - n, by omega⟩ : Wire n g)
                    else Wire.gate ⟨n - 1 - 2 * (n - 1 - g), by omega⟩).toNat,
                   (if h : n ≤ 2 * (n - 1 - g) + 1 then
                      (Wire.input ⟨2 * (n - 1 - g) + 1 - n, by omega⟩ : Wire n g)
                    else Wire.gate ⟨n - 1 - (2 * (n - 1 - g) + 1), by omega⟩).toNat]) = _
              simp only [↓reduceIte, Prod.mk.injEq, List.cons.injEq, true_and, and_true]
              constructor <;> split_ifs <;> simp [Wire.toNat]
        exact haux (n - 1) le_rfl
  have hid := ComputableInSpace.budget_id (enc := encNat) (.refl _)
  have hnum : ComputableInSpace numGates encNat encNat fun n => (encNat n).length := by
    refine (ComputableInSpace.budget_ite (ComputableInSpace.budget_natIsZero hid)
      (ComputableInSpace.budget_const 1)
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_natEq hid (ComputableInSpace.budget_const 1))
        (ComputableInSpace.budget_const 0)
        (ComputableInSpace.budget_natPred hid))).of_enc_eq fun n => ?_
    simp [numGates]
  have hout : ComputableInSpace outWire encNat encNat fun n => (encNat n).length := by
    refine (ComputableInSpace.budget_ite (ComputableInSpace.budget_natIsZero hid)
      (ComputableInSpace.budget_const 0)
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_natEq hid (ComputableInSpace.budget_const 1))
        (ComputableInSpace.budget_const 0)
        (ComputableInSpace.budget_natAdd hid
          (ComputableInSpace.budget_natSub hid (ComputableInSpace.budget_const 2))))).of_enc_eq
      fun n => ?_
    simp [outWire]
  have hgate : ComputableInSpace (fun p : ℕ × ℕ => gateAt p.1 p.2) (encPair encNat encNat)
      Boolean.encGate fun p => (encPair encNat encNat p).length := by
    have hn := ComputableInSpace.fst encNat encNat
    have hk := ComputableInSpace.snd encNat encNat
    have hv := ComputableInSpace.budget_natSub (ComputableInSpace.budget_natPred hn) hk
    have h2v := ComputableInSpace.budget_natMul (ComputableInSpace.budget_const 2) hv
    have h2v1 := ComputableInSpace.budget_natSucc h2v
    have hc0 := ComputableInSpace.budget_ite
      (ComputableInSpace.budget_natLt h2v hn)
      (ComputableInSpace.budget_natAdd hn
        (ComputableInSpace.budget_natSub (ComputableInSpace.budget_natPred hn) h2v))
      (ComputableInSpace.budget_natSub h2v hn)
    have hc1 := ComputableInSpace.budget_ite
      (ComputableInSpace.budget_natLt h2v1 hn)
      (ComputableInSpace.budget_natAdd hn
        (ComputableInSpace.budget_natSub (ComputableInSpace.budget_natPred hn) h2v1))
      (ComputableInSpace.budget_natSub h2v1 hn)
    have hargs := ComputableInSpace.budget_cons hc0
      (ComputableInSpace.budget_cons hc1 (ComputableInSpace.budget_const []))
    refine (ComputableInSpace.budget_ite (ComputableInSpace.budget_natIsZero hn)
      (ComputableInSpace.budget_const (encB := Boolean.encGate) (.const (!isOr), ([] : List ℕ)))
      (ComputableInSpace.budget_prod
        (ComputableInSpace.budget_const (encB := Boolean.encOp)
          (if isOr then Boolean.Op.or else Boolean.Op.and))
        hargs)).of_enc_eq fun ⟨n, k⟩ => ?_
    congr 1
    simp only [gateAt, decide_eq_true_eq]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Prod.mk.injEq, List.cons.injEq, true_and, and_true]
      constructor <;> split_ifs <;> first | rfl | omega
  exact isLogSpaceUniform_of_unaryGateGen (heapTreeCircuit isOr) numGates outWire gateAt hcode
    ⟨1, 1, fun n => by dsimp only [numGates]; split_ifs <;> omega⟩ hnum hout hgate

/-- The language of all-`true` bitstrings (`1*`). -/
def allOnesLang : Language Bool := {x | ∀ b ∈ x, b = true}

/-- The language of bitstrings containing at least one `true` bit. -/
def anyOneLang : Language Bool := {x | ∃ b ∈ x, b = true}

/-- Concrete non-vacuity example: `allOnesLang ∈ LUniformNC 1` (and hence in `L`, `DSPACE(log^k n)`,
and `P`). -/
theorem allOnesLang_mem_LUniformNC_one : allOnesLang ∈ LUniformNC 1 := by
  refine ⟨2, heapTreeCircuit false, isLogSpaceUniform_heapTreeCircuit false, fun n => ⟨?_, ?_⟩⟩
  · intro x
    funext o
    have h := congrFun (computes_heapTreeCircuit false n x) o
    rw [h]
    apply Bool.eq_iff_iff.mpr
    simp only [single, Bool.false_eq_true, ↓reduceIte, Language.slice_eq_true_iff,
      decide_eq_true_eq]
    change (∀ j : Fin n, x j = true) ↔ ∀ b ∈ List.ofFn x, b = true
    constructor
    · intro hall b hb
      rw [List.mem_ofFn] at hb
      obtain ⟨j, rfl⟩ := hb
      exact hall j
    · intro hall j
      exact hall (x j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  · have hclog : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two n).le
    have h1 := depth_heapTreeCircuit_le false n
    simp only [pow_one]
    omega

/-- Concrete non-vacuity corollary: `allOnesLang ∈ L encBits`. -/
theorem allOnesLang_mem_L : allOnesLang ∈ L encBits :=
  LUniformNC_one_subset_L allOnesLang_mem_LUniformNC_one

/-! #### Log-space uniform balanced XOR tree for `parity` -/

/-- A single gate of the `4 * (m - 1)`-gate heap-indexed De Morgan XOR tree on `m ≥ 2` inputs.
Each internal heap node `k ∈ [0, m - 2]` (`v = m - 1 - k`) occupies `4` gates:
* `4 * k + 0`: `l ∨ r`
* `4 * k + 1`: `l ∧ r`
* `4 * k + 2`: `¬(l ∧ r)`
* `4 * k + 3`: `(l ∨ r) ∧ ¬(l ∧ r) = l ^^ r`. -/
def heapXorLine (m idx : ℕ) (hidx : idx < 4 * (m - 1)) : Line Boolean.signature m idx :=
  let k := idx / 4
  let v := m - 1 - k
  have hdm : 4 * k + idx % 4 = idx := Nat.div_add_mod idx 4
  have hmod : idx % 4 < 4 := Nat.mod_lt idx (by decide)
  let childWire (c : ℕ) (hc : c ≤ 2 * m - 1) (hgt : v < c) : Wire m idx :=
    if h : m ≤ c then Wire.input ⟨c - m, by omega⟩
    else Wire.gate ⟨4 * (m - 1 - c) + 3, by omega⟩
  if hr0 : idx % 4 = 0 then
    ⟨.or, fun a =>
      if a.val = 0 then childWire (2 * v) (by omega) (by omega)
      else childWire (2 * v + 1) (by omega) (by omega)⟩
  else if hr1 : idx % 4 = 1 then
    ⟨.and, fun a =>
      if a.val = 0 then childWire (2 * v) (by omega) (by omega)
      else childWire (2 * v + 1) (by omega) (by omega)⟩
  else if hr2 : idx % 4 = 2 then
    ⟨.not, fun _ => Wire.gate ⟨4 * k + 1, by omega⟩⟩
  else
    ⟨.and, fun a =>
      if a.val = 0 then Wire.gate ⟨4 * k, by omega⟩
      else Wire.gate ⟨4 * k + 2, by omega⟩⟩

private theorem heapXorLine_mod0 (m k : ℕ) (hk : 4 * k < 4 * (m - 1)) :
    heapXorLine m (4 * k) hk =
      ⟨.or, fun a =>
        let v := m - 1 - k
        if a.val = 0 then
          if h : m ≤ 2 * v then Wire.input ⟨2 * v - m, by omega⟩
          else Wire.gate ⟨4 * (m - 1 - 2 * v) + 3, by omega⟩
        else
          if h : m ≤ 2 * v + 1 then Wire.input ⟨2 * v + 1 - m, by omega⟩
          else Wire.gate ⟨4 * (m - 1 - (2 * v + 1)) + 3, by omega⟩⟩ := by
  have hq : 4 * k / 4 = k := by omega
  have hr : 4 * k % 4 = 0 := by omega
  simp only [heapXorLine, hr, hq, ↓reduceDIte]

private theorem heapXorLine_mod1 (m k : ℕ) (hk : 4 * k + 1 < 4 * (m - 1)) :
    heapXorLine m (4 * k + 1) hk =
      ⟨.and, fun a =>
        let v := m - 1 - k
        if a.val = 0 then
          if h : m ≤ 2 * v then Wire.input ⟨2 * v - m, by omega⟩
          else Wire.gate ⟨4 * (m - 1 - 2 * v) + 3, by omega⟩
        else
          if h : m ≤ 2 * v + 1 then Wire.input ⟨2 * v + 1 - m, by omega⟩
          else Wire.gate ⟨4 * (m - 1 - (2 * v + 1)) + 3, by omega⟩⟩ := by
  have hq : (4 * k + 1) / 4 = k := by omega
  have hr : (4 * k + 1) % 4 = 1 := by omega
  simp only [heapXorLine, hr, hq, one_ne_zero, ↓reduceDIte]

private theorem heapXorLine_mod2 (m k : ℕ) (hk : 4 * k + 2 < 4 * (m - 1)) :
    heapXorLine m (4 * k + 2) hk =
      ⟨.not, fun _ => Wire.gate ⟨4 * k + 1, by omega⟩⟩ := by
  have hq : (4 * k + 2) / 4 = k := by omega
  have hr : (4 * k + 2) % 4 = 2 := by omega
  simp only [heapXorLine, hr, hq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceDIte]

private theorem heapXorLine_mod3 (m k : ℕ) (hk : 4 * k + 3 < 4 * (m - 1)) :
    heapXorLine m (4 * k + 3) hk =
      ⟨.and, fun a =>
        if a.val = 0 then Wire.gate ⟨4 * k, by omega⟩
        else Wire.gate ⟨4 * k + 2, by omega⟩⟩ := by
  have hq : (4 * k + 3) / 4 = k := by omega
  have hr : (4 * k + 3) % 4 = 3 := by omega
  simp only [heapXorLine, hr, hq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
    show (3 : ℕ) ≠ 2 by decide, ↓reduceDIte]

/-- Prefix of the first `g ≤ 4 * (m - 1)` gates of the heap-indexed De Morgan XOR tree. -/
def heapXorProgramAux (m : ℕ) : (g : ℕ) → g ≤ 4 * (m - 1) → Program Boolean.signature m g
  | 0, _ => .empty
  | g + 1, hg => (heapXorProgramAux m g (by omega)).gate (heapXorLine m g (by omega))

/-- The `4 * (m - 1)`-gate heap-indexed De Morgan XOR tree program on `m ≥ 2` inputs. -/
def heapXorProgram (m : ℕ) : Program Boolean.signature m (4 * (m - 1)) :=
  heapXorProgramAux m (4 * (m - 1)) le_rfl

/-- **Heap-indexed De Morgan XOR tree circuit**: computes `Cslib.parity m` in size `≤ 4 * m` and
depth `≤ 3 * max 1 (Nat.clog 2 m)`. -/
def heapXorTreeCircuit (m : ℕ) : Circuit Boolean.signature m 1 :=
  if h0 : m = 0 then
    Circuit.oneGate (.const false) Fin.elim0
  else if h1 : m = 1 then
    Circuit.wiring Boolean.signature fun _ => ⟨0, by omega⟩
  else
    ⟨heapXorProgram m, fun _ => Wire.gate ⟨4 * (m - 2) + 3, by omega⟩⟩

private def xorRenamingCastLE {n g g' : ℕ} (h : g ≤ g') : Wire.Renaming n g g' where
  gates := fun j => Wire.gate (Fin.castLE h j)

private def heapXorNodeWire (m v : ℕ) (hv1 : 1 ≤ v) (hvm : v ≤ 2 * m - 1) :
    Wire m (4 * (m - 1)) :=
  if h : m ≤ v then Wire.input ⟨v - m, by omega⟩
  else Wire.gate ⟨4 * (m - 1 - v) + 3, by omega⟩

private theorem lines_heapXorProgramAux (m g : ℕ) (hg : g ≤ 4 * (m - 1)) (k : Fin g) :
    (heapXorProgramAux m g hg).lines k =
      (heapXorLine m k.val (by omega)).mapWires (xorRenamingCastLE (by omega)) := by
  induction g with
  | zero => exact k.elim0
  | succ g ih =>
    cases k using Fin.lastCases with
    | last =>
      simp only [heapXorProgramAux, Program.lines_gate_last, Fin.val_last]
      cases hline : heapXorLine m g (by omega) with
      | mk op ws => simp only [Line.mapWires]; congr 1
    | cast j =>
      simp only [heapXorProgramAux, Program.lines_gate_castSucc, ih (by omega) j,
        Fin.val_castSucc]
      cases hline : heapXorLine m j.val (by omega) with
      | mk op ws =>
        simp only [Line.mapWires]
        congr 1
        funext a
        simp only [Function.comp_apply]
        cases ws a with
        | input _ => rfl
        | gate _ => rfl

private theorem lines_heapXorProgram (m : ℕ) (k : Fin (4 * (m - 1))) :
    (heapXorProgram m).lines k =
      (heapXorLine m k.val k.isLt).mapWires (xorRenamingCastLE (by omega)) :=
  lines_heapXorProgramAux m (4 * (m - 1)) le_rfl k

/-- Leaf subset under heap node `v` in a heap of `m` leaves. -/
private def heapLeaves (m v : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => ∃ d ≤ m, (m + j.val) / 2 ^ d = v

private theorem div_two_pow_eq_zero_of_gt {u d : ℕ} (h : u < 2 ^ d) : u / 2 ^ d = 0 :=
  Nat.div_eq_of_lt h

private theorem heapLeaves_leaf {m v : ℕ} (hm : 2 ≤ m) (hmv : m ≤ v) (hvm : v ≤ 2 * m - 1) :
    heapLeaves m v = {⟨v - m, by omega⟩} := by
  ext j
  simp only [heapLeaves, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨d, -, hd⟩
    cases d with
    | zero =>
      simp only [pow_zero, Nat.div_one] at hd
      exact Fin.ext (by dsimp; omega)
    | succ d =>
      have : (m + j.val) / 2 ^ (d + 1) < m := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        have : (m + j.val) / 2 ^ d < 2 * m := (Nat.div_le_self _ _).trans_lt (by omega)
        omega
      omega
  · rintro rfl
    exact ⟨0, Nat.zero_le _, by simp only [pow_zero, Nat.div_one]; omega⟩

private theorem heapLeaves_internal {m v : ℕ} (hm : 2 ≤ m) (hv1 : 1 ≤ v) (hvm : v < m) :
    Disjoint (heapLeaves m (2 * v)) (heapLeaves m (2 * v + 1)) ∧
      heapLeaves m v = heapLeaves m (2 * v) ∪ heapLeaves m (2 * v + 1) := by
  have hdiv : ∀ u d, u / 2 ^ (d + 1) = v ↔ u / 2 ^ d = 2 * v ∨ u / 2 ^ d = 2 * v + 1 :=
    fun u d => by rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
  have hle_m : ∀ (u d : ℕ), u < 2 * m → 1 ≤ u / 2 ^ d → d < m := by
    intro u d hu hpos
    by_contra hge
    have hm_le : m ≤ d := by omega
    have hpow : 2 * m ≤ 2 ^ d := by
      have h2m : 2 * m ≤ 2 ^ m := by
        clear hge hm_le hpos hu u d hdiv hvm hv1
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ n hn ih => rw [pow_succ]; omega
      exact h2m.trans (Nat.pow_le_pow_right (by norm_num) hm_le)
    have : u / 2 ^ d = 0 := Nat.div_eq_of_lt (hu.trans_le hpow)
    omega
  constructor
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [heapLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    obtain ⟨d₁, -, h1⟩ := hj1
    obtain ⟨d₂, -, h2⟩ := hj2
    rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
    · have : (m + j.val) / 2 ^ d₂ ≤ ((m + j.val) / 2 ^ d₁) / 2 := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
        exact Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      omega
    · omega
    · have : (m + j.val) / 2 ^ d₁ ≤ ((m + j.val) / 2 ^ d₂) / 2 := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
        exact Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      omega
  · ext j
    simp only [heapLeaves, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, -, hd⟩
      cases d with
      | zero => simp only [pow_zero, Nat.div_one] at hd; omega
      | succ d =>
        rcases (hdiv (m + j.val) d).mp hd with h1 | h2
        · exact .inl ⟨d, (hle_m (m + j.val) d (by omega) (by omega)).le, h1⟩
        · exact .inr ⟨d, (hle_m (m + j.val) d (by omega) (by omega)).le, h2⟩
    · rintro (⟨d, -, h1⟩ | ⟨d, -, h2⟩)
      · have hd := hle_m (m + j.val) d (by omega) (by omega)
        exact ⟨d + 1, by omega, (hdiv (m + j.val) d).mpr (.inl h1)⟩
      · have hd := hle_m (m + j.val) d (by omega) (by omega)
        exact ⟨d + 1, by omega, (hdiv (m + j.val) d).mpr (.inr h2)⟩

private theorem div_two_pow_log_eq_one' {u : ℕ} (hu : 1 ≤ u) : u / 2 ^ Nat.log 2 u = 1 := by
  have h1 : 2 ^ Nat.log 2 u ≤ u := Nat.pow_log_le_self 2 (by omega)
  have h2 : u < 2 ^ (Nat.log 2 u + 1) := Nat.lt_pow_succ_log_self one_lt_two u
  rw [pow_succ] at h2
  have hpos : 0 < 2 ^ Nat.log 2 u := Nat.two_pow_pos _
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).2 (by omega)))
    ((Nat.le_div_iff_mul_le hpos).2 (by omega))

private theorem trace_heapXorProgram {m : ℕ} (hm : 2 ≤ m) (x : BitString m)
    (v : ℕ) (hv1 : 1 ≤ v) (hvm : v ≤ 2 * m - 1) :
    (heapXorProgram m).trace Boolean.interpretation x (heapXorNodeWire m v hv1 hvm) =
      parityOn (heapLeaves m v) x := by
  unfold heapXorNodeWire
  split_ifs with hmv
  · rw [Program.trace_input, heapLeaves_leaf hm hmv hvm, parityOn_singleton]
  · set k := m - 1 - v
    have hsub : m - 1 - k = v := by omega
    have hl := trace_heapXorProgram hm x (2 * v) (by omega) (by omega)
    have hr := trace_heapXorProgram hm x (2 * v + 1) (by omega) (by omega)
    have hdisj := heapLeaves_internal hm hv1 (by omega)
    have hw0 : (xorRenamingCastLE (g := 4 * k) (g' := 4 * (m - 1)) (by omega)
        (if h : m ≤ 2 * v then Wire.input ⟨2 * v - m, by omega⟩
          else Wire.gate ⟨4 * (m - 1 - 2 * v) + 3, by omega⟩)) =
        heapXorNodeWire m (2 * v) (by omega) (by omega) := by
      unfold heapXorNodeWire xorRenamingCastLE; split_ifs <;> rfl
    have hw1 : (xorRenamingCastLE (g := 4 * k) (g' := 4 * (m - 1)) (by omega)
        (if h : m ≤ 2 * v + 1 then Wire.input ⟨2 * v + 1 - m, by omega⟩
          else Wire.gate ⟨4 * (m - 1 - (2 * v + 1)) + 3, by omega⟩)) =
        heapXorNodeWire m (2 * v + 1) (by omega) (by omega) := by
      unfold heapXorNodeWire xorRenamingCastLE; split_ifs <;> rfl
    have hw0' : (xorRenamingCastLE (g := 4 * k + 1) (g' := 4 * (m - 1)) (by omega)
        (if h : m ≤ 2 * v then Wire.input ⟨2 * v - m, by omega⟩
          else Wire.gate ⟨4 * (m - 1 - 2 * v) + 3, by omega⟩)) =
        heapXorNodeWire m (2 * v) (by omega) (by omega) := by
      unfold heapXorNodeWire xorRenamingCastLE; split_ifs <;> rfl
    have hw1' : (xorRenamingCastLE (g := 4 * k + 1) (g' := 4 * (m - 1)) (by omega)
        (if h : m ≤ 2 * v + 1 then Wire.input ⟨2 * v + 1 - m, by omega⟩
          else Wire.gate ⟨4 * (m - 1 - (2 * v + 1)) + 3, by omega⟩)) =
        heapXorNodeWire m (2 * v + 1) (by omega) (by omega) := by
      unfold heapXorNodeWire xorRenamingCastLE; split_ifs <;> rfl
    have ht0 : (heapXorProgram m).trace Boolean.interpretation x (Wire.gate ⟨4 * k, by omega⟩) =
        (parityOn (heapLeaves m (2 * v)) x || parityOn (heapLeaves m (2 * v + 1)) x) := by
      rw [Program.trace_gate, lines_heapXorProgram m]
      dsimp only
      rw [heapXorLine_mod0 m k (by omega)]
      simp only [Line.mapWires, Boolean.interpretation, hsub, Function.comp_apply,
        Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
      rw [hw0, hw1, hl, hr]
    have ht1 : (heapXorProgram m).trace Boolean.interpretation x
          (Wire.gate ⟨4 * k + 1, by omega⟩) =
        (parityOn (heapLeaves m (2 * v)) x && parityOn (heapLeaves m (2 * v + 1)) x) := by
      rw [Program.trace_gate, lines_heapXorProgram m]
      dsimp only
      rw [heapXorLine_mod1 m k (by omega)]
      simp only [Line.mapWires, Boolean.interpretation, hsub, Function.comp_apply,
        Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
      rw [hw0', hw1', hl, hr]
    have ht2 : (heapXorProgram m).trace Boolean.interpretation x
          (Wire.gate ⟨4 * k + 2, by omega⟩) =
        !(parityOn (heapLeaves m (2 * v)) x && parityOn (heapLeaves m (2 * v + 1)) x) := by
      rw [Program.trace_gate, lines_heapXorProgram m]
      dsimp only
      rw [heapXorLine_mod2 m k (by omega)]
      simp only [Line.mapWires, Boolean.interpretation, Function.comp_apply, xorRenamingCastLE]
      exact congrArg (!·) ht1
    rw [Program.trace_gate, lines_heapXorProgram m]
    dsimp only
    rw [heapXorLine_mod3 m k (by omega)]
    simp only [Line.mapWires, Boolean.interpretation, Function.comp_apply, Fin.val_zero,
      Fin.val_one, one_ne_zero, ↓reduceIte, xorRenamingCastLE]
    change ((heapXorProgram m).trace Boolean.interpretation x (Wire.gate ⟨4 * k, by omega⟩) &&
        (heapXorProgram m).trace Boolean.interpretation x (Wire.gate ⟨4 * k + 2, by omega⟩)) = _
    rw [ht0, ht2, hdisj.2, parityOn_union hdisj.1]
    cases parityOn (heapLeaves m (2 * v)) x <;>
      cases parityOn (heapLeaves m (2 * v + 1)) x <;> rfl
termination_by 2 * m - v
decreasing_by all_goals omega

private theorem wireDepths_heapXorProgram_le {m : ℕ} (hm : 2 ≤ m) :
    ∀ d v (hv1 : 1 ≤ v) (hvm : v ≤ 2 * m - 1), m ≤ v * 2 ^ d →
      (heapXorProgram m).wireDepths (heapXorNodeWire m v hv1 hvm) ≤ 3 * d := by
  intro d
  induction d with
  | zero =>
    intro v hv1 hvm hle
    simp only [pow_zero, mul_one] at hle
    simp [heapXorNodeWire, hle]
  | succ d ih =>
    intro v hv1 hvm hle
    unfold heapXorNodeWire
    split_ifs with hmv
    · simp
    · set k := m - 1 - v
      have hsub : m - 1 - k = v := by omega
      have hdl : (heapXorProgram m).wireDepths (heapXorNodeWire m (2 * v) (by omega) (by omega)) ≤
          3 * d := ih (2 * v) (by omega) (by omega) (by
        calc m ≤ v * 2 ^ (d + 1) := hle
          _ = 2 * v * 2 ^ d := by ring)
      have hdr : (heapXorProgram m).wireDepths
          (heapXorNodeWire m (2 * v + 1) (by omega) (by omega)) ≤ 3 * d :=
        ih (2 * v + 1) (by omega) (by omega) (by
          calc m ≤ v * 2 ^ (d + 1) := hle
            _ = 2 * v * 2 ^ d := by ring
            _ ≤ (2 * v + 1) * 2 ^ d := Nat.mul_le_mul_right _ (by omega))
      have hd0 : (heapXorProgram m).wireDepths (Wire.gate ⟨4 * k, by omega⟩) ≤ 3 * d + 1 := by
        rw [Program.wireDepths_gateWire, Program.depths_eq_depth_lines, lines_heapXorProgram m]
        dsimp only
        rw [heapXorLine_mod0 m k (by omega)]
        simp only [Line.mapWires]
        refine (Line.depth_le_add_one_iff _ _).mpr fun a => ?_
        dsimp only [Function.comp_apply]
        simp only [hsub]
        by_cases ha0 : a.val = 0
        · simp only [ha0, ↓reduceIte]
          have heq : (xorRenamingCastLE (g := 4 * k) (g' := 4 * (m - 1)) (by omega)).apply
              (if h : m ≤ 2 * v then Wire.input ⟨2 * v - m, by omega⟩
                else Wire.gate ⟨4 * (m - 1 - 2 * v) + 3, by omega⟩) =
              heapXorNodeWire m (2 * v) (by omega) (by omega) := by
            unfold heapXorNodeWire xorRenamingCastLE; split_ifs <;> rfl
          rw [heq]; exact hdl
        · simp only [ha0, ↓reduceIte]
          have heq : (xorRenamingCastLE (g := 4 * k) (g' := 4 * (m - 1)) (by omega)).apply
              (if h : m ≤ 2 * v + 1 then Wire.input ⟨2 * v + 1 - m, by omega⟩
                else Wire.gate ⟨4 * (m - 1 - (2 * v + 1)) + 3, by omega⟩) =
              heapXorNodeWire m (2 * v + 1) (by omega) (by omega) := by
            unfold heapXorNodeWire xorRenamingCastLE; split_ifs <;> rfl
          rw [heq]; exact hdr
      have hd1 : (heapXorProgram m).wireDepths (Wire.gate ⟨4 * k + 1, by omega⟩) ≤ 3 * d + 1 := by
        rw [Program.wireDepths_gateWire, Program.depths_eq_depth_lines, lines_heapXorProgram m]
        dsimp only
        rw [heapXorLine_mod1 m k (by omega)]
        simp only [Line.mapWires]
        refine (Line.depth_le_add_one_iff _ _).mpr fun a => ?_
        dsimp only [Function.comp_apply]
        simp only [hsub]
        by_cases ha0 : a.val = 0
        · simp only [ha0, ↓reduceIte]
          have heq : (xorRenamingCastLE (g := 4 * k + 1) (g' := 4 * (m - 1)) (by omega)).apply
              (if h : m ≤ 2 * v then Wire.input ⟨2 * v - m, by omega⟩
                else Wire.gate ⟨4 * (m - 1 - 2 * v) + 3, by omega⟩) =
              heapXorNodeWire m (2 * v) (by omega) (by omega) := by
            unfold heapXorNodeWire xorRenamingCastLE; split_ifs <;> rfl
          rw [heq]; exact hdl
        · simp only [ha0, ↓reduceIte]
          have heq : (xorRenamingCastLE (g := 4 * k + 1) (g' := 4 * (m - 1)) (by omega)).apply
              (if h : m ≤ 2 * v + 1 then Wire.input ⟨2 * v + 1 - m, by omega⟩
                else Wire.gate ⟨4 * (m - 1 - (2 * v + 1)) + 3, by omega⟩) =
              heapXorNodeWire m (2 * v + 1) (by omega) (by omega) := by
            unfold heapXorNodeWire xorRenamingCastLE; split_ifs <;> rfl
          rw [heq]; exact hdr
      have hd2 : (heapXorProgram m).wireDepths (Wire.gate ⟨4 * k + 2, by omega⟩) ≤ 3 * d + 2 := by
        rw [Program.wireDepths_gateWire, Program.depths_eq_depth_lines, lines_heapXorProgram m]
        dsimp only
        rw [heapXorLine_mod2 m k (by omega)]
        refine (Line.depth_le_add_one_iff _ _).mpr fun a => ?_
        exact hd1
      rw [Program.wireDepths_gateWire, Program.depths_eq_depth_lines, lines_heapXorProgram m]
      dsimp only
      rw [heapXorLine_mod3 m k (by omega)]
      simp only [Line.mapWires]
      refine (Line.depth_le_add_one_iff _ _).mpr fun a => ?_
      dsimp only [Function.comp_apply]
      by_cases ha0 : a.val = 0
      · simp only [ha0, ↓reduceIte, xorRenamingCastLE]
        exact hd0.trans (Nat.add_le_add_left (by decide) (3 * d))
      · simp only [ha0, ↓reduceIte, xorRenamingCastLE]
        exact hd2

/-- `heapXorTreeCircuit m` computes `Cslib.parity m`. -/
theorem computes_heapXorTreeCircuit (m : ℕ) :
    (heapXorTreeCircuit m).Computes Boolean.interpretation (single (parity m)) := by
  intro x
  funext o
  unfold heapXorTreeCircuit
  by_cases h0 : m = 0
  · subst h0
    rw [dite_eq_left rfl]
    simp [Circuit.eval_oneGate, Boolean.interpretation, single, parity, parityOn]
  · rw [dite_eq_right h0]
    by_cases h1 : m = 1
    · subst h1
      rw [dite_eq_left rfl]
      cases hx : x 0 <;>
        simp [Circuit.eval_wiring, single, parity, parityOn, Finset.filter_singleton, hx]
    · rw [dite_eq_right h1]
      have hm : 2 ≤ m := by omega
      have hw : Wire.gate ⟨4 * (m - 2) + 3, by omega⟩ =
          heapXorNodeWire m 1 (by omega) (by omega) := by
        unfold heapXorNodeWire; rw [dite_eq_right (by omega)]; rfl
      change (heapXorProgram m).trace Boolean.interpretation x
          (Wire.gate ⟨4 * (m - 2) + 3, by omega⟩) = parity m x
      rw [hw, trace_heapXorProgram hm x 1 (by omega) (by omega)]
      have huniv : heapLeaves m 1 = Finset.univ := by
        ext j
        simp only [heapLeaves, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨Nat.log 2 (m + j.val), ?_, div_two_pow_log_eq_one' (by omega)⟩
        have hlt : Nat.log 2 (m + j.val) < m := by
          have : m + j.val < 2 ^ m := by
            have h2m : 2 * m ≤ 2 ^ m := by
              clear j hw x o h1 h0
              induction m, hm using Nat.le_induction with
              | base => decide
              | succ n hn ih => rw [pow_succ]; omega
            omega
          exact (Nat.log_lt_of_lt_pow (by omega) this)
        omega
      rw [huniv]
      rfl

/-- `heapXorTreeCircuit m` has depth at most `3 * max 1 (Nat.clog 2 m)`. -/
theorem depth_heapXorTreeCircuit_le (m : ℕ) :
    (heapXorTreeCircuit m).depth ≤ 3 * max 1 (Nat.clog 2 m) := by
  unfold heapXorTreeCircuit
  by_cases h0 : m = 0
  · rw [dite_eq_left h0]
    simp only [Circuit.depth_oneGate]
    exact le_trans (by decide : 1 ≤ 3 * 1) (Nat.mul_le_mul_left 3 (le_max_left _ _))
  · rw [dite_eq_right h0]
    by_cases h1 : m = 1
    · rw [dite_eq_left h1]; simp
    · rw [dite_eq_right h1]
      have hm : 2 ≤ m := by omega
      rw [Circuit.depth_le_iff]
      intro o
      have hw : Wire.gate ⟨4 * (m - 2) + 3, by omega⟩ =
          heapXorNodeWire m 1 (by omega) (by omega) := by
        unfold heapXorNodeWire; rw [dite_eq_right (by omega)]; rfl
      change (heapXorProgram m).wireDepths (Wire.gate ⟨4 * (m - 2) + 3, by omega⟩) ≤ _
      rw [hw]
      exact (wireDepths_heapXorProgram_le hm (Nat.clog 2 m) 1 (by omega) (by omega)
        (by simpa using Nat.le_pow_clog one_lt_two m)).trans
        (Nat.mul_le_mul_left 3 (le_max_right _ _))

/-- Log-space uniformity of `heapXorTreeCircuit`. -/
theorem isLogSpaceUniform_heapXorTreeCircuit :
    IsLogSpaceUniform Boolean.encOp heapXorTreeCircuit := by
  let numGates (n : ℕ) : ℕ := if n = 0 then 1 else if n = 1 then 0 else 4 * (n - 1)
  let outWire (n : ℕ) : ℕ := if n = 0 then 0 else if n = 1 then 0 else n + (4 * (n - 2) + 3)
  let gateAt (n idx : ℕ) : Boolean.Op × List ℕ :=
    if n = 0 then (.const false, [])
    else
      let k := idx / 4
      let r := idx % 4
      let v := n - 1 - k
      let c0 := if n ≤ 2 * v then 2 * v - n else n + (4 * (n - 1 - 2 * v) + 3)
      let c1 := if n ≤ 2 * v + 1 then 2 * v + 1 - n else n + (4 * (n - 1 - (2 * v + 1)) + 3)
      if r = 0 then (.or, [c0, c1])
      else if r = 1 then (.and, [c0, c1])
      else if r = 2 then (.not, [n + (4 * k + 1)])
      else (.and, [n + 4 * k, n + (4 * k + 2)])
  have hcode : ∀ n, (heapXorTreeCircuit n).code =
      ((List.range (numGates n)).map (gateAt n), [outWire n]) := fun n => by
    by_cases h0 : n = 0
    · subst h0
      simp [heapXorTreeCircuit, numGates, outWire, gateAt, Circuit.code, Circuit.oneGate,
        Program.code_gate, Program.code_empty, Line.code, Wire.toNat_gate]
    · by_cases h1 : n = 1
      · subst h1
        simp [heapXorTreeCircuit, numGates, outWire, Circuit.code, Circuit.wiring,
          Program.code_empty, Wire.toNat_input]
      · dsimp only [heapXorTreeCircuit, numGates, outWire]
        rw [dite_eq_right h0, dite_eq_right h1]
        simp only [h0, h1, ↓reduceIte, Circuit.code, heapXorProgram]
        refine Prod.ext ?_ (by simp [Wire.toNat_gate])
        have haux : ∀ (g : ℕ) (hg : g ≤ 4 * (n - 1)),
            (heapXorProgramAux n g hg).code = (List.range g).map (gateAt n) := by
          intro g
          induction g with
          | zero => intro _; rfl
          | succ g ih =>
            intro hg
            simp only [heapXorProgramAux, Program.code_gate, ih (by omega), List.range_succ,
              List.map_append, List.map_singleton]
            congr 1
            refine congrArg List.singleton ?_
            have hcode_line : ∀ (q r : ℕ) (hr4 : r < 4) (hqr : 4 * q + r < 4 * (n - 1)),
                (heapXorLine n (4 * q + r) hqr).code = gateAt n (4 * q + r) := by
              intro q r hr4 hqr
              have hq_div : (4 * q + r) / 4 = q := by omega
              have hr_mod : (4 * q + r) % 4 = r := by omega
              dsimp only [gateAt]
              simp only [h0, hq_div, hr_mod, ↓reduceIte]
              have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
              rcases hr_cases with rfl | rfl | rfl | rfl
              · simp only [Nat.add_zero] at hqr ⊢
                rw [heapXorLine_mod0 n q hqr]
                change (Boolean.Op.or,
                    [(if h : n ≤ 2 * (n - 1 - q) then
                        (Wire.input ⟨2 * (n - 1 - q) - n, by omega⟩ : Wire n (4 * q))
                      else Wire.gate ⟨4 * (n - 1 - 2 * (n - 1 - q)) + 3, by omega⟩).toNat,
                     (if h : n ≤ 2 * (n - 1 - q) + 1 then
                        (Wire.input ⟨2 * (n - 1 - q) + 1 - n, by omega⟩ : Wire n (4 * q))
                      else Wire.gate
                        ⟨4 * (n - 1 - (2 * (n - 1 - q) + 1)) + 3, by omega⟩).toNat]) = _
                simp only [↓reduceIte, Prod.mk.injEq, List.cons.injEq, true_and, and_true]
                constructor <;> split_ifs <;> simp [Wire.toNat]
              · rw [heapXorLine_mod1 n q hqr]
                change (Boolean.Op.and,
                    [(if h : n ≤ 2 * (n - 1 - q) then
                        (Wire.input ⟨2 * (n - 1 - q) - n, by omega⟩ : Wire n (4 * q + 1))
                      else Wire.gate ⟨4 * (n - 1 - 2 * (n - 1 - q)) + 3, by omega⟩).toNat,
                     (if h : n ≤ 2 * (n - 1 - q) + 1 then
                        (Wire.input ⟨2 * (n - 1 - q) + 1 - n, by omega⟩ : Wire n (4 * q + 1))
                      else Wire.gate
                        ⟨4 * (n - 1 - (2 * (n - 1 - q) + 1)) + 3, by omega⟩).toNat]) = _
                simp only [one_ne_zero, ↓reduceIte, Prod.mk.injEq, List.cons.injEq,
                  true_and, and_true]
                constructor <;> split_ifs <;> simp [Wire.toNat]
              · rw [heapXorLine_mod2 n q hqr]
                change (Boolean.Op.not,
                  [(Wire.gate ⟨4 * q + 1, by omega⟩ : Wire n (4 * q + 2)).toNat]) = _
                simp [Wire.toNat]
              · rw [heapXorLine_mod3 n q hqr]
                change (Boolean.Op.and,
                  [(Wire.gate ⟨4 * q, by omega⟩ : Wire n (4 * q + 3)).toNat,
                   (Wire.gate ⟨4 * q + 2, by omega⟩ : Wire n (4 * q + 3)).toNat]) = _
                simp [Wire.toNat]
            have hcl := hcode_line (g / 4) (g % 4) (Nat.mod_lt g (by decide)) (by omega)
            have hline_eq : ∀ {i j : ℕ} (hi : i < 4 * (n - 1)) (hj : j < 4 * (n - 1)),
                i = j → (heapXorLine n i hi).code = (heapXorLine n j hj).code := by
              rintro i _ hi hj rfl; rfl
            exact (hline_eq (by omega) _ (Nat.div_add_mod g 4)).symm.trans
              (hcl.trans (congrArg (gateAt n) (Nat.div_add_mod g 4)))
        exact haux (4 * (n - 1)) le_rfl
  have hid := ComputableInSpace.budget_id (enc := encNat) (.refl _)
  have hnum : ComputableInSpace numGates encNat encNat fun n => (encNat n).length := by
    refine (ComputableInSpace.budget_ite (ComputableInSpace.budget_natIsZero hid)
      (ComputableInSpace.budget_const 1)
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_natEq hid (ComputableInSpace.budget_const 1))
        (ComputableInSpace.budget_const 0)
        (ComputableInSpace.budget_natMul (ComputableInSpace.budget_const 4)
          (ComputableInSpace.budget_natPred hid)))).of_enc_eq fun n => ?_
    simp [numGates]
  have hout : ComputableInSpace outWire encNat encNat fun n => (encNat n).length := by
    refine (ComputableInSpace.budget_ite (ComputableInSpace.budget_natIsZero hid)
      (ComputableInSpace.budget_const 0)
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_natEq hid (ComputableInSpace.budget_const 1))
        (ComputableInSpace.budget_const 0)
        (ComputableInSpace.budget_natAdd hid
          (ComputableInSpace.budget_natAdd
            (ComputableInSpace.budget_natMul (ComputableInSpace.budget_const 4)
              (ComputableInSpace.budget_natSub hid (ComputableInSpace.budget_const 2)))
            (ComputableInSpace.budget_const 3))))).of_enc_eq fun n => ?_
    simp [outWire]
  have hgate : ComputableInSpace (fun p : ℕ × ℕ => gateAt p.1 p.2) (encPair encNat encNat)
      Boolean.encGate fun p => (encPair encNat encNat p).length := by
    have hn := ComputableInSpace.fst encNat encNat
    have hidx := ComputableInSpace.snd encNat encNat
    have hk := ComputableInSpace.budget_natDiv hidx (ComputableInSpace.budget_const 4)
    have hr := ComputableInSpace.budget_natMod hidx (ComputableInSpace.budget_const 4)
    have h4k := ComputableInSpace.budget_natMul (ComputableInSpace.budget_const 4) hk
    have hv := ComputableInSpace.budget_natSub (ComputableInSpace.budget_natPred hn) hk
    have h2v := ComputableInSpace.budget_natMul (ComputableInSpace.budget_const 2) hv
    have h2v1 := ComputableInSpace.budget_natSucc h2v
    have hc0 := ComputableInSpace.budget_ite
      (ComputableInSpace.budget_natLt h2v hn)
      (ComputableInSpace.budget_natAdd hn
        (ComputableInSpace.budget_natAdd
          (ComputableInSpace.budget_natMul (ComputableInSpace.budget_const 4)
            (ComputableInSpace.budget_natSub (ComputableInSpace.budget_natPred hn) h2v))
          (ComputableInSpace.budget_const 3)))
      (ComputableInSpace.budget_natSub h2v hn)
    have hc1 := ComputableInSpace.budget_ite
      (ComputableInSpace.budget_natLt h2v1 hn)
      (ComputableInSpace.budget_natAdd hn
        (ComputableInSpace.budget_natAdd
          (ComputableInSpace.budget_natMul (ComputableInSpace.budget_const 4)
            (ComputableInSpace.budget_natSub (ComputableInSpace.budget_natPred hn) h2v1))
          (ComputableInSpace.budget_const 3)))
      (ComputableInSpace.budget_natSub h2v1 hn)
    have hpairC := ComputableInSpace.budget_cons hc0
      (ComputableInSpace.budget_cons hc1 (ComputableInSpace.budget_const []))
    have hg0 := ComputableInSpace.budget_prod
      (ComputableInSpace.budget_const (encB := Boolean.encOp) Boolean.Op.or) hpairC
    have hg1 := ComputableInSpace.budget_prod
      (ComputableInSpace.budget_const (encB := Boolean.encOp) Boolean.Op.and) hpairC
    have hg2 := ComputableInSpace.budget_prod
      (ComputableInSpace.budget_const (encB := Boolean.encOp) Boolean.Op.not)
      (ComputableInSpace.budget_cons
        (ComputableInSpace.budget_natAdd hn (ComputableInSpace.budget_natSucc h4k))
        (ComputableInSpace.budget_const []))
    have hg3 := ComputableInSpace.budget_prod
      (ComputableInSpace.budget_const (encB := Boolean.encOp) Boolean.Op.and)
      (ComputableInSpace.budget_cons (ComputableInSpace.budget_natAdd hn h4k)
        (ComputableInSpace.budget_cons
          (ComputableInSpace.budget_natAdd hn
            (ComputableInSpace.budget_natAdd h4k (ComputableInSpace.budget_const 2)))
          (ComputableInSpace.budget_const [])))
    refine (ComputableInSpace.budget_ite (ComputableInSpace.budget_natIsZero hn)
      (ComputableInSpace.budget_const (encB := Boolean.encGate) (.const false, ([] : List ℕ)))
      (ComputableInSpace.budget_ite (ComputableInSpace.budget_natIsZero hr) hg0
        (ComputableInSpace.budget_ite
          (ComputableInSpace.budget_natEq hr (ComputableInSpace.budget_const 1)) hg1
          (ComputableInSpace.budget_ite
            (ComputableInSpace.budget_natEq hr (ComputableInSpace.budget_const 2))
            hg2 hg3)))).of_enc_eq fun ⟨n, idx⟩ => ?_
    simp only [gateAt, decide_eq_true_eq]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  exact isLogSpaceUniform_of_unaryGateGen heapXorTreeCircuit numGates outWire gateAt hcode
    ⟨4, 1, fun n => by dsimp only [numGates]; split_ifs <;> omega⟩ hnum hout hgate

/-- **Parity lies in log-space uniform `NC¹`**: `Language.ofSlices parity ∈ LUniformNC 1`. -/
theorem parity_mem_LUniformNC_one : Language.ofSlices parity ∈ LUniformNC 1 := by
  refine ⟨6, heapXorTreeCircuit, isLogSpaceUniform_heapXorTreeCircuit, fun n => ⟨?_, ?_⟩⟩
  · rw [Language.slice_ofSlices]
    exact computes_heapXorTreeCircuit n
  · have hclog : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two n).le
    have h1 := depth_heapXorTreeCircuit_le n
    simp only [pow_one]
    omega

/-- **Parity lies in `L`** (as a direct corollary of `parity_mem_LUniformNC_one` and Borodin's
theorem `LUniformNC_one_subset_L`). -/
theorem parity_mem_L : Language.ofSlices parity ∈ L encBits :=
  LUniformNC_one_subset_L parity_mem_LUniformNC_one

/-- **Separation of uniform `NC¹` from `AC⁰`**: log-space uniform `NC¹` is not contained in
(even non-uniform) `AC⁰`, witnessed by `parity`. -/
theorem LUniformNC_one_not_subset_AC0 : ¬ LUniformNC 1 ⊆ AC0 :=
  fun h => parity_notMem_AC0 (h parity_mem_LUniformNC_one)

end LogSpaceUniformExamples

end Cslib.Logic.BoundedArithmetic
