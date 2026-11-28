/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.WordTransducers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Multi-Tape Word, Frame, and Binary Arithmetic Operations

This module provides linear-time deterministic multi-tape Turing machine realizations (in
`Turing.MultiTapeTM.ComputableInO`) for fundamental bitstring, binary-natural, and framed-list
operations using finite-state transducers, one-work-tape zip transducers, and single-pass
streaming folds, all under standard Lean axioms.

## Main definitions

* `CslibFrontier.Complexity.stripTrailingFalse`: drops trailing `false` bits from a little-endian
  word.
* `CslibFrontier.Complexity.extractFirstFramed`: extracts the payload of the leading framed word
  from a bitstring.
* `CslibFrontier.Complexity.dropFirstFramed`: drops the leading framed word from a bitstring.
* `CslibFrontier.Complexity.parseFramedList`: parses an arbitrary bitstring into a well-formed list
  of bitstrings, acting as the left inverse to `Turing.MultiTapeTM.encList encBits`.

## Main results

* `CslibFrontier.Complexity.computableInO_eqWords_linear`,
  `CslibFrontier.Complexity.computableInO_eq_linear`: linear-time equality of bitstrings and encoded
  values.
* `CslibFrontier.Complexity.computableInO_natLe_linear`,
`CslibFrontier.Complexity.computableInO_natSub_linear`: linear-time binary comparison and saturating
subtraction on `encNat`.
* `CslibFrontier.Complexity.computableInO_of_computableInPolyTime_encNat`: polynomial-time functions
  on `encNat` run in `O(n + 1)` time and space.
* `CslibFrontier.Complexity.computableInO_extractFirstFramed`,
  `CslibFrontier.Complexity.computableInO_dropFirstFramed`,
  `CslibFrontier.Complexity.computableInO_parseFramedList`: linear-time framed-word and framed-list
  parsing.
* `CslibFrontier.Complexity.computableInO_takeFramedList`: single-pass streaming truncation of a
  framed list to its first `B` elements in time `O(|enc| + B * (log B + 1))`.
-/

namespace CslibFrontier.Complexity

open Cslib Turing Turing.MultiTapeTM

public section

/-! ### Linear-time bitstring equality and binary `≤` via zip transducers -/

private def eqZipT : ZipTransducer Bool where
  q₀ := true
  step q p := (q && decide (p.1 = p.2), [])
  final q := [q]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma eqZipT_run_nil (q : Bool) (v : List Bool) :
    eqZipT.run q [] v = [q && decide ([] = v)] := by
  induction v generalizing q with
  | nil =>
    rw [ZipTransducer.run_nil_nil]
    change [q] = [q && true]
    simp
  | cons b v ih =>
    rw [ZipTransducer.run_nil_cons]
    have hstep : eqZipT.step q (none, some b) = (false, []) := by simp [eqZipT]
    rw [hstep, List.nil_append, ih false]
    simp

private lemma eqZipT_run (q : Bool) (u v : List Bool) :
    eqZipT.run q u v = [q && decide (u = v)] := by
  induction u generalizing q v with
  | nil => exact eqZipT_run_nil q v
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      have hstep : eqZipT.step q (some a, none) = (false, []) := by simp [eqZipT]
      rw [hstep, List.nil_append, ih false []]
      simp
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      have hstep : eqZipT.step q (some a, some b) = (q && decide (a = b), []) := by simp [eqZipT]
      rw [hstep, List.nil_append, ih (q && decide (a = b)) v]
      by_cases hab : a = b <;> cases q <;> simp [hab]

/-- **Linear-time bitstring equality** on framed pairs via a one-work-tape zip transducer. -/
theorem computableInO_eqWords_linear :
    ComputableInO (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encPair encBits encBits) encBool
      (fun p => p.1.length + p.2.length) (fun p => p.1.length + p.2.length) := by
  have htm : ComputableInTimeAndSpace (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encPair encBits encBits) encBool
      (fun p => 3 * (frame p.1 ++ p.2).length + 1) (fun p => p.1.length + 2) :=
    ⟨1, _, inferInstance, eqZipT.toTM, fun p => by
      have hrun := eqZipT.computesInTimeAndSpace_toTM p.1 p.2
      have hq : eqZipT.q₀ = true := rfl
      rw [hq, eqZipT_run, Bool.true_and] at hrun
      exact hrun⟩
  refine ComputableInO.of_bounds htm 10
    (fun p => by simp only [List.length_append, length_frame]; omega)
    (fun p => by omega)
    (fun _ => by simp only [encBool_apply, List.length_singleton]; omega)

/-- **Linear-time equality** for any encoded type `α` via `computableInO_eqWords_linear`. -/
theorem computableInO_eq_linear {α : Type} [DecidableEq α] (enc : α ↪ List Bool) :
    ComputableInO (fun p : α × α => decide (p.1 = p.2)) (encPair enc enc) encBool
      (fun p => (enc p.1).length + (enc p.2).length)
      (fun p => (enc p.1).length + (enc p.2).length) := by
  have h : ComputableInO (fun p : α × α => decide (enc p.1 = enc p.2)) (encPair enc enc) encBool
      (fun p => (enc p.1).length + (enc p.2).length)
      (fun p => (enc p.1).length + (enc p.2).length) :=
    computableInO_eqWords_linear.of_encIn_eq (fun p : α × α => (enc p.1, enc p.2)) (fun _ => rfl)
  exact h.of_enc_eq fun p => by simp [enc.injective.eq_iff]

private def leZipT : ZipTransducer Bool where
  q₀ := true
  step q p :=
    let a := p.1.getD false
    let b := p.2.getD false
    (if a == b then q else b, [])
  final q := [q]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma leZipT_run_nil (q : Bool) (v : List Bool) :
    leZipT.run q [] v =
      [decide (0 < v.foldr Nat.bit 0 ∨ (0 = v.foldr Nat.bit 0 ∧ q = true))] := by
  induction v generalizing q with
  | nil =>
    rw [ZipTransducer.run_nil_nil]
    change [q] = _
    cases q <;> simp
  | cons b v ih =>
    rw [ZipTransducer.run_nil_cons]
    have hstep : leZipT.step q (none, some b) = (if false == b then q else b, []) := rfl
    rw [hstep, List.nil_append, ih _]
    congr 1
    rw [decide_eq_decide]
    cases b <;> cases q <;> simp <;> omega

private lemma leZipT_run (q : Bool) (u v : List Bool) :
    leZipT.run q u v =
      [decide (u.foldr Nat.bit 0 < v.foldr Nat.bit 0 ∨
        (u.foldr Nat.bit 0 = v.foldr Nat.bit 0 ∧ q = true))] := by
  induction u generalizing q v with
  | nil => exact leZipT_run_nil q v
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      have hstep : leZipT.step q (some a, none) = (if a == false then q else false, []) := rfl
      rw [hstep, List.nil_append, ih _ []]
      congr 1
      rw [decide_eq_decide]
      cases a <;> cases q <;> simp
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      have hstep : leZipT.step q (some a, some b) = (if a == b then q else b, []) := rfl
      rw [hstep, List.nil_append, ih _ v]
      congr 1
      rw [decide_eq_decide]
      cases a <;> cases b <;> cases q <;> simp <;> omega

/-- **Linear-time binary `≤` comparison** on `encNat` via a one-work-tape zip transducer. -/
theorem computableInO_natLe_linear :
    ComputableInO (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) (encPair encNat encNat) encBool
      (fun p => (encNat p.1).length + (encNat p.2).length)
      (fun p => (encNat p.1).length + (encNat p.2).length) := by
  have htm : ComputableInTimeAndSpace (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encPair encNat encNat) encBool
      (fun p => 3 * (frame (encNat p.1) ++ encNat p.2).length + 1)
      (fun p => (encNat p.1).length + 2) :=
    ⟨1, _, inferInstance, leZipT.toTM, fun p => by
      have hrun := leZipT.computesInTimeAndSpace_toTM (encNat p.1) (encNat p.2)
      have hq : leZipT.q₀ = true := rfl
      rw [hq, leZipT_run] at hrun
      simpa [encNat_apply, Nat.foldr_bit_bits, Nat.le_iff_lt_or_eq] using hrun⟩
  refine ComputableInO.of_bounds htm 10
    (fun p => by simp only [List.length_append, length_frame]; omega)
    (fun p => by omega)
    (fun _ => by simp only [encBool_apply, List.length_singleton]; omega)

/-! ### Trailing-zero stripping and linear-time binary subtraction -/

private def dropLeadingFalseT : Transducer Bool Bool where
  q₀ := false
  step
    | false, false => (false, [])
    | false, true => (true, [true])
    | true, b => (true, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma dropLeadingFalseT_run_true (w : List Bool) :
    dropLeadingFalseT.run true w = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Transducer.run_cons]
    have hstep : dropLeadingFalseT.step true b = (true, [b]) := rfl
    rw [hstep, List.singleton_append, ih]

private lemma dropLeadingFalseT_run_false (w : List Bool) :
    dropLeadingFalseT.run false w = w.dropWhile (!·) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Transducer.run_cons]
    cases b
    · have hstep : dropLeadingFalseT.step false false = (false, []) := rfl
      rw [hstep, List.nil_append, ih]; rfl
    · have hstep : dropLeadingFalseT.step false true = (true, [true]) := rfl
      rw [hstep, List.singleton_append, dropLeadingFalseT_run_true]; rfl

/-- Strip trailing `false` bits from a bitstring, yielding the canonical `Nat.bits` representation
of its little-endian value. -/
@[expose] def stripTrailingFalse (w : List Bool) : List Bool :=
  (w.reverse.dropWhile (!·)).reverse

/-- Stripping trailing `false` bits from the empty word yields `[]`. -/
@[simp] theorem stripTrailingFalse_nil : stripTrailingFalse [] = [] := rfl

/-- Reversing `stripTrailingFalse w.reverse` drops leading `false` bits from `w`. -/
theorem reverse_stripTrailingFalse_reverse (w : List Bool) :
    (stripTrailingFalse w.reverse).reverse = w.dropWhile (!·) := by
  simp [stripTrailingFalse]

/-- Stripping trailing `false` bits never increases bitstring length. -/
theorem length_stripTrailingFalse_le (w : List Bool) :
    (stripTrailingFalse w).length ≤ w.length := by
  simp only [stripTrailingFalse, List.length_reverse]
  have h := List.Sublist.length_le (List.dropWhile_suffix (p := (!·)) (l := w.reverse)).sublist
  simpa only [List.length_reverse] using h

/-- Stripping trailing `false` bits is computable in linear time and space. -/
theorem computableInO_stripTrailingFalse :
    ComputableInO stripTrailingFalse encBits encBits List.length List.length := by
  have hrev : ComputableInO List.reverse encBits encBits List.length List.length :=
    ComputableInO.of_bounds ComputableInTimeAndSpace.reverse_bits 4
      (fun l => by omega) (fun _ => Nat.zero_le _) (fun l => by simp; omega)
  have hdrop : ComputableInO (fun w : List Bool => w.dropWhile (!·)) encBits encBits
      List.length List.length :=
    ComputableInO.of_bounds
      (dropLeadingFalseT.computableInTimeAndSpace fun w =>
        (dropLeadingFalseT_run_false w).symm) 8
      (fun l => by simp; omega) (fun _ => Nat.zero_le _)
      (fun l => by
        simp only [encBits_apply]
        have := List.Sublist.length_le (List.dropWhile_suffix (p := (!·)) (l := l)).sublist
        omega)
  have hcomp := hrev.comp (hdrop.comp hrev)
  refine hcomp.mono 4 (fun w => ?_) (fun w => ?_) <;>
    · simp only [Function.comp_apply, List.length_reverse]
      have := List.Sublist.length_le (List.dropWhile_suffix (p := (!·)) (l := w.reverse)).sublist
      simp only [List.length_reverse] at this
      omega

/-- `stripTrailingFalse` turns any little-endian bit list into `(w.foldr Nat.bit 0).bits`. -/
theorem stripTrailingFalse_eq_bits_foldr (w : List Bool) :
    stripTrailingFalse w = (w.foldr Nat.bit 0).bits := by
  have hgo : ∀ v : List Bool, 0 < v.foldr Nat.bit 1 ∧ (v.foldr Nat.bit 1).bits = v ++ [true] := by
    intro v
    induction v with
    | nil => simp
    | cons c v ihv =>
      rcases ihv with ⟨hpos, hbits⟩
      cases c
      · refine ⟨by simp only [List.foldr_cons, Nat.bit_false]; omega, ?_⟩
        rw [List.foldr_cons, Nat.bit_false, Nat.bit0_bits (v.foldr Nat.bit 1) hpos.ne', hbits,
          List.cons_append]
      · refine ⟨by simp only [List.foldr_cons, Nat.bit_true]; omega, ?_⟩
        rw [List.foldr_cons, Nat.bit_true, Nat.bit1_bits, hbits, List.cons_append]
  have haux : ∀ u : List Bool, (u.dropWhile (!·)).reverse = (u.reverse.foldr Nat.bit 0).bits := by
    intro u
    induction u with
    | nil => rfl
    | cons b u ih =>
      cases b
      · simp only [List.dropWhile_cons, Bool.not_false, ↓reduceIte, List.reverse_cons,
          List.foldr_append, List.foldr_cons, List.foldr_nil, Nat.bit_false, mul_zero]
        exact ih
      · simp only [List.dropWhile_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil, Nat.bit_true]
        exact (hgo u.reverse).2.symm
  simpa [stripTrailingFalse] using haux w.reverse

private def subZipT : ZipTransducer Bool where
  q₀ := false
  step borrow p :=
    let a := p.1.getD false
    let b := p.2.getD false
    ((!a && (b || borrow)) || (b && borrow), [a ^^ b ^^ borrow])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma subZipT_foldr (borrow : Bool) (u v : List Bool)
    (hle : v.foldr Nat.bit 0 + borrow.toNat ≤ u.foldr Nat.bit 0) :
    (subZipT.run borrow u v).foldr Nat.bit 0 =
      u.foldr Nat.bit 0 - (v.foldr Nat.bit 0 + borrow.toNat) := by
  induction u generalizing borrow v with
  | nil =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_nil_nil]
      change ([] : List Bool).foldr Nat.bit 0 = _
      simp
    | cons b v =>
      simp only [List.foldr_nil, List.foldr_cons] at hle
      have hb0 : b = false := by cases b <;> simp [Nat.bit] at hle ⊢
      have hv0 : v.foldr Nat.bit 0 = 0 := by subst hb0; simp at hle; omega
      have hbr0 : borrow = false := by subst hb0; cases borrow <;> simp at hle ⊢
      subst hb0; subst hbr0
      have hzero : ∀ w : List Bool, w.foldr Nat.bit 0 = 0 →
          (subZipT.run false [] w).foldr Nat.bit 0 = 0 := by
        intro w hw
        induction w with
        | nil =>
          rw [ZipTransducer.run_nil_nil]
          change ([] : List Bool).foldr Nat.bit 0 = 0
          rfl
        | cons c w ihw =>
          have hc : c = false := by cases c <;> simp [Nat.bit] at hw ⊢
          have hw' : w.foldr Nat.bit 0 = 0 := by subst hc; simp at hw; omega
          subst hc
          rw [ZipTransducer.run_nil_cons]
          have hst : subZipT.step false (none, some false) = (false, [false]) := rfl
          rw [hst, List.singleton_append, List.foldr_cons, Nat.bit_false, ihw hw']
      rw [hzero (false :: v) (by simp [hv0])]
      simp [hv0]
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      cases a <;> cases borrow
      · have hst : subZipT.step false (some false, none) = (false, [false]) := rfl
        rw [hst, List.singleton_append, List.foldr_cons, ih false [] (by simp)]
        simp
      · have hst : subZipT.step true (some false, none) = (true, [true]) := rfl
        rw [hst, List.singleton_append, List.foldr_cons]
        simp only [List.foldr_cons, List.foldr_nil, Nat.bit_false, Bool.toNat_true] at hle
        rw [ih true [] (by simp; omega)]
        simp; omega
      · have hst : subZipT.step false (some true, none) = (false, [true]) := rfl
        rw [hst, List.singleton_append, List.foldr_cons, ih false [] (by simp)]
        simp
      · have hst : subZipT.step true (some true, none) = (false, [false]) := rfl
        rw [hst, List.singleton_append, List.foldr_cons, ih false [] (by simp)]
        simp
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      simp only [List.foldr_cons] at hle ⊢
      cases a <;> cases b <;> cases borrow
      · have hst : subZipT.step false (some false, some false) = (false, [false]) := rfl
        rw [hst, List.singleton_append, List.foldr_cons, ih false v (by simp at hle ⊢; omega)]
        simp at hle ⊢; omega
      · have hst : subZipT.step true (some false, some false) = (true, [true]) := rfl
        rw [hst, List.singleton_append, List.foldr_cons, ih true v (by simp at hle ⊢; omega)]
        simp at hle ⊢; omega
      · have hst : subZipT.step false (some false, some true) = (true, [true]) := rfl
        rw [hst, List.singleton_append, List.foldr_cons, ih true v (by simp at hle ⊢; omega)]
        simp at hle ⊢; omega
      · have hst : subZipT.step true (some false, some true) = (true, [false]) := rfl
        rw [hst, List.singleton_append, List.foldr_cons, ih true v (by simp at hle ⊢; omega)]
        simp at hle ⊢; omega
      · have hst : subZipT.step false (some true, some false) = (false, [true]) := rfl
        rw [hst, List.singleton_append, List.foldr_cons, ih false v (by simp at hle ⊢; omega)]
        simp at hle ⊢; omega
      · have hst : subZipT.step true (some true, some false) = (false, [false]) := rfl
        rw [hst, List.singleton_append, List.foldr_cons, ih false v (by simp at hle ⊢; omega)]
        simp at hle ⊢; omega
      · have hst : subZipT.step false (some true, some true) = (false, [false]) := rfl
        rw [hst, List.singleton_append, List.foldr_cons, ih false v (by simp at hle ⊢; omega)]
        simp at hle ⊢; omega
      · have hst : subZipT.step true (some true, some true) = (true, [true]) := rfl
        rw [hst, List.singleton_append, List.foldr_cons, ih true v (by simp at hle ⊢; omega)]
        simp at hle ⊢; omega

private lemma subZipT_run_length (q : Bool) (u v : List Bool) :
    (subZipT.run q u v).length ≤ max u.length v.length := by
  induction u generalizing q v with
  | nil =>
    induction v generalizing q with
    | nil =>
      rw [ZipTransducer.run_nil_nil]
      change ([] : List Bool).length ≤ _
      simp
    | cons b v ihv =>
      rw [ZipTransducer.run_nil_cons]
      have hlen2 : (subZipT.step q (none, some b)).2.length = 1 := rfl
      have hrec := ihv (subZipT.step q (none, some b)).1
      simp only [List.length_append, hlen2, List.length_cons, List.length_nil,
        Nat.zero_max] at hrec ⊢
      omega
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      have hlen2 : (subZipT.step q (some a, none)).2.length = 1 := rfl
      have hrec := ih (subZipT.step q (some a, none)).1 []
      simp only [List.length_append, hlen2, List.length_cons, List.length_nil,
        Nat.max_zero] at hrec ⊢
      omega
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      have hlen2 : (subZipT.step q (some a, some b)).2.length = 1 := rfl
      have hrec := ih (subZipT.step q (some a, some b)).1 v
      simp only [List.length_append, hlen2, List.length_cons] at hrec ⊢
      omega

/-- **Linear-time binary saturating subtraction** `a - b` on `encNat`. -/
theorem computableInO_natSub_linear :
    ComputableInO (fun p : ℕ × ℕ => p.1 - p.2) (encPair encNat encNat) encNat
      (fun p => (encNat p.1).length + (encNat p.2).length)
      (fun p => (encNat p.1).length + (encNat p.2).length) := by
  have hraw : ComputableInO (fun p : ℕ × ℕ => subZipT.run false (encNat p.1) (encNat p.2))
      (encPair encNat encNat) encBits
      (fun p => (encNat p.1).length + (encNat p.2).length)
      (fun p => (encNat p.1).length + (encNat p.2).length) := by
    refine ComputableInO.of_bounds
      ⟨1, _, inferInstance, subZipT.toTM, fun p => subZipT.computesInTimeAndSpace_toTM _ _⟩ 10
      (fun p => by simp only [List.length_append, length_frame]; omega)
      (fun p => by omega)
      (fun p => by
        have := subZipT_run_length false (encNat p.1) (encNat p.2)
        simp only [encBits_apply]; omega)
  have hsubPos : ComputableInO
      (fun p : ℕ × ℕ => (subZipT.run false (encNat p.1) (encNat p.2)).foldr Nat.bit 0)
      (encPair encNat encNat) encNat
      (fun p => (encNat p.1).length + (encNat p.2).length)
      (fun p => (encNat p.1).length + (encNat p.2).length) :=
    (computableInO_stripTrailingFalse.comp_linear hraw).of_enc_eq fun p => by
      simp only [Function.comp_apply, encBits_apply, encNat_apply, stripTrailingFalse_eq_bits_foldr]
  have hswap : ComputableInO (fun p : ℕ × ℕ => (p.2, p.1))
      (encPair encNat encNat) (encPair encNat encNat)
      (fun p => (encPair encNat encNat p).length) (fun p => (encPair encNat encNat p).length) :=
    ((ComputableInO.snd encNat encNat).prod (ComputableInO.fst encNat encNat)).mono 2
      (fun _ => by omega) (fun _ => by omega)
  have hle : ComputableInO (fun p : ℕ × ℕ => decide (p.2 ≤ p.1)) (encPair encNat encNat) encBool
      (fun p => (encNat p.1).length + (encNat p.2).length)
      (fun p => (encNat p.1).length + (encNat p.2).length) :=
    (computableInO_natLe_linear.comp hswap).mono 4
      (fun p => by simp only [length_encPair]; omega)
      (fun p => by simp only [length_encPair]; omega)
  have hite := hle.ite hsubPos (ComputableInO.constZero 0)
  refine (hite.mono 4
    (fun p => by split_ifs <;> (try simp only [length_encPair]) <;> omega)
    (fun p => by split_ifs <;> omega)).of_enc_eq fun p => ?_
  split_ifs with h
  · have hle' : p.2 ≤ p.1 := of_decide_eq_true h
    have h1 := subZipT_foldr false (encNat p.1) (encNat p.2)
      (by simp [encNat_apply, Nat.foldr_bit_bits, hle'])
    simp only [encNat_apply, Nat.foldr_bit_bits, Bool.toNat_false, add_zero] at h1
    simp only [encNat_apply, h1]
  · have hgt : p.1 < p.2 := by simp at h; omega
    rw [Nat.sub_eq_zero_of_le hgt.le]

/-- Any function computable in polynomial time on binary natural numbers `encNat` is computable in
`ComputableInO` time and space `O(k + 1)`. -/
theorem computableInO_of_computableInPolyTime_encNat {G : ℕ → ℕ}
    (hG : ComputableInPolyTime G encNat encNat) :
    ComputableInO G encNat encNat (fun k => k + 1) (fun k => k + 1) := by
  obtain ⟨c, d, k, State, hfin, tm, htm⟩ := Internal.NormalForm.polyTime hG
  obtain ⟨C, hC⟩ := exists_pow_length_encNat_le d
  refine ComputableInO.of_bounds
    ⟨k, State, hfin, tm, fun n => (htm n).computesInTimeAndSpace⟩ (c * C + 1)
    (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · have h1 := hC n
    calc c * ((encNat n).length + 1) ^ d
        ≤ c * (C * (n + 1)) := Nat.mul_le_mul_left c h1
      _ = c * C * (n + 1) := by ring
      _ ≤ (c * C + 1) * (n + 1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  · have h1 := hC n
    calc c * ((encNat n).length + 1) ^ d
        ≤ c * (C * (n + 1)) := Nat.mul_le_mul_left c h1
      _ = c * C * (n + 1) := by ring
      _ ≤ (c * C + 1) * (n + 1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  · have hlen := (htm n).length_output_le
    have h1 := hC n
    calc (encNat (G n)).length
        ≤ c * ((encNat n).length + 1) ^ d := hlen
      _ ≤ c * (C * (n + 1)) := Nat.mul_le_mul_left c h1
      _ = c * C * (n + 1) := by ring
      _ ≤ (c * C + 1) * (n + 1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)

/-! ### Linear-time framed-word and framed-list transducers -/

private def extractFirstFramedT : Transducer Bool (Fin 3) where
  q₀ := 0
  step q b := match q, b with
    | 0, true => (1, [])
    | 0, false => (2, [])
    | 1, b => (0, [b])
    | 2, _ => (2, [])
  final _ := []
  length_step_le q b := by fin_cases q <;> cases b <;> simp
  length_final_le _ := by simp

/-- Extract the payload of the leading framed word from a bitstring. -/
def extractFirstFramed (w : List Bool) : List Bool :=
  extractFirstFramedT.run 0 w

private lemma extractFirstFramedT_run_two (w : List Bool) :
    extractFirstFramedT.run 2 w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Transducer.run_cons]
    have hst : extractFirstFramedT.step 2 b = (2, []) := rfl
    rw [hst, List.nil_append, ih]

/-- `extractFirstFramed (frame w ++ rest) = w`. -/
@[simp] theorem extractFirstFramed_frame_append (w rest : List Bool) :
    extractFirstFramed (frame w ++ rest) = w := by
  unfold extractFirstFramed
  induction w with
  | nil =>
    rw [frame_nil, List.singleton_append, Transducer.run_cons]
    have hst : extractFirstFramedT.step 0 false = (2, []) := rfl
    rw [hst, List.nil_append, extractFirstFramedT_run_two]
  | cons b w ih =>
    rw [frame_cons, List.cons_append, List.cons_append, Transducer.run_cons]
    have h1 : extractFirstFramedT.step 0 true = (1, []) := rfl
    rw [h1, List.nil_append, Transducer.run_cons]
    have h2 : extractFirstFramedT.step 1 b = (0, [b]) := rfl
    rw [h2, List.singleton_append, ih]

/-- `extractFirstFramed w` is no longer than `w`. -/
theorem length_extractFirstFramed_le (w : List Bool) :
    (extractFirstFramed w).length ≤ w.length := by
  have hgo : ∀ (q : Fin 3) (u : List Bool), (extractFirstFramedT.run q u).length ≤ u.length := by
    intro q u
    induction u generalizing q with
    | nil => simp [extractFirstFramedT]
    | cons b u ih =>
      rw [Transducer.run_cons, List.length_append]
      have h1 : (extractFirstFramedT.step q b).2.length ≤ 1 := by
        fin_cases q <;> cases b <;> simp [extractFirstFramedT]
      have h2 := ih (extractFirstFramedT.step q b).1
      simp only [List.length_cons]; omega
  exact hgo 0 w

/-- `extractFirstFramed` is computable in linear time and zero workspace. -/
theorem computableInO_extractFirstFramed :
    ComputableInO extractFirstFramed encBits encBits List.length List.length :=
  ComputableInO.of_bounds
    (extractFirstFramedT.computableInTimeAndSpace fun _ => rfl) 8
    (fun l => by simp; omega) (fun _ => Nat.zero_le _)
    (fun l => by
      simp only [encBits_apply]
      have := length_extractFirstFramed_le l
      omega)

private def dropFirstFramedT : Transducer Bool (Fin 3) where
  q₀ := 0
  step q b := match q, b with
    | 0, true => (1, [])
    | 0, false => (2, [])
    | 1, _ => (0, [])
    | 2, b => (2, [b])
  final _ := []
  length_step_le q b := by fin_cases q <;> cases b <;> simp
  length_final_le _ := by simp

/-- Drop the leading framed word from a bitstring, returning the remaining suffix. -/
def dropFirstFramed (w : List Bool) : List Bool :=
  dropFirstFramedT.run 0 w

private lemma dropFirstFramedT_run_two (w : List Bool) :
    dropFirstFramedT.run 2 w = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Transducer.run_cons]
    have hst : dropFirstFramedT.step 2 b = (2, [b]) := rfl
    rw [hst, List.singleton_append, ih]

/-- `dropFirstFramed (frame w ++ rest) = rest`. -/
@[simp] theorem dropFirstFramed_frame_append (w rest : List Bool) :
    dropFirstFramed (frame w ++ rest) = rest := by
  unfold dropFirstFramed
  induction w with
  | nil =>
    rw [frame_nil, List.singleton_append, Transducer.run_cons]
    have hst : dropFirstFramedT.step 0 false = (2, []) := rfl
    rw [hst, List.nil_append, dropFirstFramedT_run_two]
  | cons b w ih =>
    rw [frame_cons, List.cons_append, List.cons_append, Transducer.run_cons]
    have h1 : dropFirstFramedT.step 0 true = (1, []) := rfl
    rw [h1, List.nil_append, Transducer.run_cons]
    have h2 : dropFirstFramedT.step 1 b = (0, []) := rfl
    rw [h2, List.nil_append, ih]

/-- `dropFirstFramed w` is no longer than `w`. -/
theorem length_dropFirstFramed_le (w : List Bool) : (dropFirstFramed w).length ≤ w.length := by
  have hgo : ∀ (q : Fin 3) (u : List Bool), (dropFirstFramedT.run q u).length ≤ u.length := by
    intro q u
    induction u generalizing q with
    | nil => simp [dropFirstFramedT]
    | cons b u ih =>
      rw [Transducer.run_cons, List.length_append]
      have h1 : (dropFirstFramedT.step q b).2.length ≤ 1 := by
        fin_cases q <;> cases b <;> simp [dropFirstFramedT]
      have h2 := ih (dropFirstFramedT.step q b).1
      simp only [List.length_cons]; omega
  exact hgo 0 w

/-- `dropFirstFramed` is computable in linear time and zero workspace. -/
theorem computableInO_dropFirstFramed :
    ComputableInO dropFirstFramed encBits encBits List.length List.length :=
  ComputableInO.of_bounds
    (dropFirstFramedT.computableInTimeAndSpace fun _ => rfl) 8
    (fun l => by simp; omega) (fun _ => Nat.zero_le _)
    (fun l => by
      simp only [encBits_apply]
      have := length_dropFirstFramed_le l
      omega)

private def sanitizeFramesT : Transducer Bool (Fin 3) where
  q₀ := 0
  step q b := match q, b with
    | 0, true => (2, [true])
    | 0, false => (0, [false])
    | 1, true => (2, [true])
    | 1, false => (0, [false])
    | 2, b => (1, [b])
  final q := match q with
    | 0 => []
    | 1 => [false]
    | 2 => [false, false]
  length_step_le q b := by fin_cases q <;> cases b <;> simp
  length_final_le q := by fin_cases q <;> simp

private def parseFramedAux : Fin 3 → List Bool → List Bool → List (List Bool)
  | 0, _, [] => []
  | 1, acc, [] => [acc.reverse]
  | 2, acc, [] => [(false :: acc).reverse]
  | 0, _, true :: rest => parseFramedAux 2 [] rest
  | 0, _, false :: rest => [] :: parseFramedAux 0 [] rest
  | 1, acc, true :: rest => parseFramedAux 2 acc rest
  | 1, acc, false :: rest => acc.reverse :: parseFramedAux 0 [] rest
  | 2, acc, b :: rest => parseFramedAux 1 (b :: acc) rest

private lemma sanitizeFramesT_run_eq_encList :
    ∀ (w : List Bool) (q : Fin 3) (acc : List Bool),
      (q = 0 → acc = []) →
      (if q = 0 then [] else frame acc.reverse |>.dropLast) ++
          (if q = 2 then [true] else []) ++ sanitizeFramesT.run q w =
        encList encBits (parseFramedAux q acc w) := by
  have hframe_dropLast : ∀ (u : List Bool), (frame u).dropLast ++ [false] = frame u := by
    intro u
    induction u with
    | nil => rfl
    | cons b u ih =>
      rw [frame_cons, List.dropLast_cons_of_ne_nil (by simp),
        List.dropLast_cons_of_ne_nil (frame_ne_nil u), List.cons_append, List.cons_append, ih]
  have hframe_snoc : ∀ (u : List Bool) (b : Bool),
      (frame u).dropLast ++ [true, b] = (frame (u ++ [b])).dropLast := by
    intro u b
    induction u with
    | nil => rfl
    | cons c u ih =>
      rw [List.cons_append, frame_cons, frame_cons,
        List.dropLast_cons_of_ne_nil (by simp),
        List.dropLast_cons_of_ne_nil (frame_ne_nil u),
        List.dropLast_cons_of_ne_nil (by simp),
        List.dropLast_cons_of_ne_nil (frame_ne_nil (u ++ [b])),
        List.cons_append, List.cons_append, ih]
  intro w
  induction w with
  | nil =>
    intro q acc hq
    have hqc : q = 0 ∨ q = 1 ∨ q = 2 := by fin_cases q <;> simp
    rcases hqc with rfl | rfl | rfl
    · simp only [↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, List.nil_append, parseFramedAux,
        encList_nil]
      rfl
    · simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte,
        List.append_nil, parseFramedAux, encList_cons, encList_nil, encBits_apply]
      exact hframe_dropLast acc.reverse
    · simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, List.reverse_cons, parseFramedAux,
        encList_cons, encList_nil, List.append_nil, encBits_apply]
      change (frame acc.reverse).dropLast ++ [true] ++ [false, false] =
        frame (acc.reverse ++ [false])
      rw [← hframe_dropLast (acc.reverse ++ [false]), ← hframe_snoc acc.reverse false]
      simp
  | cons b w ih =>
    intro q acc hq
    have hqc : q = 0 ∨ q = 1 ∨ q = 2 := by fin_cases q <;> simp
    rcases hqc with rfl | rfl | rfl
    · cases b
      · rw [Transducer.run_cons]
        have hst : sanitizeFramesT.step 0 false = (0, [false]) := rfl
        have hrec := ih 0 [] (fun _ => rfl)
        simp only [↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, List.nil_append] at hrec ⊢
        rw [hst, parseFramedAux, encList_cons, encBits_apply, frame_nil, List.singleton_append,
          List.singleton_append, hrec]
      · rw [Transducer.run_cons]
        have hst : sanitizeFramesT.step 0 true = (2, [true]) := rfl
        have hrec := ih 2 [] (by intro h; exact nomatch h)
        simp only [↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
          List.nil_append, List.reverse_nil, frame_nil, List.dropLast_singleton] at hrec ⊢
        rw [hst, parseFramedAux, ← hrec]
    · cases b
      · rw [Transducer.run_cons]
        have hst : sanitizeFramesT.step 1 false = (0, [false]) := rfl
        have hrec := ih 0 [] (fun _ => rfl)
        simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
          ↓reduceIte, List.append_nil, show (0 : Fin 3) ≠ 2 by decide,
          List.nil_append] at hrec ⊢
        rw [hst, parseFramedAux, encList_cons, encBits_apply, ← List.append_assoc,
          hframe_dropLast, hrec]
      · rw [Transducer.run_cons]
        have hst : sanitizeFramesT.step 1 true = (2, [true]) := rfl
        have hrec := ih 2 acc (by intro h; exact nomatch h)
        simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
          show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, List.append_nil] at hrec ⊢
        rw [hst, parseFramedAux, ← List.append_assoc, hrec]
    · rw [Transducer.run_cons]
      have hst : sanitizeFramesT.step 2 b = (1, [b]) := rfl
      have hrec := ih 1 (b :: acc) (by intro h; exact nomatch h)
      simp only [show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 0 by decide,
        show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, List.append_nil, List.reverse_cons] at hrec ⊢
      rw [hst, parseFramedAux, ← hrec, ← hframe_snoc acc.reverse b]
      simp

/-- Parse an arbitrary bitstring into a well-formed list of bitstrings via `sanitizeFramesT`. -/
def parseFramedList (w : List Bool) : List (List Bool) :=
  parseFramedAux 0 [] w

private lemma encList_parseFramedList (w : List Bool) :
    encList encBits (parseFramedList w) = sanitizeFramesT.run 0 w := by
  have h := sanitizeFramesT_run_eq_encList w 0 [] (fun _ => rfl)
  simpa [parseFramedList] using h.symm

/-- `parseFramedList` is a left inverse to `encList encBits`. -/
@[simp] theorem parseFramedList_encList (l : List (List Bool)) :
    parseFramedList (encList encBits l) = l := by
  apply (encList encBits).injective
  rw [encList_parseFramedList]
  have hframe : ∀ (u rest : List Bool),
      sanitizeFramesT.run 0 (frame u ++ rest) = frame u ++ sanitizeFramesT.run 0 rest := by
    intro u
    induction u with
    | nil =>
      intro rest
      rw [frame_nil, List.singleton_append, Transducer.run_cons]
      rfl
    | cons b u ih =>
      intro rest
      have hinner : ∀ (v r : List Bool),
          sanitizeFramesT.run 1 (frame v ++ r) = frame v ++ sanitizeFramesT.run 0 r := by
        intro v
        induction v with
        | nil =>
          intro r; rw [frame_nil, List.singleton_append, Transducer.run_cons]; rfl
        | cons c v ihv =>
          intro r
          rw [frame_cons, List.cons_append, List.cons_append, Transducer.run_cons]
          have h1 : sanitizeFramesT.step 1 true = (2, [true]) := rfl
          rw [h1, Transducer.run_cons]
          have h2 : sanitizeFramesT.step 2 c = (1, [c]) := rfl
          rw [h2, ihv r]
          simp
      rw [frame_cons, List.cons_append, List.cons_append, Transducer.run_cons]
      have h1 : sanitizeFramesT.step 0 true = (2, [true]) := rfl
      rw [h1, Transducer.run_cons]
      have h2 : sanitizeFramesT.step 2 b = (1, [b]) := rfl
      rw [h2, hinner u rest]
      simp
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [encList_cons, hframe, ih]

/-- The encoded length of `parseFramedList w` is at most `w.length + 2`. -/
theorem length_encList_parseFramedList_le (w : List Bool) :
    (encList encBits (parseFramedList w)).length ≤ w.length + 2 := by
  rw [encList_parseFramedList]
  have hgo : ∀ (q : Fin 3) (u : List Bool), (sanitizeFramesT.run q u).length ≤ u.length + 2 := by
    intro q u
    induction u generalizing q with
    | nil => fin_cases q <;> simp [sanitizeFramesT]
    | cons b u ih =>
      rw [Transducer.run_cons, List.length_append]
      have h1 : (sanitizeFramesT.step q b).2.length ≤ 1 := by
        fin_cases q <;> cases b <;> simp [sanitizeFramesT]
      have h2 := ih (sanitizeFramesT.step q b).1
      simp only [List.length_cons]; omega
  exact hgo 0 w

/-- `parseFramedList` is computable in linear time and zero workspace. -/
theorem computableInO_parseFramedList :
    ComputableInO parseFramedList encBits (encList encBits) List.length List.length :=
  ComputableInO.of_bounds
    (sanitizeFramesT.computableInTimeAndSpace fun w => encList_parseFramedList w) 8
    (fun l => by simp; omega) (fun _ => Nat.zero_le _)
    (fun l => by
      have := length_encList_parseFramedList_le l
      omega)

/-! ### Single-pass streaming truncation of a framed list -/

private lemma streamEmit_takeList (B : ℕ) (l : List (List Bool)) :
    streamEmit (fun p : ℕ × List Bool => p.1 - 1)
      (fun p => encList encBits (if p.1 = 0 then [] else [p.2])) B l =
      encList encBits (l.take B) := by
  induction l generalizing B with
  | nil => simp [streamEmit, encList_nil]
  | cons a l ih =>
    cases B with
    | zero =>
      simp only [streamEmit, ↓reduceIte, encList_nil, List.nil_append, Nat.zero_sub, List.take_zero]
      exact ih 0
    | succ B =>
      simp only [streamEmit, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.take_succ_cons,
        encList_cons, encList_nil, List.append_nil]
      rw [ih B]

private lemma streamState_sub_one (B : ℕ) (l : List (List Bool)) (j : ℕ) :
    streamState B (fun p : ℕ × List Bool => p.1 - 1) l j = B - min j l.length := by
  have haux : ∀ (u : List (List Bool)) (k : ℕ), u.foldl (fun s _ => s - 1) k = k - u.length := by
    intro u
    induction u with
    | nil => intro k; simp
    | cons a u ih => intro k; simp [ih]; omega
  rw [streamState, haux, List.length_take]

/-- **Single-pass streaming list truncation**: `(B, l) ↦ l.take B` is computable in time
`O(|encPair encNat (encList encBits) (B, l)| + B * (|encNat B| + 1))` and space
`O(|encNat B| + max_{a ∈ l} |a|)` (hence `O(|encPair| + B * log B)`). -/
theorem computableInO_takeFramedList :
    ComputableInO (fun p : ℕ × List (List Bool) => p.2.take p.1)
      (encPair encNat (encList encBits)) (encList encBits)
      (fun p => (encPair encNat (encList encBits) p).length + p.1 * ((encNat p.1).length + 1))
      (fun p => (encPair encNat (encList encBits) p).length) := by
  have hnextO : ComputableInO (fun p : ℕ × List Bool => p.1 - 1)
      (encPair encNat encBits) encNat
      (fun p => (encNat p.1).length + p.2.length)
      (fun p => (encNat p.1).length + p.2.length) :=
    ((ComputableInDegree.natPred.inO_one).comp (ComputableInO.fst encNat encBits)).mono 4
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
  have hemitO : ComputableInO (fun p : ℕ × List Bool => if p.1 = 0 then [] else [p.2])
      (encPair encNat encBits) (encList encBits)
      (fun p => (encNat p.1).length + p.2.length)
      (fun p => (encNat p.1).length + p.2.length) := by
    have hisZero : ComputableInO (fun p : ℕ × List Bool => decide (p.1 = 0))
        (encPair encNat encBits) encBool
        (fun p => (encNat p.1).length + p.2.length)
        (fun p => (encNat p.1).length + p.2.length) :=
      (ComputableInDegree.natIsZero.inO_one.comp (ComputableInO.fst encNat encBits)).mono 4
        (fun p => by simp only [length_encPair, encBits_apply]; omega)
        (fun p => by simp only [length_encPair, encBits_apply]; omega)
    have hsing : ComputableInO (fun p : ℕ × List Bool => [p.2])
        (encPair encNat encBits) (encList encBits)
        (fun p => (encNat p.1).length + p.2.length)
        (fun p => (encNat p.1).length + p.2.length) :=
      ((ComputableInDegree.of_frame (f := fun a : List Bool => [a]) (encIn := encBits)
          (encMid := encList encBits) fun a => by
            simp [encList_cons, encList_nil]).inO_one.comp
        (ComputableInO.snd encNat encBits)).mono 4
        (fun p => by simp only [length_encPair, encBits_apply]; omega)
        (fun p => by simp only [length_encPair, encBits_apply]; omega)
    have hite := hisZero.ite (ComputableInO.constZero ([] : List (List Bool))) hsing
    refine (hite.mono 4
      (fun p => by split_ifs <;> (try simp only [length_encPair, encBits_apply]) <;> omega)
      (fun p => by split_ifs <;> omega)).of_enc_eq fun p => by
      by_cases h0 : p.1 = 0 <;> simp [h0]
  obtain ⟨cN, ⟨kN, SN, _, tmN, htmN⟩, -⟩ := Internal.NormalForm.inO hnextO
  obtain ⟨cE, ⟨kE, SE, _, tmE, htmE⟩, -⟩ := Internal.NormalForm.inO hemitO
  obtain ⟨cF, ⟨kF, SF, _, tmF, htmF⟩, -⟩ :=
    Internal.NormalForm.inO (ComputableInO.constZero (encIn := encNat) (encMid := encUnit) ())
  let D := cN + cE + 4
  obtain ⟨c, hc⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := fun p : ℕ × List (List Bool) => p.2.take p.1)
    (encIn := encPair encNat (encList encBits)) (encOut := encList encBits)
    (encA := encBits) (encS := encNat) (encE := encList encBits) (encF := encUnit)
    Internal.NativeCompiler.frameValueReader
    (fun a => frame a) (fun a => frame_ne_nil a)
    (fun a rest => Internal.NativeCompiler.read_frameValueReader a rest)
    Prod.fst Prod.snd (fun _ => rfl)
    ⟨kN, SN, inferInstance, tmN, htmN⟩
    ⟨kE, SE, inferInstance, tmE, htmE⟩
    ⟨kF, SF, inferInstance, tmF, htmF⟩
    (fun p => by simp [streamEmit_takeList, encUnit_apply])
    (roundCost := fun p j =>
      D * ((if j < p.1 then (encNat p.1).length else 0) + p.2[j]!.length + 1))
    (sMax := fun p => D * ((encPair encNat (encList encBits) p).length + 1))
    (lMax := fun p => (encPair encNat (encList encBits) p).length)
    (fun p j hj => by
      have hst0 := streamState_sub_one p.1 p.2 j
      have hst1 := streamState_sub_one p.1 p.2 (j + 1)
      have h0 : (encNat (p.1 - min j p.2.length)).length ≤
          if j < p.1 then (encNat p.1).length else 0 := by
        split_ifs with hlt
        · exact length_encNat_mono (Nat.sub_le _ _)
        · have : p.1 - min j p.2.length = 0 := by omega
          rw [this]; rfl
      have h1 : (encNat (p.1 - min (j + 1) p.2.length)).length ≤
          if j < p.1 then (encNat p.1).length else 0 := by
        split_ifs with hlt
        · exact length_encNat_mono (Nat.sub_le _ _)
        · have : p.1 - min (j + 1) p.2.length = 0 := by omega
          rw [this]; rfl
      have hget : p.2[j]! = p.2[j] := by simp [hj]
      rw [hst0, hst1, hget]
      simp only [encBits_apply, D]
      nlinarith)
    (fun p j hj => by
      have hst0 := streamState_sub_one p.1 p.2 j
      have h0 : (encNat (p.1 - min j p.2.length)).length ≤ (encNat p.1).length :=
        length_encNat_mono (Nat.sub_le _ _)
      have ha : p.2[j].length ≤ (encList encBits p.2).length :=
        length_le_encList_of_mem encBits (List.getElem_mem hj)
      rw [hst0]
      simp only [length_encPair, D]
      nlinarith)
    (fun p j _ => by
      rw [streamState_sub_one]
      have h0 : (encNat (p.1 - min j p.2.length)).length ≤ (encNat p.1).length :=
        length_encNat_mono (Nat.sub_le _ _)
      simp only [length_encPair]; omega)
    (fun p j hj => by
      have ha := length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [encBits_apply] at ha
      simp only [length_encPair, encBits_apply]; omega)
  have hsum_elem : ∀ l : List (List Bool),
      ∑ j ∈ Finset.range l.length, (l[j]!.length + 1) ≤ (encList encBits l).length := by
    intro l
    induction l with
    | nil => simp [encList_nil]
    | cons a l ih =>
      rw [List.length_cons, Finset.sum_range_succ', encList_cons, List.length_append, length_frame]
      simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, encBits_apply]
      omega
  have hsum_if : ∀ (B m c : ℕ), ∑ j ∈ Finset.range m, (if j < B then c else 0) ≤ B * c := by
    intro B m c
    calc ∑ j ∈ Finset.range m, (if j < B then c else 0)
        ≤ ∑ j ∈ Finset.range (max m B), (if j < B then c else 0) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left m B))
      _ = ∑ j ∈ Finset.range B, c := by
          rw [← Finset.sum_filter]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
      _ = B * c := by simp [Finset.sum_const, smul_eq_mul]
  rcases hc with ⟨kC, SC, hfinC, tmC, htmC⟩
  refine ComputableInO.of_bounds
    ⟨kC, SC, hfinC, tmC, fun p => (htmC p).computesInTimeAndSpace⟩ (c * (2 * cF + 4 * D + 10) + 1)
    (fun p => ?_) (fun p => ?_) (fun p => ?_)
  · have h1 := hsum_elem p.2
    have h2 := hsum_if p.1 p.2.length (encNat p.1).length
    have hstF : (encNat (streamState p.1 (fun q : ℕ × List Bool => q.1 - 1) p.2
        p.2.length)).length ≤ (encPair encNat (encList encBits) p).length := by
      rw [streamState_sub_one]
      have h0 : (encNat (p.1 - min p.2.length p.2.length)).length ≤ (encNat p.1).length :=
        length_encNat_mono (Nat.sub_le _ _)
      simp only [length_encPair]; omega
    have hsum_le : ∑ j ∈ Finset.range p.2.length,
        D * ((if j < p.1 then (encNat p.1).length else 0) + p.2[j]!.length + 1) ≤
        D * (p.1 * (encNat p.1).length + (encList encBits p.2).length) := by
      rw [← Finset.mul_sum]
      refine Nat.mul_le_mul_left D ?_
      calc ∑ j ∈ Finset.range p.2.length,
            ((if j < p.1 then (encNat p.1).length else 0) + p.2[j]!.length + 1)
          = (∑ j ∈ Finset.range p.2.length, if j < p.1 then (encNat p.1).length else 0) +
            (∑ j ∈ Finset.range p.2.length, (p.2[j]!.length + 1)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by omega
        _ ≤ p.1 * (encNat p.1).length + (encList encBits p.2).length := Nat.add_le_add h2 h1
    have hlist_le : (encList encBits p.2).length ≤ (encPair encNat (encList encBits) p).length := by
      simp
    have hprod_le : p.1 * (encNat p.1).length ≤ p.1 * ((encNat p.1).length + 1) :=
      Nat.mul_le_mul_left p.1 (Nat.le_succ _)
    have hfin : cF * ((encPair encNat (encList encBits) p).length + 1) +
        (encPair encNat (encList encBits) p).length +
        D * (p.1 * (encNat p.1).length + (encList encBits p.2).length) +
        (encPair encNat (encList encBits) p).length + 1 ≤
        (2 * cF + 4 * D + 10) *
          ((encPair encNat (encList encBits) p).length + p.1 * ((encNat p.1).length + 1) + 1) := by
      set E := (encPair encNat (encList encBits) p).length
      set P := p.1 * ((encNat p.1).length + 1)
      nlinarith
    have hcf : cF * ((encNat (streamState p.1 (fun q : ℕ × List Bool => q.1 - 1) p.2
        p.2.length)).length + 1) ≤ cF * ((encPair encNat (encList encBits) p).length + 1) :=
      Nat.mul_le_mul_left cF (Nat.add_le_add_right hstF 1)
    have hinner : cF * ((encNat (streamState p.1 (fun q : ℕ × List Bool => q.1 - 1) p.2
        p.2.length)).length + 1) + (encPair encNat (encList encBits) p).length +
        (∑ j ∈ Finset.range p.2.length,
          D * ((if j < p.1 then (encNat p.1).length else 0) + p.2[j]!.length + 1)) +
        (encPair encNat (encList encBits) p).length + 1 ≤
        (2 * cF + 4 * D + 10) *
          ((encPair encNat (encList encBits) p).length + p.1 * ((encNat p.1).length + 1) + 1) :=
      le_trans (by omega) hfin
    have hmul := Nat.mul_le_mul_left c hinner
    rw [← Nat.mul_assoc] at hmul
    exact hmul.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · set E := (encPair encNat (encList encBits) p).length
    have hfin : cF * (0 + 1) + D * (E + 1) + E + 1 ≤ (2 * cF + 4 * D + 10) * (E + 1) := by
      nlinarith
    have hmul := Nat.mul_le_mul_left c hfin
    rw [← Nat.mul_assoc] at hmul
    exact hmul.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · have htake : (encList encBits (p.2.take p.1)).length ≤ (encList encBits p.2).length :=
      length_encList_take_le encBits p.2 p.1
    have hE : (encList encBits p.2).length ≤ (encPair encNat (encList encBits) p).length := by
      simp
    set E := (encPair encNat (encList encBits) p).length
    have h1 : E ≤ (c * (2 * cF + 4 * D + 10) + 1) * (E + 1) :=
      (Nat.le_succ E).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega

end

end CslibFrontier.Complexity
