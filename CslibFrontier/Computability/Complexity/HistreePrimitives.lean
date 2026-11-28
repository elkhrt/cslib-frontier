/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Complexity.HistreeOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Bitstring Orders, LCP, and Framed-List Disagreement Transducers

This module provides linear-time deterministic multi-tape Turing machine realizations (in
`Turing.MultiTapeTM.ComputableInO`) for the bitstring order, prefix-length, slicing, and
framed-list disagreement primitives used by history-tree range avoidance, all proved under standard
Lean axioms.

## Main definitions

* `CslibFrontier.Complexity.firstDiffIdx`: index of the first differing element between two lists of
  bitstrings.

## Main results

* `CslibFrontier.Complexity.computableInO_lexLT`, `CslibFrontier.Complexity.computableInO_lexLE`,
  `CslibFrontier.Complexity.computableInO_postOrderLT`,
  `CslibFrontier.Complexity.computableInO_lcpLen`:
  linear-time multi-tape realizations of lexicographic, post-order, and LCP operations.
* `CslibFrontier.Complexity.computableInO_bitsIsEmpty`,
  `CslibFrontier.Complexity.computableInO_bitsHeadD`,
  `CslibFrontier.Complexity.computableInO_bitsTail`,
  `CslibFrontier.Complexity.computableInO_replicateBits`,
  `CslibFrontier.Complexity.computableInO_takeBits`,
  `CslibFrontier.Complexity.computableInO_dropBits`,
  `CslibFrontier.Complexity.computableInO_getDBits`: linear-time raw bitstring primitives.
* `CslibFrontier.Complexity.computableInO_firstDiffIdx`: linear-time first differing element index
  on framed lists of bitstrings.

-/

namespace CslibFrontier.Complexity

open Cslib Turing Turing.MultiTapeTM

public section

/-! ### Linear-time bitstring order and LCP zip transducers -/

private def lexLTZipT : ZipTransducer (Fin 3) where
  q₀ := 0
  step q p :=
    if q ≠ 0 then (q, [])
    else match p with
      | (none, none) => (0, [])
      | (none, some _) => (1, [])
      | (some _, none) => (2, [])
      | (some a, some b) => (if a == b then 0 else if b then 1 else 2, [])
  final q := [decide (q = 1)]
  length_step_le q p := by
    split_ifs
    · simp
    · rcases p with ⟨_ | a, _ | b⟩ <;> simp
  length_final_le _ := by simp

private lemma lexLTZipT_run_ne_zero {q : Fin 3} (hq : q ≠ 0) (u v : List Bool) :
    lexLTZipT.run q u v = [decide (q = 1)] := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons b v ihv =>
      rw [ZipTransducer.run_nil_cons]
      have hs : lexLTZipT.step q (none, some b) = (q, []) := by simp [lexLTZipT, hq]
      rw [hs, List.nil_append, ihv]
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      have hs : lexLTZipT.step q (some a, none) = (q, []) := by simp [lexLTZipT, hq]
      rw [hs, List.nil_append, ih []]
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      have hs : lexLTZipT.step q (some a, some b) = (q, []) := by simp [lexLTZipT, hq]
      rw [hs, List.nil_append, ih v]

private lemma lexLTZipT_run_zero (u v : List Bool) :
    lexLTZipT.run 0 u v = [lexLT u v] := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons b v =>
      rw [ZipTransducer.run_nil_cons]
      have hs : lexLTZipT.step 0 (none, some b) = (1, []) := rfl
      rw [hs, List.nil_append, lexLTZipT_run_ne_zero (by decide)]
      simp
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      have hs : lexLTZipT.step 0 (some a, none) = (2, []) := rfl
      rw [hs, List.nil_append, lexLTZipT_run_ne_zero (by decide)]
      simp
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      cases a <;> cases b
      · have hs : lexLTZipT.step 0 (some false, some false) = (0, []) := rfl
        rw [hs, List.nil_append, ih v]; simp
      · have hs : lexLTZipT.step 0 (some false, some true) = (1, []) := rfl
        rw [hs, List.nil_append, lexLTZipT_run_ne_zero (by decide)]; simp
      · have hs : lexLTZipT.step 0 (some true, some false) = (2, []) := rfl
        rw [hs, List.nil_append, lexLTZipT_run_ne_zero (by decide)]; simp
      · have hs : lexLTZipT.step 0 (some true, some true) = (0, []) := rfl
        rw [hs, List.nil_append, ih v]; simp

/-- **Linear-time lexicographic `<`** on bitstrings via a 3-state zip transducer. -/
theorem computableInO_lexLT :
    ComputableInO (fun p : List Bool × List Bool => lexLT p.1 p.2)
      (encPair encBits encBits) encBool
      (fun p => p.1.length + p.2.length) (fun p => p.1.length + p.2.length) := by
  have htm : ComputableInTimeAndSpace (fun p : List Bool × List Bool => lexLT p.1 p.2)
      (encPair encBits encBits) encBool
      (fun p => 3 * (frame p.1 ++ p.2).length + 1) (fun p => p.1.length + 2) :=
    ⟨1, _, inferInstance, lexLTZipT.toTM, fun p => by
      have hrun := lexLTZipT.computesInTimeAndSpace_toTM p.1 p.2
      have hq : lexLTZipT.q₀ = 0 := rfl
      rw [hq, lexLTZipT_run_zero] at hrun
      exact hrun⟩
  refine ComputableInO.of_bounds htm 10
    (fun p => by simp only [List.length_append, length_frame]; omega)
    (fun p => by omega)
    (fun _ => by simp only [encBool_apply, List.length_singleton]; omega)

/-- **Linear-time lexicographic `≤`** on bitstrings. -/
theorem computableInO_lexLE :
    ComputableInO (fun p : List Bool × List Bool => lexLE p.1 p.2)
      (encPair encBits encBits) encBool
      (fun p => p.1.length + p.2.length) (fun p => p.1.length + p.2.length) := by
  have hswap := (ComputableInO.snd encBits encBits).prod (ComputableInO.fst encBits encBits)
  have hlt := computableInO_lexLT.comp hswap
  have hle := ComputableInO.not' hlt
  refine (hle.of_enc_eq fun _ => rfl).mono 12
    (fun p => by simp only [length_encPair, encBits_apply]; omega)
    (fun p => by simp only [length_encPair, encBits_apply]; omega)

private def postOrderLTZipT : ZipTransducer (Fin 3) where
  q₀ := 0
  step q p :=
    if q ≠ 0 then (q, [])
    else match p with
      | (none, none) => (0, [])
      | (none, some _) => (2, [])
      | (some _, none) => (1, [])
      | (some a, some b) => (if a == b then 0 else if b then 1 else 2, [])
  final q := [decide (q = 1)]
  length_step_le q p := by
    split_ifs
    · simp
    · rcases p with ⟨_ | a, _ | b⟩ <;> simp
  length_final_le _ := by simp

private lemma postOrderLTZipT_run_ne_zero {q : Fin 3} (hq : q ≠ 0) (u v : List Bool) :
    postOrderLTZipT.run q u v = [decide (q = 1)] := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons b v ihv =>
      rw [ZipTransducer.run_nil_cons]
      have hs : postOrderLTZipT.step q (none, some b) = (q, []) := by simp [postOrderLTZipT, hq]
      rw [hs, List.nil_append, ihv]
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      have hs : postOrderLTZipT.step q (some a, none) = (q, []) := by simp [postOrderLTZipT, hq]
      rw [hs, List.nil_append, ih []]
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      have hs : postOrderLTZipT.step q (some a, some b) = (q, []) := by simp [postOrderLTZipT, hq]
      rw [hs, List.nil_append, ih v]

private lemma postOrderLTZipT_run_zero (u v : List Bool) :
    postOrderLTZipT.run 0 u v = [postOrderLT u v] := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons b v =>
      rw [ZipTransducer.run_nil_cons]
      have hs : postOrderLTZipT.step 0 (none, some b) = (2, []) := rfl
      rw [hs, List.nil_append, postOrderLTZipT_run_ne_zero (by decide)]
      simp
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      have hs : postOrderLTZipT.step 0 (some a, none) = (1, []) := rfl
      rw [hs, List.nil_append, postOrderLTZipT_run_ne_zero (by decide)]
      simp
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      cases a <;> cases b
      · have hs : postOrderLTZipT.step 0 (some false, some false) = (0, []) := rfl
        rw [hs, List.nil_append, ih v]; simp
      · have hs : postOrderLTZipT.step 0 (some false, some true) = (1, []) := rfl
        rw [hs, List.nil_append, postOrderLTZipT_run_ne_zero (by decide)]; simp
      · have hs : postOrderLTZipT.step 0 (some true, some false) = (2, []) := rfl
        rw [hs, List.nil_append, postOrderLTZipT_run_ne_zero (by decide)]; simp
      · have hs : postOrderLTZipT.step 0 (some true, some true) = (0, []) := rfl
        rw [hs, List.nil_append, ih v]; simp

/-- **Linear-time post-order `<`** on binary tree paths via a 3-state zip transducer. -/
theorem computableInO_postOrderLT :
    ComputableInO (fun p : List Bool × List Bool => postOrderLT p.1 p.2)
      (encPair encBits encBits) encBool
      (fun p => p.1.length + p.2.length) (fun p => p.1.length + p.2.length) := by
  have htm : ComputableInTimeAndSpace (fun p : List Bool × List Bool => postOrderLT p.1 p.2)
      (encPair encBits encBits) encBool
      (fun p => 3 * (frame p.1 ++ p.2).length + 1) (fun p => p.1.length + 2) :=
    ⟨1, _, inferInstance, postOrderLTZipT.toTM, fun p => by
      have hrun := postOrderLTZipT.computesInTimeAndSpace_toTM p.1 p.2
      have hq : postOrderLTZipT.q₀ = 0 := rfl
      rw [hq, postOrderLTZipT_run_zero] at hrun
      exact hrun⟩
  refine ComputableInO.of_bounds htm 10
    (fun p => by simp only [List.length_append, length_frame]; omega)
    (fun p => by omega)
    (fun _ => by simp only [encBool_apply, List.length_singleton]; omega)

private def lcpLenZipT : ZipTransducer Bool where
  q₀ := true
  step q p :=
    if !q then (false, [])
    else match p with
      | (some a, some b) => if a == b then (true, [true]) else (false, [])
      | _ => (false, [])
  final _ := []
  length_step_le q p := by
    cases q
    · simp
    · rcases p with ⟨_ | a, _ | b⟩
      · simp
      · simp
      · simp
      · cases a <;> cases b <;> simp
  length_final_le _ := by simp

private lemma lcpLenZipT_run_false (u v : List Bool) :
    lcpLenZipT.run false u v = [] := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons b v ihv =>
      rw [ZipTransducer.run_nil_cons]
      have hs : lcpLenZipT.step false (none, some b) = (false, []) := rfl
      rw [hs, List.nil_append, ihv]
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      have hs : lcpLenZipT.step false (some a, none) = (false, []) := rfl
      rw [hs, List.nil_append, ih []]
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      have hs : lcpLenZipT.step false (some a, some b) = (false, []) := rfl
      rw [hs, List.nil_append, ih v]

private lemma lcpLenZipT_run_true (u v : List Bool) :
    lcpLenZipT.run true u v = encUnary (lcpLen u v) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons b v =>
      rw [ZipTransducer.run_nil_cons]
      have hs : lcpLenZipT.step true (none, some b) = (false, []) := rfl
      rw [hs, List.nil_append, lcpLenZipT_run_false]; simp [encUnary_apply]
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      have hs : lcpLenZipT.step true (some a, none) = (false, []) := rfl
      rw [hs, List.nil_append, lcpLenZipT_run_false]; simp [encUnary_apply]
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      by_cases hab : a = b
      · subst hab
        have hs : lcpLenZipT.step true (some a, some a) = (true, [true]) := by
          cases a <;> rfl
        rw [hs, List.singleton_append, ih v, lcpLen_cons_cons_self]
        simp [encUnary_apply, List.replicate_succ]
      · have hs : lcpLenZipT.step true (some a, some b) = (false, []) := by
          cases a <;> cases b <;> simp_all [lcpLenZipT]
        rw [hs, List.nil_append, lcpLenZipT_run_false, lcpLen_cons_cons_ne hab]
        simp [encUnary_apply]

/-- **Linear-time longest common prefix length** outputting in unary (`encUnary`). -/
theorem computableInO_lcpLen :
    ComputableInO (fun p : List Bool × List Bool => lcpLen p.1 p.2)
      (encPair encBits encBits) encUnary
      (fun p => p.1.length + p.2.length) (fun p => p.1.length + p.2.length) := by
  have htm : ComputableInTimeAndSpace (fun p : List Bool × List Bool => lcpLen p.1 p.2)
      (encPair encBits encBits) encUnary
      (fun p => 3 * (frame p.1 ++ p.2).length + 1) (fun p => p.1.length + 2) :=
    ⟨1, _, inferInstance, lcpLenZipT.toTM, fun p => by
      have hrun := lcpLenZipT.computesInTimeAndSpace_toTM p.1 p.2
      have hq : lcpLenZipT.q₀ = true := rfl
      rw [hq, lcpLenZipT_run_true] at hrun
      exact hrun⟩
  refine ComputableInO.of_bounds htm 10
    (fun p => by simp only [List.length_append, length_frame]; omega)
    (fun p => by omega)
    (fun p => by
      have hl := lcpLen_le_left p.1 p.2
      simp only [encUnary_apply, List.length_replicate]; omega)

/-! ### Linear-time bitstring primitives (`isEmpty`, `headD`, `tail`, `take`, `drop`) -/

private def bitsIsEmptyT : Transducer Bool Bool where
  q₀ := true
  step _ _ := (false, [])
  final q := [q]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private def bitsHeadDT (d : Bool) : Transducer Bool (Fin 3) where
  q₀ := 0
  step q b := if q = 0 then (if b then 2 else 1, []) else (q, [])
  final q := [if q = 0 then d else decide (q = 2)]
  length_step_le q _ := by split_ifs <;> simp
  length_final_le _ := by simp

private def bitsTailT : Transducer Bool Bool where
  q₀ := false
  step q b := if q then (true, [b]) else (true, [])
  final _ := []
  length_step_le q _ := by cases q <;> simp
  length_final_le _ := by simp

private def replicateBitsT (b : Bool) : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [b])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private def flipHeadT : Transducer Bool Bool where
  q₀ := false
  step q b := if q then (true, [b]) else (true, [!b])
  final _ := []
  length_step_le q _ := by cases q <;> simp
  length_final_le _ := by simp

/-- Testing emptiness of a raw bitstring runs in linear time. -/
theorem computableInO_bitsIsEmpty :
    ComputableInO (fun w : List Bool => w.isEmpty) encBits encBool List.length List.length := by
  have hrun : ∀ w : List Bool, encBool w.isEmpty = bitsIsEmptyT.run true w := by
    intro w
    cases w with
    | nil => rfl
    | cons b w =>
      rw [Transducer.run_cons]
      have hs : bitsIsEmptyT.step true b = (false, []) := rfl
      rw [hs, List.nil_append]
      have hf : ∀ u : List Bool, bitsIsEmptyT.run false u = [false] := by
        intro u
        induction u with
        | nil => rfl
        | cons c u ih => rw [Transducer.run_cons]; exact ih
      rw [hf w]; rfl
  exact ComputableInO.of_bounds (bitsIsEmptyT.computableInTimeAndSpace hrun) 8
    (fun _ => by simp only [encBits_apply]; omega)
    (fun _ => Nat.zero_le _)
    (fun _ => by simp only [encBool_apply, List.length_singleton]; omega)

/-- Reading the head of a raw bitstring with default `d` runs in linear time. -/
theorem computableInO_bitsHeadD (d : Bool) :
    ComputableInO (fun w : List Bool => w.headD d) encBits encBool List.length List.length := by
  have hconst : ∀ (q : Fin 3), q ≠ 0 → ∀ u : List Bool,
      (bitsHeadDT d).run q u = [decide (q = 2)] := by
    intro q hq u
    induction u with
    | nil => rw [Transducer.run_nil]; simp [bitsHeadDT, hq]
    | cons c u ih =>
      rw [Transducer.run_cons]
      have hs : (bitsHeadDT d).step q c = (q, []) := by simp [bitsHeadDT, hq]
      rw [hs, List.nil_append, ih]
  have hrun : ∀ w : List Bool, encBool (w.headD d) = (bitsHeadDT d).run 0 w := by
    intro w
    cases w with
    | nil => rfl
    | cons b w =>
      rw [Transducer.run_cons]
      cases b
      · have hs : (bitsHeadDT d).step 0 false = (1, []) := rfl
        rw [hs, List.nil_append, hconst 1 (by decide) w]; rfl
      · have hs : (bitsHeadDT d).step 0 true = (2, []) := rfl
        rw [hs, List.nil_append, hconst 2 (by decide) w]; rfl
  exact ComputableInO.of_bounds ((bitsHeadDT d).computableInTimeAndSpace hrun) 8
    (fun _ => by simp only [encBits_apply]; omega)
    (fun _ => Nat.zero_le _)
    (fun _ => by simp only [encBool_apply, List.length_singleton]; omega)

/-- Dropping the first bit of a raw bitstring runs in linear time. -/
theorem computableInO_bitsTail :
    ComputableInO (fun w : List Bool => w.tail) encBits encBits List.length List.length := by
  have htrue : ∀ u : List Bool, bitsTailT.run true u = u := by
    intro u
    induction u with
    | nil => rfl
    | cons c u ih =>
      rw [Transducer.run_cons]
      have hs : bitsTailT.step true c = (true, [c]) := rfl
      rw [hs, List.singleton_append, ih]
  have hrun : ∀ w : List Bool, encBits w.tail = bitsTailT.run false w := by
    intro w
    cases w with
    | nil => rfl
    | cons b w =>
      rw [Transducer.run_cons]
      have hs : bitsTailT.step false b = (true, []) := rfl
      rw [hs, List.nil_append, htrue w]; rfl
  exact ComputableInO.of_bounds (bitsTailT.computableInTimeAndSpace hrun) 8
    (fun _ => by simp only [encBits_apply]; omega)
    (fun _ => Nat.zero_le _)
    (fun w => by simp only [encBits_apply, List.length_tail]; omega)

/-- Flipping the head bit of a bitstring (`flipHead`) runs in linear time. -/
theorem computableInO_flipHead :
    ComputableInO flipHead encBits encBits List.length List.length := by
  have htrue : ∀ u : List Bool, flipHeadT.run true u = u := by
    intro u
    induction u with
    | nil => rfl
    | cons c u ih =>
      rw [Transducer.run_cons]
      have hs : flipHeadT.step true c = (true, [c]) := rfl
      rw [hs, List.singleton_append, ih]
  have hrun : ∀ w : List Bool, encBits (flipHead w) = flipHeadT.run false w := by
    intro w
    cases w with
    | nil => rfl
    | cons b w =>
      rw [Transducer.run_cons]
      have hs : flipHeadT.step false b = (true, [!b]) := rfl
      rw [hs, List.singleton_append, htrue w]; rfl
  exact ComputableInO.of_bounds (flipHeadT.computableInTimeAndSpace hrun) 8
    (fun _ => by simp only [encBits_apply]; omega)
    (fun _ => Nat.zero_le _)
    (fun w => by simp only [encBits_apply, length_flipHead]; omega)

/-- Replicating a fixed bit `b` from a unary count runs in linear time. -/
theorem computableInO_replicateBits (b : Bool) :
    ComputableInO (fun k : ℕ => List.replicate k b) encUnary encBits id id := by
  have hrun : ∀ k : ℕ, encBits (List.replicate k b) = (replicateBitsT b).run () (encUnary k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [encBits_apply, encUnary_apply, List.replicate_succ] at ih ⊢
      rw [Transducer.run_cons]
      have hs : (replicateBitsT b).step () true = ((), [b]) := rfl
      rw [hs, List.singleton_append, ih]
  exact ComputableInO.of_bounds ((replicateBitsT b).computableInTimeAndSpace hrun) 8
    (fun k => by simp only [encUnary_apply, List.length_replicate, id_eq]; omega)
    (fun _ => Nat.zero_le _)
    (fun k => by simp only [encBits_apply, List.length_replicate, id_eq]; omega)

private lemma length_encList_bool (w : List Bool) :
    (encList encBool w).length = 3 * w.length := by
  induction w with
  | nil => simp [encList_nil]
  | cons b l ih =>
    rw [encList_cons, List.length_append, length_frame, encBool_apply, List.length_singleton,
      ih, List.length_cons]
    omega

/-- Taking a unary-indexed prefix of a raw bitstring runs in time and space `O(|w| + k)`. -/
theorem computableInO_takeBits :
    ComputableInO (fun p : List Bool × ℕ => p.1.take p.2)
      (encPair encBits encUnary) encBits
      (fun p => p.1.length + p.2) (fun p => p.1.length + p.2) := by
  have hw := ComputableInDegree.bitsToList.inO_one.comp_linear
    (ComputableInO.fst encBits encUnary)
  have hk := ComputableInO.snd encBits encUnary
  have htake := ComputableInO.take' hw hk
  have hbits := ComputableInDegree.listToBits.inO_one.comp_linear htake
  refine hbits.mono 32 (fun p => ?_) (fun p => ?_) <;>
    · simp only [Function.comp_apply, length_encPair, encBits_apply, encUnary_apply,
        List.length_replicate, length_encList_bool]
      omega

/-- Dropping a unary-indexed prefix of a raw bitstring runs in time and space `O(|w| + k)`. -/
theorem computableInO_dropBits :
    ComputableInO (fun p : List Bool × ℕ => p.1.drop p.2)
      (encPair encBits encUnary) encBits
      (fun p => p.1.length + p.2) (fun p => p.1.length + p.2) := by
  have hw := ComputableInDegree.bitsToList.inO_one.comp_linear
    (ComputableInO.fst encBits encUnary)
  have hk := ComputableInO.snd encBits encUnary
  have hdrop := ComputableInO.drop' hw hk
  have hbits := ComputableInDegree.listToBits.inO_one.comp_linear hdrop
  refine hbits.mono 32 (fun p => ?_) (fun p => ?_) <;>
    · simp only [Function.comp_apply, length_encPair, encBits_apply, encUnary_apply,
        List.length_replicate, length_encList_bool]
      omega

private lemma headD_drop_eq_getD_bits (w : List Bool) (k : ℕ) :
    (w.drop k).headD false = w.getD k false := by
  by_cases hk : k < w.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    cases hd : w.drop k with
    | nil => have := congrArg List.length hd; simp at this; omega
    | cons a rest =>
      have h0 : (w.drop k)[0]? = some (w[k]'hk) := by
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hk]
      rw [hd] at h0; simpa using h0
  · rw [List.drop_of_length_le (not_lt.mp hk), List.headD_nil,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hk), Option.getD_none]

/-- Reading the `k`-th bit of a raw bitstring with `k` in unary runs in time `O(|w| + k)`. -/
theorem computableInO_getDBits :
    ComputableInO (fun p : List Bool × ℕ => p.1.getD p.2 false)
      (encPair encBits encUnary) encBool
      (fun p => p.1.length + p.2) (fun p => p.1.length + p.2) := by
  have hhd := (computableInO_bitsHeadD false).comp computableInO_dropBits
  refine (hhd.of_enc_eq fun p => by simp only [Function.comp_apply, headD_drop_eq_getD_bits]).mono 4
    (fun p => by simp only [List.length_drop]; omega)
    (fun p => by simp only [List.length_drop]; omega)

/-! ### Binary encoding length bounds -/

/-- The binary encoding length `(encNat k).length` is at most `k`. -/
theorem length_encNat_le_self (k : ℕ) : (encNat k).length ≤ k := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self

/-- Quadratic binary-length bound `((encNat k).length + 1)^2 ≤ 32 * (k + 1)`. -/
theorem length_encNat_add_one_sq_le (k : ℕ) : ((encNat k).length + 1) ^ 2 ≤ 32 * (k + 1) := by
  have hpow : ∀ n : ℕ, (n + 1) ^ 2 ≤ 16 * 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show 2 ^ (n + 1) = 2 * 2 ^ n from pow_succ' 2 n]
      rcases le_or_gt n 2 with hn | hn
      · interval_cases n <;> norm_num
      · nlinarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [encNat_apply]
  · have hsz : (encNat k).length = k.size := by rw [encNat_apply, Nat.size_eq_bits_len]
    have h1 : 1 ≤ k.size := Nat.size_pos.mpr hk
    have hge : 2 ^ (k.size - 1) ≤ k := Nat.lt_size.mp (by omega)
    have h2 : ((k.size - 1) + 1) ^ 2 ≤ 16 * 2 ^ (k.size - 1) := hpow (k.size - 1)
    have heq : (k.size - 1) + 1 = k.size := by omega
    rw [heq] at h2
    rw [hsz]
    nlinarith

/-! ### Linear-time first differing element index on framed bitstring lists -/

/-- Index of the first differing element between two lists of bitstrings (or `min l₁.length
l₂.length` when one list is a prefix of the other). -/
@[expose] def firstDiffIdx : List (List Bool) → List (List Bool) → ℕ
  | a :: l₁, b :: l₂ => if a = b then firstDiffIdx l₁ l₂ + 1 else 0
  | _, _ => 0

@[simp] theorem firstDiffIdx_nil_left (l₂ : List (List Bool)) : firstDiffIdx [] l₂ = 0 := by
  cases l₂ <;> rfl

@[simp] theorem firstDiffIdx_nil_right (l₁ : List (List Bool)) : firstDiffIdx l₁ [] = 0 := by
  cases l₁ <;> rfl

theorem firstDiffIdx_le_left (l₁ l₂ : List (List Bool)) : firstDiffIdx l₁ l₂ ≤ l₁.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ =>
      simp only [firstDiffIdx, List.length_cons]
      split_ifs
      · exact Nat.succ_le_succ (ih l₂)
      · exact Nat.zero_le _

theorem firstDiffIdx_spec (l₁ l₂ : List (List Bool)) :
    (∀ j, j < firstDiffIdx l₁ l₂ → l₁.getD j [] = l₂.getD j []) ∧
    (firstDiffIdx l₁ l₂ < l₁.length → firstDiffIdx l₁ l₂ < l₂.length →
      l₁.getD (firstDiffIdx l₁ l₂) [] ≠ l₂.getD (firstDiffIdx l₁ l₂) []) := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ =>
      simp only [firstDiffIdx]
      split_ifs with hab
      · subst hab
        rcases ih l₂ with ⟨hpre, hne⟩
        refine ⟨fun j hj => ?_, fun h1 h2 => ?_⟩
        · cases j with
          | zero => rfl
          | succ j =>
            simpa only [List.getD_cons_succ] using hpre j (by omega)
        · simpa only [List.getD_cons_succ] using hne (by simpa using h1) (by simpa using h2)
      · exact ⟨fun j hj => by omega, fun _ _ => by simpa using hab⟩

private def firstDiffListZipT : ZipTransducer (Fin 3) where
  q₀ := 0
  step q p :=
    if q = 0 then
      match p with
      | (some true, some true) => (1, [])
      | (some false, some false) => (0, [true])
      | _ => (2, [])
    else if q = 1 then
      match p with
      | (some a, some b) => if a == b then (0, []) else (2, [])
      | _ => (2, [])
    else (2, [])
  final _ := []
  length_step_le q p := by
    split_ifs
    · rcases p with ⟨_ | a, _ | b⟩
      · simp
      · simp
      · simp
      · cases a <;> cases b <;> simp
    · rcases p with ⟨_ | a, _ | b⟩
      · simp
      · simp
      · simp
      · cases a <;> cases b <;> simp
    · simp
  length_final_le _ := by simp

private lemma firstDiffListZipT_run_two (u v : List Bool) :
    firstDiffListZipT.run 2 u v = [] := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => rw [ZipTransducer.run_nil_nil]; rfl
    | cons b v ihv =>
      rw [ZipTransducer.run_nil_cons]
      have hs : firstDiffListZipT.step 2 (none, some b) = (2, []) := rfl
      rw [hs, List.nil_append, ihv]
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      have hs : firstDiffListZipT.step 2 (some a, none) = (2, []) := rfl
      rw [hs, List.nil_append, ih []]
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      have hs : firstDiffListZipT.step 2 (some a, some b) = (2, []) := rfl
      rw [hs, List.nil_append, ih v]

private lemma firstDiffListZipT_run_frame_eq (a r₁ r₂ : List Bool) :
    firstDiffListZipT.run 0 (frame a ++ r₁) (frame a ++ r₂) =
      true :: firstDiffListZipT.run 0 r₁ r₂ := by
  induction a with
  | nil =>
    rw [frame_nil, List.singleton_append, List.singleton_append, ZipTransducer.run_cons_cons]
    have hs : firstDiffListZipT.step 0 (some false, some false) = (0, [true]) := rfl
    rw [hs, List.singleton_append]
  | cons c a ih =>
    rw [frame_cons, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
      ZipTransducer.run_cons_cons]
    have hs1 : firstDiffListZipT.step 0 (some true, some true) = (1, []) := rfl
    rw [hs1, List.nil_append, ZipTransducer.run_cons_cons]
    have hs2 : firstDiffListZipT.step 1 (some c, some c) = (0, []) := by cases c <;> rfl
    rw [hs2, List.nil_append, ih]

private lemma firstDiffListZipT_run_frame_ne {a b : List Bool} (hne : a ≠ b) (r₁ r₂ : List Bool) :
    firstDiffListZipT.run 0 (frame a ++ r₁) (frame b ++ r₂) = [] := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact absurd rfl hne
    | cons d b =>
      rw [frame_nil, frame_cons, List.singleton_append, List.cons_append, List.cons_append,
        ZipTransducer.run_cons_cons]
      have hs : firstDiffListZipT.step 0 (some false, some true) = (2, []) := rfl
      rw [hs, List.nil_append, firstDiffListZipT_run_two]
  | cons c a ih =>
    cases b with
    | nil =>
      rw [frame_cons, frame_nil, List.cons_append, List.cons_append, List.singleton_append,
        ZipTransducer.run_cons_cons]
      have hs : firstDiffListZipT.step 0 (some true, some false) = (2, []) := rfl
      rw [hs, List.nil_append, firstDiffListZipT_run_two]
    | cons d b =>
      rw [frame_cons, frame_cons, List.cons_append, List.cons_append, List.cons_append,
        List.cons_append, ZipTransducer.run_cons_cons]
      have hs1 : firstDiffListZipT.step 0 (some true, some true) = (1, []) := rfl
      rw [hs1, List.nil_append, ZipTransducer.run_cons_cons]
      by_cases hcd : c = d
      · subst hcd
        have hs2 : firstDiffListZipT.step 1 (some c, some c) = (0, []) := by cases c <;> rfl
        rw [hs2, List.nil_append]
        exact ih (fun h => hne (by simp [h]))
      · have hs2 : firstDiffListZipT.step 1 (some c, some d) = (2, []) := by
          cases c <;> cases d <;> simp_all [firstDiffListZipT]
        rw [hs2, List.nil_append, firstDiffListZipT_run_two]

private lemma firstDiffListZipT_run_lists (l₁ l₂ : List (List Bool)) :
    firstDiffListZipT.run 0 (encList encBits l₁) (encList encBits l₂) =
      encUnary (firstDiffIdx l₁ l₂) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rw [encList_nil, ZipTransducer.run_nil_nil]; rfl
    | cons b l₂ =>
      rw [encList_nil, encList_cons, encBits_apply]
      have hne : frame b ++ encList encBits l₂ ≠ [] := by
        intro h; exact frame_ne_nil b (List.append_eq_nil_iff.mp h).1
      rcases List.exists_cons_of_ne_nil hne with ⟨bit, rest, hEq⟩
      rw [hEq, ZipTransducer.run_nil_cons]
      have hs : firstDiffListZipT.step 0 (none, some bit) = (2, []) := by cases bit <;> rfl
      rw [hs, List.nil_append, firstDiffListZipT_run_two]
      rfl
  | cons a l₁ ih =>
    cases l₂ with
    | nil =>
      rw [encList_cons, encList_nil, encBits_apply]
      have hne : frame a ++ encList encBits l₁ ≠ [] := by
        intro h; exact frame_ne_nil a (List.append_eq_nil_iff.mp h).1
      rcases List.exists_cons_of_ne_nil hne with ⟨bit, rest, hEq⟩
      rw [hEq, ZipTransducer.run_cons_nil]
      have hs : firstDiffListZipT.step 0 (some bit, none) = (2, []) := by cases bit <;> rfl
      rw [hs, List.nil_append, firstDiffListZipT_run_two]
      rfl
    | cons b l₂ =>
      rw [encList_cons, encList_cons, encBits_apply, encBits_apply]
      by_cases hab : a = b
      · subst hab
        rw [firstDiffListZipT_run_frame_eq, ih l₂, firstDiffIdx]
        simp [encUnary_apply, List.replicate_succ]
      · rw [firstDiffListZipT_run_frame_ne hab, firstDiffIdx]
        simp [hab, encUnary_apply]

private lemma list_length_le_encList_bits (l : List (List Bool)) :
    l.length ≤ (encList encBits l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a l ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    omega

/-- **Linear-time first differing element index** on framed lists of bitstrings. -/
theorem computableInO_firstDiffIdx :
    ComputableInO (fun p : List (List Bool) × List (List Bool) => firstDiffIdx p.1 p.2)
      (encPair (encList encBits) (encList encBits)) encUnary
      (fun p => (encList encBits p.1).length + (encList encBits p.2).length)
      (fun p => (encList encBits p.1).length + (encList encBits p.2).length) := by
  have htm : ComputableInTimeAndSpace
      (fun p : List (List Bool) × List (List Bool) => firstDiffIdx p.1 p.2)
      (encPair (encList encBits) (encList encBits)) encUnary
      (fun p => 3 * (frame (encList encBits p.1) ++ encList encBits p.2).length + 1)
      (fun p => (encList encBits p.1).length + 2) :=
    ⟨1, _, inferInstance, firstDiffListZipT.toTM, fun p => by
      have hrun := firstDiffListZipT.computesInTimeAndSpace_toTM
        (encList encBits p.1) (encList encBits p.2)
      have hq : firstDiffListZipT.q₀ = 0 := rfl
      rw [hq, firstDiffListZipT_run_lists] at hrun
      exact hrun⟩
  refine ComputableInO.of_bounds htm 10
    (fun p => by simp only [List.length_append, length_frame]; omega)
    (fun p => by omega)
    (fun p => by
      have h1 := firstDiffIdx_le_left p.1 p.2
      have h2 := list_length_le_encList_bits p.1
      simp only [encUnary_apply, List.length_replicate]; omega)

end

end CslibFrontier.Complexity
