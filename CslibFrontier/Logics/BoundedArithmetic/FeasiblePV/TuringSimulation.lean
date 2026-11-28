/-
Copyright (c) 2026 Lean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.FeasiblePV.Cobham
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Tape Turing Machine Simulation in Cobham's Algebra

This module proves the converse half of Cobham's characterization of polynomial-time functions:
every function `f : (Fin k → ℕ) → ℕ` that is computable in polynomial time on a deterministic
multi-tape Turing machine (`Turing.MultiTapeTM.ComputableInPolyTime f (encPi encNat) encNat`)
belongs to Cobham's function algebra (`Cslib.Logic.BoundedArithmetic.Cobham`).

The simulation encodes a deterministic `m`-tape binary Turing machine configuration into a fixed
tuple of natural numbers packed via nested `interleave`:
* control state `Option State` encoded via `0` (halted) and `1 + idx q`,
* the read-only input tape stored as a base-4 left stack, current cell, and right stack whose
  empty-stack boundaries reproduce `Turing.moveInputPos` on `Fin (input.length + 2)`,
* each of the `m` work tapes stored as a base-4 left stack, current cell, and right stack,
* the write-only output tape stored as a reversed base-4 stack decoded back to `ℕ` at halting.

Polynomial step budgets `c * (|encPi encNat x| + 1) ^ d` are realized as bit-lengths of iterated
`smash` clocks, and each machine step is dispatched by finite case analysis over the finite state
and head-symbol alphabet.

## Main results

* `Cslib.Logic.BoundedArithmetic.Cobham.of_computableInPolyTime`: every polynomial-time computable
  function on `Fin k → ℕ` belongs to Cobham's algebra.
* `Cslib.Logic.BoundedArithmetic.cobham_iff_computableInPolyTime`: Cobham's theorem characterizing
  polynomial-time computable functions on tuples of binary natural numbers.
-/

@[expose] public section

namespace Cslib.Logic.BoundedArithmetic

open Turing Turing.MultiTapeTM

/-! ### Finite-vector packing and finite dispatch in Cobham's algebra -/

/-- Pack a fixed-length vector of natural numbers into one natural number via right-nested
bit-interleaving. -/
def packVec : {r : ℕ} → (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => interleave (v 0) (packVec (Fin.tail v))

/-- Extract coordinate `i` from a vector packed by `packVec`. -/
def unpackVec : {r : ℕ} → ℕ → Fin r → ℕ
  | 0, _, i => i.elim0
  | _ + 1, c, i => Fin.cases (unpairLeft c) (fun j => unpackVec (unpairRight c) j) i

@[simp] theorem unpackVec_packVec {r : ℕ} (v : Fin r → ℕ) (i : Fin r) :
    unpackVec (packVec v) i = v i := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [packVec, unpackVec]
    · simp only [packVec, unpackVec, Fin.cases_succ, unpairRight_interleave]
      exact ih (Fin.tail v) j

/-- Monotone upper bound for `packVec` when every coordinate is at most `M`. -/
def packBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, M => interleaveBound M (packBound r M)

theorem packBound_mono {r M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : packBound r M₁ ≤ packBound r M₂ := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact interleaveBound_mono h ih

theorem packVec_le_packBound {r M : ℕ} {v : Fin r → ℕ} (hv : ∀ i, v i ≤ M) :
    packVec v ≤ packBound r M := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    exact (interleave_le_bound _ _).trans
      (interleaveBound_mono (hv 0) (ih fun j => hv j.succ))

theorem Cobham.packVec_mem {r k : ℕ} {fs : Fin r → (Fin k → ℕ) → ℕ}
    (hfs : ∀ i, Cobham (fs i)) :
    Cobham (fun x => packVec (fun i => fs i x)) := by
  induction r with
  | zero => exact Cobham.zero
  | succ r ih =>
    have htail : Cobham (fun x => packVec (fun j : Fin r => fs j.succ x)) :=
      ih (fun j => hfs j.succ)
    exact (Cobham.interleave' (hfs 0) htail).of_eq fun _ => rfl

theorem Cobham.unpackVec_mem {r k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) (i : Fin r) :
    Cobham (fun x => unpackVec (f x) i) := by
  induction r generalizing f with
  | zero => exact i.elim0
  | succ r ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (Cobham.unpairLeft' hf).of_eq fun _ => rfl
    · exact (ih (Cobham.unpairRight' hf) j).of_eq fun _ => rfl

theorem Cobham.packBound_mem {r k : ℕ} {M : (Fin k → ℕ) → ℕ} (hM : Cobham M) :
    Cobham (fun x => packBound r (M x)) := by
  induction r with
  | zero => exact Cobham.zero
  | succ r ih =>
    have hsm := Cobham.smash' (Cobham.s1' hM) (Cobham.s1' ih)
    exact (Cobham.mul' hsm hsm).of_eq fun _ => rfl

/-- Finite case dispatch in Cobham's algebra: selects `branch ⟨idx x, _⟩ x` when `idx x < n`
and `fallback x` otherwise. -/
theorem Cobham.finDispatch {n k : ℕ} {idx fallback : (Fin k → ℕ) → ℕ}
    {branch : Fin n → (Fin k → ℕ) → ℕ}
    (hidx : Cobham idx) (hfall : Cobham fallback) (hbr : ∀ i, Cobham (branch i)) :
    Cobham (fun x => if h : idx x < n then branch ⟨idx x, h⟩ x else fallback x) := by
  induction n with
  | zero =>
    exact hfall.of_eq fun x => by simp
  | succ n ih =>
    have hprev := ih (branch := fun i : Fin n => branch i.castSucc) (fun i => hbr i.castSucc)
    have hite := Cobham.iteEq hidx (Cobham.const n) (hbr (Fin.last n)) hprev
    refine hite.of_eq fun x => ?_
    by_cases heq : idx x = n
    · have hlt : n < n + 1 := Nat.lt_succ_self n
      simp only [heq, ↓reduceIte, hlt, ↓reduceDIte]
      rfl
    · simp only [heq, ↓reduceIte]
      by_cases hlt : idx x < n
      · have hlt' : idx x < n + 1 := by omega
        rw [dite_eq_left hlt, dite_eq_left hlt']
        rfl
      · have hlt' : ¬ idx x < n + 1 := by omega
        rw [dite_eq_right hlt, dite_eq_right hlt']

/-! ### Polynomial clocks via iterated `smash` -/

/-- Iterated smash `smashPow d u` has bit-length at least `u.size ^ d`. -/
def smashPow : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, u => smash u (smashPow d u)

theorem size_smashPow_ge (d u : ℕ) : u.size ^ d ≤ (smashPow d u).size := by
  induction d with
  | zero => simp [smashPow]
  | succ d ih =>
    rw [smashPow, size_smash, Nat.pow_succ']
    have hmul := Nat.mul_le_mul_left u.size ih
    omega

theorem Cobham.smashPow_mem {k : ℕ} (d : ℕ) {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) :
    Cobham (fun x => smashPow d (f x)) := by
  induction d with
  | zero => exact Cobham.const 1
  | succ d ih => exact Cobham.smash' hf ih

private lemma length_encList_nat (l : List ℕ) :
    (encList encNat l).length = (l.map fun n => 2 * n.size + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, encNat_apply, Nat.size_eq_bits_len,
      List.map_cons, List.sum_cons, ih]

private lemma sum_map_ofFn_le {k : ℕ} (x : Fin k → ℕ) :
    (encPi encNat x).length = ∑ i : Fin k, (2 * (x i).size + 1) := by
  rw [encPi_apply, length_encList_nat, List.map_ofFn, List.sum_ofFn]
  exact Fintype.sum_equiv (Fintype.equivFin (Fin k)).symm _ _ (fun _ => rfl)

/-- Base clock whose bit-length exceeds `(encPi encNat x).length`. -/
def inputClockBase : {k : ℕ} → (Fin k → ℕ) → ℕ
  | 0, _ => 1
  | _ + 1, x =>
    let tail := inputClockBase (Fin.tail x)
    let u := (2 * x 0 + 1) * 2 ^ (x 0).size
    (2 * tail + 1) * 2 ^ u.size

private lemma size_mul_two_pow_of_pos {a : ℕ} (ha : 0 < a) (n : ℕ) :
    (a * 2 ^ n).size = a.size + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2,
      size_two_mul_of_pos (Nat.mul_pos ha (Nat.two_pow_pos _)), ih]
    omega

theorem size_inputClockBase_ge {k : ℕ} (x : Fin k → ℕ) :
    (encPi encNat x).length + 1 ≤ (inputClockBase x).size := by
  rw [sum_map_ofFn_le]
  induction k with
  | zero => simp [inputClockBase]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    dsimp [inputClockBase]
    rw [size_mul_two_pow_of_pos (by omega), size_two_mul_add_one,
      size_mul_two_pow_of_pos (by omega), size_two_mul_add_one]
    have htail : (∑ i : Fin k, (2 * (x i.succ).size + 1)) + 1 ≤
        (inputClockBase (Fin.tail x)).size := ih (Fin.tail x)
    omega

theorem Cobham.inputClockBase_mem {k : ℕ} : Cobham (inputClockBase (k := k)) := by
  induction k with
  | zero => exact Cobham.const 1
  | succ k ih =>
    have htail : Cobham (fun x : Fin (k + 1) → ℕ => inputClockBase (Fin.tail x)) :=
      Cobham.reindex ih Fin.succ
    have hu : Cobham (fun x : Fin (k + 1) → ℕ => (2 * x 0 + 1) * 2 ^ (x 0).size) :=
      Cobham.shiftLeftLen' (Cobham.s1' (Cobham.proj 0)) (Cobham.proj 0)
    exact Cobham.shiftLeftLen' (Cobham.s1' htail) hu

/-- Polynomial clock `polyClock c d x` has bit-length at least
`c * ((encPi encNat x).length + 1) ^ d` and belongs to Cobham's algebra. -/
def polyClock {k : ℕ} (c d : ℕ) (x : Fin k → ℕ) : ℕ :=
  smash (2 ^ c) (smashPow d (inputClockBase x))

theorem size_polyClock_ge {k : ℕ} (c d : ℕ) (x : Fin k → ℕ) :
    c * ((encPi encNat x).length + 1) ^ d ≤ (polyClock c d x).size := by
  rw [polyClock, size_smash, size_two_pow]
  have h1 : ((encPi encNat x).length + 1) ^ d ≤ (inputClockBase x).size ^ d :=
    Nat.pow_le_pow_left (size_inputClockBase_ge x) d
  have h2 := h1.trans (size_smashPow_ge d (inputClockBase x))
  have h3 := Nat.mul_le_mul (show c ≤ c + 1 by omega) h2
  omega

theorem Cobham.polyClock_mem {k : ℕ} (c d : ℕ) : Cobham (polyClock (k := k) c d) :=
  Cobham.smash' (Cobham.const (2 ^ c)) (Cobham.smashPow_mem d Cobham.inputClockBase_mem)

/-! ### Base-4 stack encoding of binary Turing machine tapes -/

/-- Encode `Option Bool` as a non-zero base-4 digit: `none ↦ 1`, `some false ↦ 2`,
`some true ↦ 3`. -/
def encOptBool : Option Bool → ℕ
  | none => 1
  | some false => 2
  | some true => 3

/-- Decode a base-4 digit back to `Option Bool` (`0` and `1` both decode as blank `none`). -/
def decOptBool : ℕ → Option Bool
  | 2 => some false
  | 3 => some true
  | _ => none

@[simp] theorem decOptBool_encOptBool (s : Option Bool) : decOptBool (encOptBool s) = s := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

theorem encOptBool_pos (s : Option Bool) : 0 < encOptBool s := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

theorem encOptBool_lt_four (s : Option Bool) : encOptBool s < 4 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

/-- Encode a stack `List (Option Bool)` in base 4 with the head at the least significant digit. -/
def encStack : List (Option Bool) → ℕ
  | [] => 0
  | s :: l => 4 * encStack l + encOptBool s

theorem encStack_cons_ne_zero (s : Option Bool) (l : List (Option Bool)) :
    encStack (s :: l) ≠ 0 := by
  have := encOptBool_pos s
  simp [encStack]
  omega

theorem encStack_cons_mod_four (s : Option Bool) (l : List (Option Bool)) :
    encStack (s :: l) % 4 = encOptBool s := by
  have := encOptBool_lt_four s
  simp [encStack]
  omega

theorem encStack_cons_div_four (s : Option Bool) (l : List (Option Bool)) :
    encStack (s :: l) / 4 = encStack l := by
  have := encOptBool_lt_four s
  simp [encStack]
  omega

theorem encStack_lt_four_pow (l : List (Option Bool)) : encStack l < 4 ^ l.length := by
  induction l with
  | nil => simp [encStack]
  | cons s l ih =>
    simp only [encStack, List.length_cons, Nat.pow_succ]
    have := encOptBool_lt_four s
    omega

/-- Read depth `n` from a base-4 stack code (returning `none` past the bottom). -/
def stackRead (code : ℕ) : ℕ → Option Bool
  | 0 => decOptBool (code % 4)
  | n + 1 => stackRead (code / 4) n

private lemma stackRead_zero_code (n : ℕ) : stackRead 0 n = none := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [stackRead] using ih

private lemma stackRead_push (code d : ℕ) (hd : d < 4) :
    stackRead (4 * code + d) 0 = decOptBool d ∧
      ∀ n, stackRead (4 * code + d) (n + 1) = stackRead code n := by
  constructor
  · simp [stackRead, show (4 * code + d) % 4 = d by omega]
  · intro n
    simp [stackRead, show (4 * code + d) / 4 = code by omega]

/-- Read an integer displacement from a numeric work tape `(wL, wH, wR)`. -/
def workTapeRead (wL wH wR : ℕ) : ℤ → Option Bool
  | .ofNat 0 => decOptBool wH
  | .ofNat (n + 1) => stackRead wR n
  | .negSucc n => stackRead wL n

/-- Apply a work-tape write-and-move action to `(wL, wH, wR)`. -/
def workTapeStep (act : Option (Option Bool) × SignType) (wL wH wR : ℕ) : ℕ × ℕ × ℕ :=
  let h' := match act.1 with
    | none => wH
    | some s => encOptBool s
  match act.2 with
  | .zero => (wL, h', wR)
  | .neg => (wL / 4, if wL = 0 then 1 else wL % 4, 4 * wR + h')
  | .pos => (4 * wL + h', if wR = 0 then 1 else wR % 4, wR / 4)

private lemma workTapeStep_sound {wL wH wR : ℕ} (hwH : wH < 4)
    {tape : ℤ → Option Bool} {pos : ℤ}
    (hrep : ∀ d : ℤ, workTapeRead wL wH wR d = tape (pos + d))
    (act : Option (Option Bool) × SignType) :
    let res := workTapeStep act wL wH wR
    res.2.1 < 4 ∧
      ∀ d : ℤ, workTapeRead res.1 res.2.1 res.2.2 d =
        (match act.1 with
          | none => tape
          | some s => Function.update tape pos s) (pos + act.2 + d) := by
  rcases act with ⟨wr, mv⟩
  let h' := match wr with | none => wH | some s => encOptBool s
  have hh' : h' < 4 := by
    cases wr with
    | none => exact hwH
    | some s => exact encOptBool_lt_four s
  let tape' : ℤ → Option Bool := match wr with
    | none => tape
    | some s => Function.update tape pos s
  have hrep' : ∀ d : ℤ, workTapeRead wL h' wR d = tape' (pos + d) := by
    intro d
    cases wr with
    | none => exact hrep d
    | some s =>
      cases d with
      | ofNat n =>
        cases n with
        | zero =>
          simp [workTapeRead, h', tape']
        | succ n =>
          have hne : pos + Int.ofNat (n + 1) ≠ pos := by
            change pos + ((n + 1 : ℕ) : ℤ) ≠ pos; omega
          dsimp only [workTapeRead, tape']
          rw [Function.update_of_ne hne]
          exact hrep (Int.ofNat (n + 1))
      | negSucc n =>
        have hne : pos + Int.negSucc n ≠ pos := by
          intro h
          have : Int.negSucc n = 0 := by omega
          exact Int.negSucc_ne_zero n this
        simpa [workTapeRead, tape', Function.update_of_ne hne] using hrep (Int.negSucc n)
  cases mv with
  | zero =>
    refine ⟨hh', fun d => ?_⟩
    simpa [workTapeStep, h', tape', SignType.cast] using hrep' d
  | neg =>
    refine ⟨by dsimp [workTapeStep]; split_ifs <;> omega, fun d => ?_⟩
    have hshift : pos + (SignType.neg : SignType) + d = pos + (d - 1) := by
      simp [SignType.cast]; omega
    have hstep_r : (match wr with
        | none => tape
        | some s => Function.update tape pos s) (pos + (SignType.neg : SignType) + d) =
        workTapeRead wL h' wR (d - 1) := by
      rw [hshift]
      exact (hrep' (d - 1)).symm
    rw [hstep_r]
    dsimp [workTapeStep]
    cases d with
    | ofNat n =>
      cases n with
      | zero =>
        change decOptBool (if wL = 0 then 1 else wL % 4) = stackRead wL 0
        split_ifs with hz
        · subst hz; rfl
        · rfl
      | succ n =>
        cases n with
        | zero =>
          change stackRead (4 * wR + h') 0 = decOptBool h'
          exact (stackRead_push wR h' hh').1
        | succ n =>
          rw [show Int.ofNat (n + 1 + 1) - 1 = Int.ofNat (n + 1) by
            change ((n + 1 + 1 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ); omega]
          change stackRead (4 * wR + h') (n + 1) = stackRead wR n
          exact (stackRead_push wR h' hh').2 n
    | negSucc n =>
      change stackRead (wL / 4) n = workTapeRead wL h' wR (Int.negSucc n - 1)
      have hneg : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
      rw [hneg]
      rfl
  | pos =>
    refine ⟨by dsimp [workTapeStep]; split_ifs <;> omega, fun d => ?_⟩
    have hshift : pos + (SignType.pos : SignType) + d = pos + (d + 1) := by
      simp [SignType.cast]; omega
    have hstep_r : (match wr with
        | none => tape
        | some s => Function.update tape pos s) (pos + (SignType.pos : SignType) + d) =
        workTapeRead wL h' wR (d + 1) := by
      rw [hshift]
      exact (hrep' (d + 1)).symm
    rw [hstep_r]
    dsimp [workTapeStep]
    cases d with
    | ofNat n =>
      cases n with
      | zero =>
        change decOptBool (if wR = 0 then 1 else wR % 4) = stackRead wR 0
        split_ifs with hz
        · subst hz; rfl
        · rfl
      | succ n =>
        change stackRead (wR / 4) n = workTapeRead wL h' wR (Int.ofNat (n + 1) + 1)
        rfl
    | negSucc n =>
      cases n with
      | zero =>
        change stackRead (4 * wL + h') 0 = workTapeRead wL h' wR (Int.negSucc 0 + 1)
        exact (stackRead_push wL h' hh').1
      | succ n =>
        change stackRead (4 * wL + h') (n + 1) = workTapeRead wL h' wR (Int.negSucc (n + 1) + 1)
        have hneg : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
        rw [hneg]
        exact (stackRead_push wL h' hh').2 n

private lemma workTapeStep_bound {wL wH wR t : ℕ} (hwL : wL < 4 ^ t) (hwH : wH < 4)
    (hwR : wR < 4 ^ t) (act : Option (Option Bool) × SignType) :
    let res := workTapeStep act wL wH wR
    res.1 < 4 ^ (t + 1) ∧ res.2.1 < 4 ∧ res.2.2 < 4 ^ (t + 1) := by
  rcases act with ⟨wr, mv⟩
  have hh' : (match wr with | none => wH | some s => encOptBool s) < 4 := by
    cases wr with
    | none => exact hwH
    | some s => exact encOptBool_lt_four s
  have hpow : 4 ^ (t + 1) = 4 * 4 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
  have hlt_step : 4 ^ t ≤ 4 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  cases mv with
  | zero =>
    dsimp [workTapeStep]
    exact ⟨hwL.trans_le hlt_step, hh', hwR.trans_le hlt_step⟩
  | neg =>
    dsimp [workTapeStep]
    refine ⟨(Nat.div_le_self _ _).trans_lt (hwL.trans_le hlt_step),
      by split_ifs <;> omega, by omega⟩
  | pos =>
    dsimp [workTapeStep]
    refine ⟨by omega, by split_ifs <;> omega,
      (Nat.div_le_self _ _).trans_lt (hwR.trans_le hlt_step)⟩

/-! ### Read-only input tape representation and encoding of `encPi encNat` -/

/-- Full cell list of an input tape including both blank boundary cells
(length `input.length + 2`). -/
def fullInputCells (input : List Bool) : List (Option Bool) :=
  none :: input.map some ++ [none]

private lemma length_fullInputCells (input : List Bool) :
    (fullInputCells input).length = input.length + 2 := by
  simp [fullInputCells]

private lemma getElem_fullInputCells_eq_inputSymbol {m : ℕ} {State : Type*}
    {input : List Bool} (cfg : Cfg m Bool State input) :
    (fullInputCells input)[cfg.inputPos.val]'(by
      rw [length_fullInputCells]; exact cfg.inputPos.isLt) = cfg.inputSymbol := by
  by_cases h0 : cfg.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (Or.inl h0)]
    simp [fullInputCells, h0]
  · by_cases h1 : cfg.inputPos.val = input.length + 1
    · rw [inputSymbol_eq_none_of_boundary (Or.inr h1)]
      have hlen : (none :: input.map some).length = input.length + 1 := by simp
      simp [fullInputCells, h1]
    · have hlt : cfg.inputPos.val - 1 < input.length := by have := cfg.inputPos.isLt; omega
      have hpos : cfg.inputPos.val = 1 + (cfg.inputPos.val - 1) := by omega
      rw [inputSymbolInner (cfg.inputPos.val - 1) hpos hlt]
      have hlt' : cfg.inputPos.val < (none :: input.map some).length := by simp; omega
      unfold fullInputCells
      rw [List.getElem_append_left hlt']
      set p := cfg.inputPos.val - 1
      have hp : cfg.inputPos.val = p + 1 := by omega
      simp only [hp, List.getElem_cons_succ, List.getElem_map, Nat.add_sub_cancel]

/-- Move the read-only input tape represented as `(inL, inH, inR)` with empty-stack boundary
clamping matching `Turing.moveInputPos`. -/
def inputTapeStep (mv : SignType) (inL inH inR : ℕ) : ℕ × ℕ × ℕ :=
  match mv with
  | .zero => (inL, inH, inR)
  | .neg => if inL = 0 then (inL, inH, inR) else (inL / 4, inL % 4, 4 * inR + inH)
  | .pos => if inR = 0 then (inL, inH, inR) else (4 * inL + inH, inR % 4, inR / 4)

/-- Representation invariant for `(inL, inH, inR)` relative to `(input, pos)`. -/
def InputTapeRep (input : List Bool) (pos : Fin (input.length + 2)) (inL inH inR : ℕ) : Prop :=
  inL = encStack ((fullInputCells input).take pos.val).reverse ∧
  inH = encOptBool ((fullInputCells input)[pos.val]'(by
    rw [length_fullInputCells]; exact pos.isLt)) ∧
  inR = encStack ((fullInputCells input).drop (pos.val + 1))

private lemma inputTapeRep_init (input : List Bool) :
    let raw := encStack (input.map some ++ [none])
    InputTapeRep input 1 1 (raw % 4) (raw / 4) := by
  have hraw : input.map some ++ [none] =
      (fullInputCells input)[1]'(by rw [length_fullInputCells]; omega) ::
        (fullInputCells input).drop 2 := by
    cases input with
    | nil => rfl
    | cons b bs => rfl
  refine ⟨rfl, ?_, ?_⟩
  · rw [hraw, encStack_cons_mod_four]
    rfl
  · rw [hraw, encStack_cons_div_four]
    rfl

private lemma inputTapeRep_step {input : List Bool} {pos : Fin (input.length + 2)}
    {inL inH inR : ℕ} (hrep : InputTapeRep input pos inL inH inR) (mv : SignType) :
    let res := inputTapeStep mv inL inH inR
    InputTapeRep input (moveInputPos pos mv) res.1 res.2.1 res.2.2 := by
  rcases hrep with ⟨hL, hH, hR⟩
  set cells := fullInputCells input
  have hclen : cells.length = input.length + 2 := length_fullInputCells input
  cases mv with
  | zero =>
    simpa [inputTapeStep, InputTapeRep, cells] using And.intro hL (And.intro hH hR)
  | neg =>
    by_cases h0 : pos = 0
    · subst h0
      have hL0 : inL = 0 := by simp [hL, encStack]
      have hmv : moveInputPos (0 : Fin (input.length + 2)) SignType.neg = 0 :=
        moveInputPos_leftBoundary
      simp only [inputTapeStep, hL0, ↓reduceIte, hmv]
      exact ⟨by simpa [hL0] using hL, hH, hR⟩
    · have hp_pos : 0 < pos.val := Nat.pos_of_ne_zero fun hz => h0 (Fin.ext hz)
      have htake : (cells.take pos.val).reverse =
          cells[pos.val - 1]'(by omega) :: (cells.take (pos.val - 1)).reverse := by
        have h1 : cells.take pos.val =
            cells.take (pos.val - 1) ++ [cells[pos.val - 1]'(by omega)] := by
          conv_lhs => rw [show pos.val = (pos.val - 1) + 1 by omega]
          exact List.take_succ_eq_append_getElem (by omega)
        rw [h1, List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hLne : inL ≠ 0 := by
        rw [hL, htake]
        exact encStack_cons_ne_zero _ _
      have hdrop : cells.drop pos.val = cells[pos.val]'(by omega) :: cells.drop (pos.val + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [moveInputPos_neg_of_ne_left pos h0]
      simp only [inputTapeStep, hLne, ↓reduceIte, InputTapeRep]
      refine ⟨?_, ?_, ?_⟩
      · rw [hL, htake, encStack_cons_div_four]
      · rw [hL, htake, encStack_cons_mod_four]
      · have hsub : pos.val - 1 + 1 = pos.val := by omega
        rw [hsub, hdrop, encStack, hR, hH]
  | pos =>
    by_cases h1 : pos.val = input.length + 1
    · have hpos_eq : pos = ⟨input.length + 1, by omega⟩ := Fin.ext h1
      have hR0 : inR = 0 := by
        rw [hR, List.drop_eq_nil_of_le (by omega)]
        rfl
      have hmv : moveInputPos pos SignType.pos = pos := by
        rw [hpos_eq]
        exact moveInputPos_rightBoundary
      simp only [inputTapeStep, hR0, ↓reduceIte, hmv]
      exact ⟨hL, hH, by simpa [hR0] using hR⟩
    · have hp_lt : pos.val + 1 < cells.length := by have := pos.isLt; omega
      have hdrop : cells.drop (pos.val + 1) =
          cells[pos.val + 1]'hp_lt :: cells.drop (pos.val + 2) :=
        List.drop_eq_getElem_cons hp_lt
      have hRne : inR ≠ 0 := by
        rw [hR, hdrop]
        exact encStack_cons_ne_zero _ _
      have htake : (cells.take (pos.val + 1)).reverse =
          cells[pos.val]'(by omega) :: (cells.take pos.val).reverse := by
        rw [List.take_succ_eq_append_getElem (by omega), List.reverse_append,
          List.reverse_singleton, List.singleton_append]
      rw [moveInputPos_pos_of_ne_right pos h1]
      simp only [inputTapeStep, hRne, ↓reduceIte, InputTapeRep]
      refine ⟨?_, ?_, ?_⟩
      · rw [htake, encStack, hL, hH]
      · rw [hR, hdrop, encStack_cons_mod_four]
      · rw [hR, hdrop, encStack_cons_div_four]

private lemma inputTapeRep_bounds {input : List Bool} {pos : Fin (input.length + 2)}
    {inL inH inR : ℕ} (hrep : InputTapeRep input pos inL inH inR) :
    inL < 4 ^ (input.length + 2) ∧ inH < 4 ∧ inR < 4 ^ (input.length + 2) := by
  rcases hrep with ⟨hL, hH, hR⟩
  have hclen := length_fullInputCells input
  refine ⟨?_, ?_, ?_⟩
  · rw [hL]
    exact (encStack_lt_four_pow _).trans_le (Nat.pow_le_pow_right (by omega)
      (by simp only [List.length_reverse, List.length_take, hclen]; exact Nat.min_le_right _ _))
  · rw [hH]; exact encOptBool_lt_four _
  · rw [hR]
    exact (encStack_lt_four_pow _).trans_le (Nat.pow_le_pow_right (by omega)
      (by simp only [List.length_drop, hclen]; omega))

/-- Push the framed binary digits of `n` onto an existing base-4 stack `tail`. -/
def pushFramedNat (n tail : ℕ) : ℕ :=
  lrnRec (k := 1)
    (g := fun t => 4 * t 0 + 2)
    (h0 := fun w => 16 * w 1 + 11)
    (h1 := fun w => 16 * w 1 + 15)
    n ![tail]

private lemma pushFramedNat_eq (n : ℕ) (tail : List (Option Bool)) :
    pushFramedNat n (encStack tail) = encStack ((frame n.bits).map some ++ tail) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · cases q with
      | zero =>
        simp [pushFramedNat, frame, encStack, encOptBool]
      | succ q =>
        have hpos : 0 < q + 1 := by omega
        have hbits : (2 * (q + 1)).bits = false :: (q + 1).bits := Nat.bit0_bits _ (by omega)
        rw [pushFramedNat, lrnRec_two_mul _ _ _ hpos, hbits]
        change 16 * pushFramedNat (q + 1) (encStack tail) + 11 = _
        rw [ih (q + 1) (by omega)]
        simp [frame, encStack, encOptBool]
        ring
    · have hbits : (2 * q + 1).bits = true :: q.bits := Nat.bit1_bits q
      rw [pushFramedNat, lrnRec_two_mul_add_one, hbits]
      change 16 * pushFramedNat q (encStack tail) + 15 = _
      rw [ih q (by omega)]
      simp [frame, encStack, encOptBool]
      ring

private lemma pushFramedNat_le (n tail : ℕ) :
    pushFramedNat n tail < (tail + 1) * 4 ^ (2 * n.size + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · cases q with
      | zero =>
        simp [pushFramedNat]
        omega
      | succ q =>
        have hpos : 0 < q + 1 := by omega
        rw [pushFramedNat, lrnRec_two_mul _ _ _ hpos, size_two_mul_of_pos hpos]
        change 16 * pushFramedNat (q + 1) tail + 11 < _
        have hrec := ih (q + 1) (by omega)
        have hpow : 4 ^ (2 * ((q + 1).size + 1) + 1) = 16 * 4 ^ (2 * (q + 1).size + 1) := by
          rw [show 2 * ((q + 1).size + 1) + 1 = (2 * (q + 1).size + 1) + 2 by omega, Nat.pow_add]
          ring
        rw [hpow]
        have hmul : 16 * ((tail + 1) * 4 ^ (2 * (q + 1).size + 1)) =
            (tail + 1) * (16 * 4 ^ (2 * (q + 1).size + 1)) := by ring
        omega
    · rw [pushFramedNat, lrnRec_two_mul_add_one, size_two_mul_add_one]
      change 16 * pushFramedNat q tail + 15 < _
      have hrec := ih q (by omega)
      have hpow : 4 ^ (2 * (q.size + 1) + 1) = 16 * 4 ^ (2 * q.size + 1) := by
        rw [show 2 * (q.size + 1) + 1 = (2 * q.size + 1) + 2 by omega, Nat.pow_add]
        ring
      rw [hpow]
      have hmul : 16 * ((tail + 1) * 4 ^ (2 * q.size + 1)) =
          (tail + 1) * (16 * 4 ^ (2 * q.size + 1)) := by ring
      omega

theorem Cobham.pushFramedNat_mem :
    Cobham (fun x : Fin 2 → ℕ => pushFramedNat (x 0) (x 1)) := by
  have hg : Cobham (fun t : Fin 1 → ℕ => 4 * t 0 + 2) :=
    Cobham.add' (Cobham.s0' (Cobham.s0' (Cobham.proj 0))) (Cobham.const 2) |>.of_eq fun t => by
      ring
  have hh0 : Cobham (fun w : Fin 3 → ℕ => 16 * w 1 + 11) :=
    Cobham.add' (Cobham.mul' (Cobham.const 16) (Cobham.proj 1)) (Cobham.const 11)
  have hh1 : Cobham (fun w : Fin 3 → ℕ => 16 * w 1 + 15) :=
    Cobham.add' (Cobham.mul' (Cobham.const 16) (Cobham.proj 1)) (Cobham.const 15)
  have hb : Cobham (fun v : Fin 2 → ℕ => (v 1 + 1) * 4 ^ (2 * (v 0).size + 1)) := by
    have h4 : Cobham (fun v : Fin 2 → ℕ => 4 * (2 ^ (v 0).size * 2 ^ (v 0).size) *
        (2 ^ (v 0).size * 2 ^ (v 0).size)) :=
      Cobham.mul'
        (Cobham.mul' (Cobham.const 4)
          (Cobham.mul' (Cobham.pow2Size (Cobham.proj 0)) (Cobham.pow2Size (Cobham.proj 0))))
        (Cobham.mul' (Cobham.pow2Size (Cobham.proj 0)) (Cobham.pow2Size (Cobham.proj 0)))
    refine (Cobham.mul' (Cobham.succ' (Cobham.proj 1)) h4).of_eq fun v => ?_
    congr 1
    calc 4 * (2 ^ (v 0).size * 2 ^ (v 0).size) * (2 ^ (v 0).size * 2 ^ (v 0).size)
        = (2 ^ 2) * (2 ^ (v 0).size) ^ 4 := by ring
      _ = 2 ^ (4 * (v 0).size + 2) := by
          rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
      _ = (2 ^ 2) ^ (2 * (v 0).size + 1) := by
          rw [← Nat.pow_mul]; congr 1; ring
      _ = 4 ^ (2 * (v 0).size + 1) := rfl
  have hrec := Cobham.lrnRec_mem hg hh0 hh1 hb (fun y t => by
    have ht : t = ![t 0] := by funext i; fin_cases i; rfl
    have h1 : (Fin.cons y t : Fin 2 → ℕ) 1 = t 0 := rfl
    simp only [Fin.cons_zero, h1]
    rw [ht]
    exact (pushFramedNat_le y (t 0)).le)
  refine hrec.of_eq fun v => ?_
  have htail : Fin.tail v = ![v 1] := by funext i; fin_cases i; rfl
  rw [pushFramedNat, htail]

/-- Encode the framed input list `encList encNat (List.ofFn g)` onto the base-4 input stack
ending in `[none]`. -/
def encInputStackOfFn : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 1
  | _ + 1, g => pushFramedNat (g 0) (encInputStackOfFn (Fin.tail g))

private lemma encInputStackOfFn_eq {n : ℕ} (g : Fin n → ℕ) :
    encInputStackOfFn g = encStack ((encList encNat (List.ofFn g)).map some ++ [none]) := by
  induction n with
  | zero =>
    rfl
  | succ n ih =>
    rw [encInputStackOfFn, ih (Fin.tail g), pushFramedNat_eq]
    simp only [List.ofFn_succ, encList_cons, encNat_apply, List.map_append, List.append_assoc]
    rfl

theorem Cobham.encInputStackPi_mem {k : ℕ} :
    Cobham (fun x : Fin k → ℕ => encStack ((encPi encNat x).map some ++ [none])) := by
  have haux : ∀ n (g : Fin n → (Fin k → ℕ) → ℕ), (∀ i, Cobham (g i)) →
      Cobham (fun x => encInputStackOfFn (fun i => g i x)) := by
    intro n
    induction n with
    | zero => intro _ _; exact Cobham.const 1
    | succ n ih =>
      intro g hg
      have htail := ih (fun j => g j.succ) (fun j => hg j.succ)
      exact (Cobham.comp2 Cobham.pushFramedNat_mem (hg 0) htail).of_eq fun _ => rfl
  have h := haux (Fintype.card (Fin k))
    (fun i x => x ((Fintype.equivFin (Fin k)).symm i))
    (fun i => Cobham.proj ((Fintype.equivFin (Fin k)).symm i))
  refine h.of_eq fun x => ?_
  rw [encInputStackOfFn_eq, encPi_apply]

/-! ### Decoding the output stack back to `ℕ` -/

/-- Decode a base-4 output stack storing `n.bits.reverse` (MSB on top) back to `n`. -/
def decodeOutStack (st : ℕ) : ℕ :=
  unpairRight ((fun z =>
    let s := unpairLeft z
    let acc := unpairRight z
    if s = 0 then z
    else interleave (s / 4) (2 * acc + if s % 4 = 3 then 1 else 0))^[st.size] (interleave st 0))

private lemma decodeOutStack_iter (l : List Bool) (acc : ℕ) (n : ℕ) (hn : l.length ≤ n) :
    (fun z =>
      let s := unpairLeft z
      let a := unpairRight z
      if s = 0 then z
      else interleave (s / 4) (2 * a + if s % 4 = 3 then 1 else 0))^[n]
        (interleave (encStack (l.map some)) acc) =
      interleave 0 (l.foldl (fun v b => 2 * v + b.toNat) acc) := by
  induction l generalizing acc n with
  | nil =>
    simp only [List.map_nil, encStack, List.foldl_nil]
    have hfix : ∀ m, (fun z =>
        let s := unpairLeft z
        let a := unpairRight z
        if s = 0 then z
        else interleave (s / 4) (2 * a + if s % 4 = 3 then 1 else 0))^[m] (interleave 0 acc) =
        interleave 0 acc := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm]
        simp
    exact hfix n
  | cons b l ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [Function.iterate_succ_apply]
      have hne : encStack (some b :: l.map some) ≠ 0 := encStack_cons_ne_zero _ _
      have hdiv : encStack (some b :: l.map some) / 4 = encStack (l.map some) :=
        encStack_cons_div_four _ _
      have hmod : encStack (some b :: l.map some) % 4 = encOptBool (some b) :=
        encStack_cons_mod_four _ _
      have hbit : (if encOptBool (some b) = 3 then 1 else 0) = b.toNat := by
        cases b <;> rfl
      simp only [List.map_cons, unpairLeft_interleave, unpairRight_interleave, hne, ↓reduceIte,
        hdiv, hmod, hbit, List.foldl_cons]
      exact ih (2 * acc + b.toNat) n (by simpa using hn)

theorem decodeOutStack_bits (n : ℕ) :
    decodeOutStack (encStack (n.bits.reverse.map some)) = n := by
  have hlen : n.bits.reverse.length ≤ (encStack (n.bits.reverse.map some)).size := by
    have hge : ∀ w : List Bool, w ≠ [] → 2 ^ (w.length - 1) ≤ encStack (w.map some) := by
      intro w hw
      induction w with
      | nil => exact absurd rfl hw
      | cons b₀ w₀ ihw =>
        cases w₀ with
        | nil =>
          have := encOptBool_pos (some b₀)
          simp [encStack]; omega
        | cons b₁ w₁ =>
          have hsub := ihw (List.cons_ne_nil _ _)
          simp only [List.map_cons, encStack, List.length_cons, Nat.add_sub_cancel] at hsub ⊢
          rw [Nat.pow_succ]
          have := encOptBool_pos (some b₀)
          omega
    cases hrev : n.bits.reverse with
    | nil => simp
    | cons b l =>
      exact Nat.lt_size.mpr (by simpa [hrev] using hge (b :: l) (List.cons_ne_nil _ _))
  dsimp [decodeOutStack]
  rw [decodeOutStack_iter n.bits.reverse 0 _ hlen, unpairRight_interleave]
  exact Cslib.BitString.binaryValue_reverse_bits n

theorem Cobham.decodeOutStack_mem : Cobham (fun x : Fin 1 → ℕ => decodeOutStack (x 0)) := by
  let step : (Fin 2 → ℕ) → ℕ := fun w =>
    let s := unpairLeft (w 0)
    let acc := unpairRight (w 0)
    if s = 0 then w 0
    else interleave (s / 4) (2 * acc + if s % 4 = 3 then 1 else 0)
  have hstep : Cobham step := by
    have hs : Cobham (fun w : Fin 2 → ℕ => unpairLeft (w 0)) := Cobham.unpairLeft' (Cobham.proj 0)
    have ha : Cobham (fun w : Fin 2 → ℕ => unpairRight (w 0)) := Cobham.unpairRight' (Cobham.proj 0)
    have hbit := Cobham.iteEq (Cobham.mod' hs (Cobham.const 4)) (Cobham.const 3)
      (Cobham.const 1) Cobham.zero
    have hs' := Cobham.div' hs (Cobham.const 4)
    have ha' := Cobham.add' (Cobham.s0' ha) hbit
    exact Cobham.cond' hs (Cobham.proj 0) (Cobham.interleave' hs' ha')
  let init : (Fin 1 → ℕ) → ℕ := fun x => interleave (x 0) 0
  have hinit : Cobham init := Cobham.interleave' (Cobham.proj 0) Cobham.zero
  let B : (Fin 2 → ℕ) → ℕ := fun v => interleaveBound (v 1) (2 ^ (v 0).size)
  have hB : Cobham B :=
    Cobham.mul'
      (Cobham.smash' (Cobham.s1' (Cobham.proj 1)) (Cobham.s1' (Cobham.pow2Size (Cobham.proj 0))))
      (Cobham.smash' (Cobham.s1' (Cobham.proj 1)) (Cobham.s1' (Cobham.pow2Size (Cobham.proj 0))))
  have hstep_bound : ∀ i a,
      unpairLeft ((fun z => step (Fin.cons z ![a]))^[i] (interleave a 0)) ≤ a ∧
      unpairRight ((fun z => step (Fin.cons z ![a]))^[i] (interleave a 0)) < 2 ^ i := by
    intro i a
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      set cur := (fun z => step (Fin.cons z ![a]))^[i] (interleave a 0)
      dsimp [step]
      simp only [Fin.cons_zero]
      by_cases hs : unpairLeft cur = 0
      · simp only [hs, ↓reduceIte]
        exact ⟨Nat.zero_le a, ih.2.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self i))⟩
      · simp only [hs, ↓reduceIte, unpairLeft_interleave, unpairRight_interleave]
        refine ⟨(Nat.div_le_self _ _).trans ih.1, ?_⟩
        rw [Nat.pow_succ]
        split_ifs <;> omega
  have hiter := Cobham.iterLen (k := 1) (init := init) (step := step) (b := B)
    hinit hstep hB (fun y x => by
      have hx : x = ![x 0] := by funext i; fin_cases i; rfl
      rw [hx]
      have hb := hstep_bound y.size (x 0)
      dsimp [B]
      have h_eq : (fun z => step (Fin.cons z ![x 0]))^[y.size] (init ![x 0]) =
          interleave
            (unpairLeft ((fun z => step (Fin.cons z ![x 0]))^[y.size] (interleave (x 0) 0)))
            (unpairRight ((fun z => step (Fin.cons z ![x 0]))^[y.size] (interleave (x 0) 0))) := by
        have hre : ∀ c, c = interleave (unpairLeft c) (unpairRight c) := by
          intro c
          induction c using Nat.strong_induction_on with
          | _ c ihc =>
            by_cases hc : c = 0
            · subst hc; simp
            · rw [unpairLeft_step, unpairRight_step, interleave_step]
              have hd1 : (2 * unpairLeft (c / 4) + c % 2) / 2 = unpairLeft (c / 4) := by omega
              have hm1 : (2 * unpairLeft (c / 4) + c % 2) % 2 = c % 2 := by omega
              have hd2 : (2 * unpairRight (c / 4) + c / 2 % 2) / 2 = unpairRight (c / 4) := by omega
              have hm2 : (2 * unpairRight (c / 4) + c / 2 % 2) % 2 = c / 2 % 2 := by omega
              rw [hd1, hm1, hd2, hm2, ← ihc (c / 4) (by omega)]
              omega
        exact hre _
      rw [h_eq]
      exact (interleave_le_bound _ _).trans (interleaveBound_mono hb.1 hb.2.le))
  have hdiag : Cobham (fun x : Fin 1 → ℕ =>
      (fun z => step (Fin.cons z x))^[(x 0).size] (init x)) := by
    refine (Cobham.comp2 hiter (Cobham.proj 0) (Cobham.proj 0)).of_eq fun x => ?_
    have htail : Fin.tail ![x 0, x 0] = x := by funext i; fin_cases i; rfl
    simp [htail]
  exact (Cobham.unpairRight' hdiag).of_eq fun x => by
    dsimp [decodeOutStack, init, step]
    congr 1

/-! ### Cobham simulation of an arbitrary polynomial-time multi-tape Turing machine -/

section Simulation

variable {m : ℕ} {State : Type} [Fintype State]
variable (tm : MultiTapeTM m Bool State)

/-- Number of natural-number registers in the encoded configuration:
`0`: control state (`0` = halted, `q + 1` = `some q`),
`1, 2, 3`: read-only input tape `(inL, inH, inR)`,
`4`: reversed output stack,
`5 + 3*i, 5 + 3*i + 1, 5 + 3*i + 2`: work tape `i`'s `(wL, wH, wR)`. -/
def numRegs (m : ℕ) : ℕ := 5 + 3 * m

/-- Register index for the control state. -/
def regState (m : ℕ) : Fin (numRegs m) := ⟨0, by dsimp [numRegs]; omega⟩
/-- Register index for the left input stack. -/
def regInL (m : ℕ) : Fin (numRegs m) := ⟨1, by dsimp [numRegs]; omega⟩
/-- Register index for the current input symbol. -/
def regInH (m : ℕ) : Fin (numRegs m) := ⟨2, by dsimp [numRegs]; omega⟩
/-- Register index for the right input stack. -/
def regInR (m : ℕ) : Fin (numRegs m) := ⟨3, by dsimp [numRegs]; omega⟩
/-- Register index for the reversed output stack. -/
def regOut (m : ℕ) : Fin (numRegs m) := ⟨4, by dsimp [numRegs]; omega⟩
/-- Register index for work tape `i`'s left stack. -/
def regWL (m : ℕ) (i : Fin m) : Fin (numRegs m) :=
  ⟨5 + 3 * i.val, by dsimp [numRegs]; omega⟩
/-- Register index for work tape `i`'s head cell. -/
def regWH (m : ℕ) (i : Fin m) : Fin (numRegs m) :=
  ⟨5 + 3 * i.val + 1, by dsimp [numRegs]; omega⟩
/-- Register index for work tape `i`'s right stack. -/
def regWR (m : ℕ) (i : Fin m) : Fin (numRegs m) :=
  ⟨5 + 3 * i.val + 2, by dsimp [numRegs]; omega⟩

/-- Encode `Option State` using `Fintype.equivFin State`: `none ↦ 0`, `some q ↦ equivFin q + 1`. -/
noncomputable def encState (s : Option State) : ℕ :=
  match s with
  | none => 0
  | some q => (Fintype.equivFin State q).val + 1

/-- Apply a fixed concrete `Action m Bool State` to a packed configuration code. -/
noncomputable def applyActionCode (act : Action m Bool State) (code : ℕ) : ℕ :=
  let get := unpackVec (r := numRegs m) code
  let inNext := inputTapeStep act.inputTape (get (regInL m)) (get (regInH m)) (get (regInR m))
  let outNext := match act.output with
    | none => get (regOut m)
    | some b => 4 * get (regOut m) + encOptBool (some b)
  packVec (r := numRegs m) fun r =>
    if r.val = 0 then encState act.state
    else if r.val = 1 then inNext.1
    else if r.val = 2 then inNext.2.1
    else if r.val = 3 then inNext.2.2
    else if r.val = 4 then outNext
    else
      let idx := (r.val - 5) / 3
      let rem := (r.val - 5) % 3
      if h : idx < m then
        let i : Fin m := ⟨idx, h⟩
        let wNext := workTapeStep (act.workTapes i)
          (get (regWL m i)) (get (regWH m i)) (get (regWR m i))
        if rem = 0 then wNext.1 else if rem = 1 then wNext.2.1 else wNext.2.2
      else 0

private theorem cobham_inputTapeStep {k : ℕ} (mv : SignType)
    {fL fH fR : (Fin k → ℕ) → ℕ} (hL : Cobham fL) (hH : Cobham fH) (hR : Cobham fR) :
    Cobham (fun x => (inputTapeStep mv (fL x) (fH x) (fR x)).1) ∧
    Cobham (fun x => (inputTapeStep mv (fL x) (fH x) (fR x)).2.1) ∧
    Cobham (fun x => (inputTapeStep mv (fL x) (fH x) (fR x)).2.2) := by
  have h4 : ∀ {g : (Fin k → ℕ) → ℕ}, Cobham g → Cobham (fun x => 4 * g x) :=
    fun hg => (Cobham.s0' (Cobham.s0' hg)).of_eq fun _ => by omega
  cases mv with
  | zero => exact ⟨hL, hH, hR⟩
  | neg =>
    refine ⟨(Cobham.cond' hL hL (Cobham.div' hL (Cobham.const 4))).of_eq
        (fun x => by dsimp [inputTapeStep]; split_ifs <;> rfl),
      (Cobham.cond' hL hH (Cobham.mod' hL (Cobham.const 4))).of_eq
        (fun x => by dsimp [inputTapeStep]; split_ifs <;> rfl),
      (Cobham.cond' hL hR (Cobham.add' (h4 hR) hH)).of_eq
        (fun x => by dsimp [inputTapeStep]; split_ifs <;> rfl)⟩
  | pos =>
    refine ⟨(Cobham.cond' hR hL (Cobham.add' (h4 hL) hH)).of_eq
        (fun x => by dsimp [inputTapeStep]; split_ifs <;> rfl),
      (Cobham.cond' hR hH (Cobham.mod' hR (Cobham.const 4))).of_eq
        (fun x => by dsimp [inputTapeStep]; split_ifs <;> rfl),
      (Cobham.cond' hR hR (Cobham.div' hR (Cobham.const 4))).of_eq
        (fun x => by dsimp [inputTapeStep]; split_ifs <;> rfl)⟩

private theorem cobham_workTapeStep {k : ℕ} (act : Option (Option Bool) × SignType)
    {fL fH fR : (Fin k → ℕ) → ℕ} (hL : Cobham fL) (hH : Cobham fH) (hR : Cobham fR) :
    Cobham (fun x => (workTapeStep act (fL x) (fH x) (fR x)).1) ∧
    Cobham (fun x => (workTapeStep act (fL x) (fH x) (fR x)).2.1) ∧
    Cobham (fun x => (workTapeStep act (fL x) (fH x) (fR x)).2.2) := by
  have h4 : ∀ {g : (Fin k → ℕ) → ℕ}, Cobham g → Cobham (fun x => 4 * g x) :=
    fun hg => (Cobham.s0' (Cobham.s0' hg)).of_eq fun _ => by omega
  rcases act with ⟨wr, mv⟩
  have hH' : Cobham (fun x => match wr with | none => fH x | some s => encOptBool s) := by
    cases wr with
    | none => exact hH
    | some s => exact Cobham.const (encOptBool s)
  cases mv with
  | zero => exact ⟨hL, hH'.of_eq (fun _ => by cases wr <;> rfl), hR⟩
  | neg =>
    refine ⟨Cobham.div' hL (Cobham.const 4),
      Cobham.cond' hL (Cobham.const 1) (Cobham.mod' hL (Cobham.const 4)),
      (Cobham.add' (h4 hR) hH').of_eq (fun _ => by cases wr <;> rfl)⟩
  | pos =>
    refine ⟨(Cobham.add' (h4 hL) hH').of_eq (fun _ => by cases wr <;> rfl),
      Cobham.cond' hR (Cobham.const 1) (Cobham.mod' hR (Cobham.const 4)),
      Cobham.div' hR (Cobham.const 4)⟩

private theorem cobham_applyActionCode (act : Action m Bool State) :
    Cobham (fun w : Fin 1 → ℕ => applyActionCode act (w 0)) := by
  refine Cobham.packVec_mem fun r => ?_
  have hget : ∀ j : Fin (numRegs m), Cobham (fun w : Fin 1 → ℕ => unpackVec (w 0) j) :=
    fun j => Cobham.unpackVec_mem (Cobham.proj 0) j
  by_cases h0 : r.val = 0
  · simp only [h0, ↓reduceIte]; exact Cobham.const _
  · by_cases h1 : r.val = 1
    · simp only [h1, ↓reduceIte]
      exact (cobham_inputTapeStep act.inputTape
        (hget (regInL m)) (hget (regInH m)) (hget (regInR m))).1
    · by_cases h2 : r.val = 2
      · simp only [h2, ↓reduceIte]
        exact (cobham_inputTapeStep act.inputTape
          (hget (regInL m)) (hget (regInH m)) (hget (regInR m))).2.1
      · by_cases h3 : r.val = 3
        · simp only [h3, ↓reduceIte]
          exact (cobham_inputTapeStep act.inputTape
            (hget (regInL m)) (hget (regInH m)) (hget (regInR m))).2.2
        · by_cases h4 : r.val = 4
          · simp only [h4, ↓reduceIte]
            cases act.output with
            | none => exact hget (regOut m)
            | some b =>
              have h4out : Cobham (fun w : Fin 1 → ℕ =>
                  4 * unpackVec (r := numRegs m) (w 0) (regOut m)) :=
                (Cobham.s0' (Cobham.s0' (hget (regOut m)))).of_eq fun _ => by omega
              exact Cobham.add' h4out (Cobham.const (encOptBool (some b)))
          · simp only [h0, h1, h2, h3, h4, ↓reduceIte]
            by_cases hlt : (r.val - 5) / 3 < m
            · simp only [hlt, ↓reduceDIte]
              let i : Fin m := ⟨(r.val - 5) / 3, hlt⟩
              have hw := cobham_workTapeStep (act.workTapes i)
                (hget (regWL m i)) (hget (regWH m i)) (hget (regWR m i))
              by_cases hr0 : (r.val - 5) % 3 = 0
              · simp only [hr0, ↓reduceIte]; exact hw.1
              · by_cases hr1 : (r.val - 5) % 3 = 1
                · simp only [hr1, ↓reduceIte]; exact hw.2.1
                · simp only [hr0, hr1, ↓reduceIte]; exact hw.2.2
            · simp only [hlt, ↓reduceDIte]; exact Cobham.zero

/-- Encode the tuple of head symbols `(inH, workH_0, ..., workH_{m-1})` (each `< 4`) into a
single index `< 4 ^ (m + 1)`. -/
def headTupleCode : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, h => (h 0 % 4) + 4 * headTupleCode (Fin.tail h)

private lemma headTupleCode_lt {n : ℕ} (h : Fin n → ℕ) : headTupleCode h < 4 ^ n := by
  induction n with
  | zero => simp [headTupleCode]
  | succ n ih =>
    rw [headTupleCode, Nat.pow_succ']
    have h0 : h 0 % 4 < 4 := Nat.mod_lt _ (by omega)
    have ht := ih (Fin.tail h)
    omega

/-- Extract entry `j` from a base-4 `headTupleCode`. -/
def headTupleDecode (idx : ℕ) (j : ℕ) : ℕ := (idx / 4 ^ j) % 4

private lemma headTupleDecode_code {n : ℕ} (h : Fin n → ℕ) (j : Fin n) :
    headTupleDecode (headTupleCode h) j.val = h j % 4 := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [headTupleDecode, headTupleCode, Fin.val_zero, Nat.pow_zero, Nat.div_one]
      have h0 : h 0 % 4 < 4 := Nat.mod_lt _ (by omega)
      omega
    · simp only [headTupleDecode, headTupleCode, Fin.val_succ, Nat.pow_succ',
        ← Nat.div_div_eq_div_mul]
      have h0 : h 0 % 4 < 4 := Nat.mod_lt _ (by omega)
      have hdiv : (h 0 % 4 + 4 * headTupleCode (Fin.tail h)) / 4 = headTupleCode (Fin.tail h) := by
        omega
      rw [hdiv]
      exact ih (Fin.tail h) j'

private theorem cobham_headTupleCode {n k : ℕ} {fs : Fin n → (Fin k → ℕ) → ℕ}
    (hfs : ∀ i, Cobham (fs i)) :
    Cobham (fun x => headTupleCode (fun i => fs i x)) := by
  induction n with
  | zero => exact Cobham.zero
  | succ n ih =>
    have htail := ih (fun j => hfs j.succ)
    have h4 : Cobham (fun x => 4 * headTupleCode (fun j : Fin n => fs j.succ x)) :=
      (Cobham.s0' (Cobham.s0' htail)).of_eq fun _ => by omega
    exact (Cobham.add' (Cobham.mod' (hfs 0) (Cobham.const 4)) h4).of_eq fun _ => rfl

/-- Numeric transition step of `tm` on a packed configuration code. -/
noncomputable def simStep (code : ℕ) : ℕ :=
  let get := unpackVec (r := numRegs m) code
  let st := get (regState m)
  if st = 0 then code
  else
    let heads : Fin (m + 1) → ℕ :=
      Fin.cons (get (regInH m)) (fun i => get (regWH m i))
    let qIdx := st - 1
    let fullIdx := qIdx * 4 ^ (m + 1) + headTupleCode heads
    if h : fullIdx < Fintype.card State * 4 ^ (m + 1) then
      let q : State := (Fintype.equivFin State).symm ⟨fullIdx / 4 ^ (m + 1), by
        have hpos : 0 < 4 ^ (m + 1) := Nat.pow_pos (by omega)
        exact (Nat.div_lt_iff_lt_mul hpos).mpr h⟩
      let hCode := fullIdx % 4 ^ (m + 1)
      let inSym := decOptBool (headTupleDecode hCode 0)
      let workSyms : Fin m → Option Bool := fun i =>
        decOptBool (headTupleDecode hCode (i.val + 1))
      applyActionCode (tm.tr q inSym workSyms) code
    else code

private theorem cobham_simStep : Cobham (fun w : Fin 1 → ℕ => simStep tm (w 0)) := by
  let N := Fintype.card State * 4 ^ (m + 1)
  have hst : Cobham (fun w : Fin 1 → ℕ => unpackVec (r := numRegs m) (w 0) (regState m)) :=
    Cobham.unpackVec_mem (Cobham.proj 0) (regState m)
  have hheads : Cobham (fun w : Fin 1 → ℕ =>
      headTupleCode (Fin.cons (unpackVec (r := numRegs m) (w 0) (regInH m))
        (fun i => unpackVec (r := numRegs m) (w 0) (regWH m i)))) := by
    let hs : Fin (m + 1) → (Fin 1 → ℕ) → ℕ :=
      Fin.cases (fun w => unpackVec (r := numRegs m) (w 0) (regInH m))
        (fun i w => unpackVec (r := numRegs m) (w 0) (regWH m i))
    have hhs : ∀ j, Cobham (hs j) := fun j =>
      Fin.cases (Cobham.unpackVec_mem (Cobham.proj 0) (regInH m))
        (fun i => Cobham.unpackVec_mem (Cobham.proj 0) (regWH m i)) j
    refine (cobham_headTupleCode hhs).of_eq fun w => ?_
    congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
  have hfullIdx : Cobham (fun w : Fin 1 → ℕ =>
      (unpackVec (r := numRegs m) (w 0) (regState m) - 1) * 4 ^ (m + 1) +
        headTupleCode (Fin.cons (unpackVec (r := numRegs m) (w 0) (regInH m))
          (fun i => unpackVec (r := numRegs m) (w 0) (regWH m i)))) :=
    Cobham.add' (Cobham.mul' (Cobham.pred' hst) (Cobham.const (4 ^ (m + 1)))) hheads
  have hdisp := Cobham.finDispatch (n := N) hfullIdx (Cobham.proj 0)
    (branch := fun idx w =>
      let q : State := (Fintype.equivFin State).symm ⟨idx.val / 4 ^ (m + 1), by
        have hpos : 0 < 4 ^ (m + 1) := Nat.pow_pos (by omega)
        exact (Nat.div_lt_iff_lt_mul hpos).mpr idx.isLt⟩
      let hCode := idx.val % 4 ^ (m + 1)
      let inSym := decOptBool (headTupleDecode hCode 0)
      let workSyms : Fin m → Option Bool := fun i =>
        decOptBool (headTupleDecode hCode (i.val + 1))
      applyActionCode (tm.tr q inSym workSyms) (w 0))
    (fun idx => cobham_applyActionCode _)
  exact (Cobham.cond' hst (Cobham.proj 0) hdisp).of_eq fun _ => rfl

/-- Representation invariant relating a packed numeric configuration `code` (at step `t`) to a
native `Turing.Cfg m Bool State input`. -/
def CfgCodeRep {input : List Bool} (cfg : Cfg m Bool State input) (code t : ℕ) : Prop :=
  let get := unpackVec (r := numRegs m) code
  (∃ v : Fin (numRegs m) → ℕ, code = packVec v) ∧
  get (regState m) = encState cfg.state ∧
  InputTapeRep input cfg.inputPos (get (regInL m)) (get (regInH m)) (get (regInR m)) ∧
  get (regOut m) = encStack (cfg.output.reverse.map some) ∧
  cfg.output.length ≤ t ∧
  ∀ i : Fin m,
    get (regWL m i) < 4 ^ t ∧
    get (regWH m i) < 4 ∧
    get (regWR m i) < 4 ^ t ∧
    ∀ d : ℤ, workTapeRead (get (regWL m i)) (get (regWH m i)) (get (regWR m i)) d =
      cfg.workTapes i (cfg.workTapePos i + d)

private lemma cfgCodeRep_step {input : List Bool} {cfg : Cfg m Bool State input} {code t : ℕ}
    (hrep : CfgCodeRep cfg code t) :
    CfgCodeRep (tm.step cfg) (simStep tm code) (t + 1) := by
  rcases hrep with ⟨hpack, hst, hin, hout, houtLen, hwork⟩
  cases hq : cfg.state with
  | none =>
    rw [MultiTapeTM.step_of_halt hq]
    have hst0 : unpackVec (r := numRegs m) code (regState m) = 0 := by rw [hst, hq]; rfl
    have hsim : simStep tm code = code := by simp [simStep, hst0]
    rw [hsim]
    refine ⟨hpack, hst, hin, hout, by omega, fun i => ?_⟩
    obtain ⟨hL, hH, hR, hread⟩ := hwork i
    have hle : 4 ^ t ≤ 4 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact ⟨hL.trans_le hle, hH, hR.trans_le hle, hread⟩
  | some q =>
    rw [MultiTapeTM.step_of_state hq]
    have hst_val : unpackVec (r := numRegs m) code (regState m) =
        (Fintype.equivFin State q).val + 1 := by
      rw [hst, hq]; rfl
    have hst_ne : unpackVec (r := numRegs m) code (regState m) ≠ 0 := by omega
    set heads : Fin (m + 1) → ℕ :=
      Fin.cons (unpackVec (r := numRegs m) code (regInH m))
        (fun i => unpackVec (r := numRegs m) code (regWH m i))
    have hheads_lt := headTupleCode_lt heads
    have hq_lt : (Fintype.equivFin State q).val < Fintype.card State :=
      (Fintype.equivFin State q).isLt
    have hfull_lt : (Fintype.equivFin State q).val * 4 ^ (m + 1) + headTupleCode heads <
        Fintype.card State * 4 ^ (m + 1) := by
      have hpos : 0 < 4 ^ (m + 1) := Nat.pow_pos (by omega)
      have h1 : ((Fintype.equivFin State q).val + 1) * 4 ^ (m + 1) ≤
          Fintype.card State * 4 ^ (m + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hdiv_q : ((Fintype.equivFin State q).val * 4 ^ (m + 1) + headTupleCode heads) /
        4 ^ (m + 1) = (Fintype.equivFin State q).val := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by omega)),
        Nat.div_eq_of_lt hheads_lt, add_zero]
    have hmod_h : ((Fintype.equivFin State q).val * 4 ^ (m + 1) + headTupleCode heads) %
        4 ^ (m + 1) = headTupleCode heads := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hheads_lt]
    have hq_dec : (Fintype.equivFin State).symm
        ⟨((Fintype.equivFin State q).val * 4 ^ (m + 1) + headTupleCode heads) / 4 ^ (m + 1), by
          have hpos : 0 < 4 ^ (m + 1) := Nat.pow_pos (by omega)
          exact (Nat.div_lt_iff_lt_mul hpos).mpr hfull_lt⟩ = q := by
      have hfin : (⟨((Fintype.equivFin State q).val * 4 ^ (m + 1) + headTupleCode heads) /
          4 ^ (m + 1), (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr hfull_lt⟩ :
          Fin (Fintype.card State)) = Fintype.equivFin State q := Fin.ext hdiv_q
      rw [hfin, Equiv.symm_apply_apply]
    have hin_dec : decOptBool (headTupleDecode (headTupleCode heads) 0) = cfg.inputSymbol := by
      have hdec := headTupleDecode_code heads 0
      rw [Fin.val_zero] at hdec
      have h0eq : heads 0 = unpackVec (r := numRegs m) code (regInH m) := rfl
      rw [hdec, h0eq]
      have hinH_lt : unpackVec (r := numRegs m) code (regInH m) < 4 := (inputTapeRep_bounds hin).2.1
      rw [Nat.mod_eq_of_lt hinH_lt, hin.2.1, decOptBool_encOptBool,
        getElem_fullInputCells_eq_inputSymbol]
    have hwork_dec : (fun i : Fin m =>
        decOptBool (headTupleDecode (headTupleCode heads) (i.val + 1))) = cfg.workTapeSymbols := by
      funext i
      have hdec := headTupleDecode_code heads i.succ
      have hieq : heads i.succ = unpackVec (r := numRegs m) code (regWH m i) := rfl
      rw [Fin.val_succ] at hdec
      rw [hdec, hieq]
      have hwH_lt := (hwork i).2.1
      rw [Nat.mod_eq_of_lt hwH_lt]
      simpa [workTapeRead, Cfg.workTapeSymbols] using (hwork i).2.2.2 0
    have hsim_eq : simStep tm code = applyActionCode (tm.tr q cfg.inputSymbol cfg.workTapeSymbols)
        code := by
      dsimp only [simStep]
      simp only [hst_val, Nat.add_sub_cancel]
      change (if h : (Fintype.equivFin State q).val * 4 ^ (m + 1) + headTupleCode heads <
          Fintype.card State * 4 ^ (m + 1) then _ else code) = _
      rw [dite_eq_left hfull_lt]
      congr 1
      rw [hq_dec, hmod_h, hin_dec, hwork_dec]
    rw [hsim_eq]
    set act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    have hget_apply : ∀ r : Fin (numRegs m),
        unpackVec (r := numRegs m) (applyActionCode act code) r =
          (if r.val = 0 then encState act.state
          else if r.val = 1 then
            (inputTapeStep act.inputTape (unpackVec code (regInL m)) (unpackVec code (regInH m))
              (unpackVec code (regInR m))).1
          else if r.val = 2 then
            (inputTapeStep act.inputTape (unpackVec code (regInL m)) (unpackVec code (regInH m))
              (unpackVec code (regInR m))).2.1
          else if r.val = 3 then
            (inputTapeStep act.inputTape (unpackVec code (regInL m)) (unpackVec code (regInH m))
              (unpackVec code (regInR m))).2.2
          else if r.val = 4 then
            match act.output with
            | none => unpackVec code (regOut m)
            | some b => 4 * unpackVec code (regOut m) + encOptBool (some b)
          else
            let idx := (r.val - 5) / 3
            let rem := (r.val - 5) % 3
            if h : idx < m then
              let i : Fin m := ⟨idx, h⟩
              let wNext := workTapeStep (act.workTapes i)
                (unpackVec code (regWL m i)) (unpackVec code (regWH m i))
                (unpackVec code (regWR m i))
              if rem = 0 then wNext.1 else if rem = 1 then wNext.2.1 else wNext.2.2
            else 0) := fun r => by
      dsimp [applyActionCode]
      exact unpackVec_packVec _ r
    refine ⟨⟨_, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [regState, Action.apply] using hget_apply (regState m)
    · have h1 : unpackVec (r := numRegs m) (applyActionCode act code) (regInL m) =
          (inputTapeStep act.inputTape (unpackVec code (regInL m)) (unpackVec code (regInH m))
            (unpackVec code (regInR m))).1 := by
        rw [hget_apply (regInL m)]; rfl
      have h2 : unpackVec (r := numRegs m) (applyActionCode act code) (regInH m) =
          (inputTapeStep act.inputTape (unpackVec code (regInL m)) (unpackVec code (regInH m))
            (unpackVec code (regInR m))).2.1 := by
        rw [hget_apply (regInH m)]; rfl
      have h3 : unpackVec (r := numRegs m) (applyActionCode act code) (regInR m) =
          (inputTapeStep act.inputTape (unpackVec code (regInL m)) (unpackVec code (regInH m))
            (unpackVec code (regInR m))).2.2 := by
        rw [hget_apply (regInR m)]; rfl
      rw [h1, h2, h3]
      exact inputTapeRep_step hin act.inputTape
    · have h4 : unpackVec (r := numRegs m) (applyActionCode act code) (regOut m) =
          match act.output with
          | none => unpackVec code (regOut m)
          | some b => 4 * unpackVec code (regOut m) + encOptBool (some b) := by
        rw [hget_apply (regOut m)]; rfl
      rw [h4, hout]
      cases ho : act.output with
      | none => simp [Action.apply, ho]
      | some b => simp [Action.apply, ho, encStack]
    · cases ho : act.output <;> simp [Action.apply, ho] <;> omega
    · intro i
      have hL := hget_apply (regWL m i)
      have hH := hget_apply (regWH m i)
      have hR := hget_apply (regWR m i)
      have hL' : unpackVec (r := numRegs m) (applyActionCode act code) (regWL m i) =
          (workTapeStep (act.workTapes i) (unpackVec code (regWL m i))
            (unpackVec code (regWH m i)) (unpackVec code (regWR m i))).1 := by
        rw [hL]
        have hn0 : (regWL m i).val ≠ 0 := by dsimp [regWL]; omega
        have hn1 : (regWL m i).val ≠ 1 := by dsimp [regWL]; omega
        have hn2 : (regWL m i).val ≠ 2 := by dsimp [regWL]; omega
        have hn3 : (regWL m i).val ≠ 3 := by dsimp [regWL]; omega
        have hn4 : (regWL m i).val ≠ 4 := by dsimp [regWL]; omega
        have hd : ((regWL m i).val - 5) / 3 = i.val := by dsimp [regWL]; omega
        have hm : ((regWL m i).val - 5) % 3 = 0 := by dsimp [regWL]; omega
        simp only [hn0, hn1, hn2, hn3, hn4, ↓reduceIte, hd, i.isLt, ↓reduceDIte, hm]
      have hH' : unpackVec (r := numRegs m) (applyActionCode act code) (regWH m i) =
          (workTapeStep (act.workTapes i) (unpackVec code (regWL m i))
            (unpackVec code (regWH m i)) (unpackVec code (regWR m i))).2.1 := by
        rw [hH]
        have hn0 : (regWH m i).val ≠ 0 := by dsimp [regWH]; omega
        have hn1 : (regWH m i).val ≠ 1 := by dsimp [regWH]; omega
        have hn2 : (regWH m i).val ≠ 2 := by dsimp [regWH]; omega
        have hn3 : (regWH m i).val ≠ 3 := by dsimp [regWH]; omega
        have hn4 : (regWH m i).val ≠ 4 := by dsimp [regWH]; omega
        have hd : ((regWH m i).val - 5) / 3 = i.val := by dsimp [regWH]; omega
        have hm : ((regWH m i).val - 5) % 3 = 1 := by dsimp [regWH]; omega
        simp only [hn0, hn1, hn2, hn3, hn4, ↓reduceIte, hd, i.isLt, ↓reduceDIte, hm,
          Nat.one_ne_zero]
      have hR' : unpackVec (r := numRegs m) (applyActionCode act code) (regWR m i) =
          (workTapeStep (act.workTapes i) (unpackVec code (regWL m i))
            (unpackVec code (regWH m i)) (unpackVec code (regWR m i))).2.2 := by
        rw [hR]
        have hn0 : (regWR m i).val ≠ 0 := by dsimp [regWR]; omega
        have hn1 : (regWR m i).val ≠ 1 := by dsimp [regWR]; omega
        have hn2 : (regWR m i).val ≠ 2 := by dsimp [regWR]; omega
        have hn3 : (regWR m i).val ≠ 3 := by dsimp [regWR]; omega
        have hn4 : (regWR m i).val ≠ 4 := by dsimp [regWR]; omega
        have hd : ((regWR m i).val - 5) / 3 = i.val := by dsimp [regWR]; omega
        have hm : ((regWR m i).val - 5) % 3 = 2 := by dsimp [regWR]; omega
        simp only [hn0, hn1, hn2, hn3, hn4, ↓reduceIte, hd, i.isLt, ↓reduceDIte, hm,
          OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
      rw [hL', hH', hR']
      obtain ⟨hwL, hwH, hwR, hwRead⟩ := hwork i
      have hb := workTapeStep_bound hwL hwH hwR (act.workTapes i)
      have hs := workTapeStep_sound hwH hwRead (act.workTapes i)
      exact ⟨hb.1, hb.2.1, hb.2.2, fun d => by
        have hd := hs.2 d
        rw [hd]
        cases hwr : (act.workTapes i).1 with
        | none => simp [Action.apply, hwr]
        | some s =>
          simp only [Action.apply, hwr, Function.update_apply]⟩

/-- Build the initial packed configuration code from the encoded input stack `raw`. -/
noncomputable def initCfgCode (raw : ℕ) : ℕ :=
  packVec (r := numRegs m) fun r =>
    if r.val = 0 then encState (some tm.q₀)
    else if r.val = 1 then 1
    else if r.val = 2 then raw % 4
    else if r.val = 3 then raw / 4
    else if r.val = 4 then 0
    else if (r.val - 5) % 3 = 1 then 1
    else 0

private theorem cobham_initCfgCode : Cobham (fun w : Fin 1 → ℕ => initCfgCode tm (w 0)) := by
  refine Cobham.packVec_mem fun r => ?_
  by_cases h0 : r.val = 0
  · simp only [h0, ↓reduceIte]; exact Cobham.const _
  · by_cases h1 : r.val = 1
    · simp only [h1, ↓reduceIte]; exact Cobham.const 1
    · by_cases h2 : r.val = 2
      · simp only [h2, ↓reduceIte]; exact Cobham.mod' (Cobham.proj 0) (Cobham.const 4)
      · by_cases h3 : r.val = 3
        · simp only [h3, ↓reduceIte]; exact Cobham.div' (Cobham.proj 0) (Cobham.const 4)
        · by_cases h4 : r.val = 4
          · simp only [h4, ↓reduceIte]; exact Cobham.zero
          · by_cases h5 : (r.val - 5) % 3 = 1
            · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]; exact Cobham.const 1
            · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]; exact Cobham.zero

private lemma cfgCodeRep_init (input : List Bool) :
    CfgCodeRep (tm.initCfg input) (initCfgCode tm (encStack (input.map some ++ [none]))) 0 := by
  have hget : ∀ r : Fin (numRegs m),
      unpackVec (r := numRegs m) (initCfgCode tm (encStack (input.map some ++ [none]))) r =
        if r.val = 0 then encState (some tm.q₀)
        else if r.val = 1 then 1
        else if r.val = 2 then encStack (input.map some ++ [none]) % 4
        else if r.val = 3 then encStack (input.map some ++ [none]) / 4
        else if r.val = 4 then 0
        else if (r.val - 5) % 3 = 1 then 1
        else 0 := fun r => unpackVec_packVec _ r
  refine ⟨⟨_, rfl⟩, ?_, ?_, ?_, le_rfl, ?_⟩
  · simpa [regState, MultiTapeNTM.initCfg] using hget (regState m)
  · have h1 : unpackVec (r := numRegs m)
        (initCfgCode tm (encStack (input.map some ++ [none]))) (regInL m) = 1 := by
      rw [hget (regInL m)]; rfl
    have h2 : unpackVec (r := numRegs m)
        (initCfgCode tm (encStack (input.map some ++ [none]))) (regInH m) =
        encStack (input.map some ++ [none]) % 4 := by
      rw [hget (regInH m)]; rfl
    have h3 : unpackVec (r := numRegs m)
        (initCfgCode tm (encStack (input.map some ++ [none]))) (regInR m) =
        encStack (input.map some ++ [none]) / 4 := by
      rw [hget (regInR m)]; rfl
    rw [h1, h2, h3]
    exact inputTapeRep_init input
  · have h4 : unpackVec (r := numRegs m)
        (initCfgCode tm (encStack (input.map some ++ [none]))) (regOut m) = 0 := by
      rw [hget (regOut m)]; rfl
    simpa [MultiTapeNTM.initCfg, encStack] using h4
  · intro i
    have hL := hget (regWL m i)
    have hH := hget (regWH m i)
    have hR := hget (regWR m i)
    have hL' : unpackVec (r := numRegs m)
        (initCfgCode tm (encStack (input.map some ++ [none]))) (regWL m i) = 0 := by
      rw [hL]
      have hn0 : (regWL m i).val ≠ 0 := by dsimp [regWL]; omega
      have hn1 : (regWL m i).val ≠ 1 := by dsimp [regWL]; omega
      have hn2 : (regWL m i).val ≠ 2 := by dsimp [regWL]; omega
      have hn3 : (regWL m i).val ≠ 3 := by dsimp [regWL]; omega
      have hn4 : (regWL m i).val ≠ 4 := by dsimp [regWL]; omega
      have hm : (regWL m i).val - 5 = 3 * i.val := by dsimp [regWL]; omega
      simp [hn0, hn1, hn2, hn3, hn4, hm]
    have hH' : unpackVec (r := numRegs m)
        (initCfgCode tm (encStack (input.map some ++ [none]))) (regWH m i) = 1 := by
      rw [hH]
      have hn0 : (regWH m i).val ≠ 0 := by dsimp [regWH]; omega
      have hn1 : (regWH m i).val ≠ 1 := by dsimp [regWH]; omega
      have hn2 : (regWH m i).val ≠ 2 := by dsimp [regWH]; omega
      have hn3 : (regWH m i).val ≠ 3 := by dsimp [regWH]; omega
      have hn4 : (regWH m i).val ≠ 4 := by dsimp [regWH]; omega
      have hm : ((regWH m i).val - 5) % 3 = 1 := by dsimp [regWH]; omega
      simp [hn0, hn1, hn2, hn3, hn4, hm]
    have hR' : unpackVec (r := numRegs m)
        (initCfgCode tm (encStack (input.map some ++ [none]))) (regWR m i) = 0 := by
      rw [hR]
      have hn0 : (regWR m i).val ≠ 0 := by dsimp [regWR]; omega
      have hn1 : (regWR m i).val ≠ 1 := by dsimp [regWR]; omega
      have hn2 : (regWR m i).val ≠ 2 := by dsimp [regWR]; omega
      have hn3 : (regWR m i).val ≠ 3 := by dsimp [regWR]; omega
      have hn4 : (regWR m i).val ≠ 4 := by dsimp [regWR]; omega
      have hm : ((regWR m i).val - 5) % 3 = 2 := by dsimp [regWR]; omega
      simp [hn0, hn1, hn2, hn3, hn4, hm]
    rw [hL', hH', hR']
    refine ⟨by omega, by omega, by omega, fun d => ?_⟩
    cases d with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => exact stackRead_zero_code n
    | negSucc n => exact stackRead_zero_code n

private lemma cfgCodeRep_iter (input : List Bool) (n : ℕ) :
    CfgCodeRep (tm.runFrom (tm.initCfg input) n)
      ((simStep tm)^[n] (initCfgCode tm (encStack (input.map some ++ [none])))) n := by
  induction n with
  | zero => exact cfgCodeRep_init tm input
  | succ n ih =>
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact cfgCodeRep_step tm ih

private lemma cfgCodeRep_code_le {input : List Bool} {cfg : Cfg m Bool State input} {code t : ℕ}
    (hrep : CfgCodeRep cfg code t) :
    code ≤ packBound (numRegs m) (Fintype.card State + 4 ^ (input.length + t + 2) + 4) := by
  rcases hrep with ⟨⟨v, rfl⟩, hst, hin, hout, houtLen, hwork⟩
  refine packVec_le_packBound fun r => ?_
  have hpow_in : 4 ^ (input.length + 2) ≤ 4 ^ (input.length + t + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_t : 4 ^ t ≤ 4 ^ (input.length + t + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hinB := inputTapeRep_bounds hin
  by_cases h0 : r.val = 0
  · have hr : r = regState m := Fin.ext h0
    subst hr
    rw [← unpackVec_packVec v (regState m), hst]
    cases cfg.state with
    | none => simp [encState]
    | some q =>
      have := (Fintype.equivFin State q).isLt
      simp [encState]; omega
  · by_cases h1 : r.val = 1
    · have hr : r = regInL m := Fin.ext h1
      subst hr
      rw [← unpackVec_packVec v (regInL m)]; omega
    · by_cases h2 : r.val = 2
      · have hr : r = regInH m := Fin.ext h2
        subst hr
        rw [← unpackVec_packVec v (regInH m)]; omega
      · by_cases h3 : r.val = 3
        · have hr : r = regInR m := Fin.ext h3
          subst hr
          rw [← unpackVec_packVec v (regInR m)]; omega
        · by_cases h4 : r.val = 4
          · have hr : r = regOut m := Fin.ext h4
            subst hr
            rw [← unpackVec_packVec v (regOut m), hout]
            have hlt := encStack_lt_four_pow (cfg.output.reverse.map some)
            simp only [List.length_map, List.length_reverse] at hlt
            have h4len : 4 ^ cfg.output.length ≤ 4 ^ t :=
              Nat.pow_le_pow_right (by omega) houtLen
            omega
          · have hrge : 5 ≤ r.val := by omega
            have hrlt : r.val < 5 + 3 * m := r.isLt
            let idx := (r.val - 5) / 3
            have hidx : idx < m := by omega
            let i : Fin m := ⟨idx, hidx⟩
            obtain ⟨hwL, hwH, hwR, _⟩ := hwork i
            have hrem := Nat.div_add_mod (r.val - 5) 3
            have hmodlt : (r.val - 5) % 3 < 3 := Nat.mod_lt _ (by omega)
            by_cases hm0 : (r.val - 5) % 3 = 0
            · have hr : r = regWL m i := Fin.ext (by dsimp [regWL, i, idx]; omega)
              rw [hr, ← unpackVec_packVec v (regWL m i)]; omega
            · by_cases hm1 : (r.val - 5) % 3 = 1
              · have hr : r = regWH m i := Fin.ext (by dsimp [regWH, i, idx]; omega)
                rw [hr, ← unpackVec_packVec v (regWH m i)]; omega
              · have hm2 : (r.val - 5) % 3 = 2 := by omega
                have hr : r = regWR m i := Fin.ext (by dsimp [regWR, i, idx]; omega)
                rw [hr, ← unpackVec_packVec v (regWR m i)]; omega

end Simulation

/-- Every function `f : (Fin k → ℕ) → ℕ` computable in polynomial time on a deterministic
multi-tape Turing machine belongs to Cobham's function algebra. -/
theorem Cobham.of_computableInPolyTime {k : ℕ} {f : (Fin k → ℕ) → ℕ}
    (hf : ComputableInPolyTime f (encPi encNat) encNat) : Cobham f := by
  classical
  obtain ⟨t, s, ht, _, m, State, hfin, tm, htm⟩ := hf
  let : Fintype State := Fintype.ofFinite State
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  -- Simulation clock `clock x` has bit-length `T x ≥ t (encPi encNat x).length`.
  let clock : (Fin k → ℕ) → ℕ := polyClock c d
  have hclock : Cobham clock := Cobham.polyClock_mem c d
  let init : (Fin k → ℕ) → ℕ := fun x =>
    initCfgCode tm (encStack ((encPi encNat x).map some ++ [none]))
  have hinit : Cobham init :=
    (Cobham.comp1 (cobham_initCfgCode tm) Cobham.encInputStackPi_mem).of_eq fun _ => rfl
  let step : (Fin (k + 1) → ℕ) → ℕ := fun w => simStep tm (w 0)
  have hstep : Cobham step :=
    (Cobham.comp1 (cobham_simStep tm) (Cobham.proj 0)).of_eq fun _ => rfl
  -- Bound on each register after `y.size` steps: `card State + 4 ^ (|input| + y.size + 2) + 4`.
  -- Since `|input| + 1 ≤ (inputClockBase x).size`, `4 ^ (|input| + y.size + 2)` is bounded by
  -- `4 * (2 ^ (inputClockBase x).size)^2 * (2 ^ y.size)^2`.
  let regBound : (Fin (k + 1) → ℕ) → ℕ := fun v =>
    let y := v 0
    let x := Fin.tail v
    let pIn := 2 ^ (inputClockBase x).size
    let pY := 2 ^ y.size
    Fintype.card State + 4 * (pIn * pIn) * (pY * pY) + 4
  have hregBound : Cobham regBound := by
    have hpIn : Cobham (fun v : Fin (k + 1) → ℕ => 2 ^ (inputClockBase (Fin.tail v)).size) :=
      Cobham.pow2Size (Cobham.reindex Cobham.inputClockBase_mem Fin.succ)
    have hpY : Cobham (fun v : Fin (k + 1) → ℕ => 2 ^ (v 0).size) :=
      Cobham.pow2Size (Cobham.proj 0)
    exact Cobham.add'
      (Cobham.add' (Cobham.const (Fintype.card State))
        (Cobham.mul' (Cobham.mul' (Cobham.const 4) (Cobham.mul' hpIn hpIn))
          (Cobham.mul' hpY hpY)))
      (Cobham.const 4)
  let B : (Fin (k + 1) → ℕ) → ℕ := fun v => packBound (numRegs m) (regBound v)
  have hB : Cobham B := Cobham.packBound_mem hregBound
  have hiter := Cobham.iterLen (k := k) (init := init) (step := step) (b := B)
    hinit hstep hB (fun y x => by
      have hrep := cfgCodeRep_iter tm (encPi encNat x) y.size
      have hstep_eq : (fun z => step (Fin.cons z x))^[y.size] (init x) =
          (simStep tm)^[y.size] (init x) := by
        congr 1
      rw [hstep_eq]
      refine (cfgCodeRep_code_le hrep).trans (packBound_mono ?_)
      change Fintype.card State + 4 ^ ((encPi encNat x).length + y.size + 2) + 4 ≤
        Fintype.card State + 4 * (2 ^ (inputClockBase x).size * 2 ^ (inputClockBase x).size) *
          (2 ^ y.size * 2 ^ y.size) + 4
      have hbase := size_inputClockBase_ge x
      have hpow_le : 4 ^ ((encPi encNat x).length + y.size + 2) ≤
          4 * (2 ^ (inputClockBase x).size * 2 ^ (inputClockBase x).size) *
            (2 ^ y.size * 2 ^ y.size) := by
        have h4 : 4 * (2 ^ (inputClockBase x).size * 2 ^ (inputClockBase x).size) *
            (2 ^ y.size * 2 ^ y.size) = 4 ^ ((inputClockBase x).size + y.size + 1) := by
          calc 4 * (2 ^ (inputClockBase x).size * 2 ^ (inputClockBase x).size) *
                (2 ^ y.size * 2 ^ y.size)
              = 2 ^ (2 * ((inputClockBase x).size + y.size + 1)) := by
                rw [show 2 * ((inputClockBase x).size + y.size + 1) =
                  2 + (inputClockBase x).size + (inputClockBase x).size + y.size + y.size by omega]
                simp only [Nat.pow_add]
                ring
            _ = (2 ^ 2) ^ ((inputClockBase x).size + y.size + 1) := by rw [← Nat.pow_mul]
            _ = 4 ^ ((inputClockBase x).size + y.size + 1) := rfl
        rw [h4]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      omega)
  let runArgs : Fin (k + 1) → (Fin k → ℕ) → ℕ :=
    Fin.cases clock (fun j x => x j)
  have hrunArgs : ∀ j, Cobham (runArgs j) := fun j =>
    Fin.cases hclock (fun j' => Cobham.proj j') j
  have hrun : Cobham (fun x : Fin k → ℕ => (simStep tm)^[(clock x).size] (init x)) := by
    refine (Cobham.comp hiter hrunArgs).of_eq fun x => ?_
    dsimp only
    have h0 : runArgs 0 x = clock x := rfl
    have htail : Fin.tail (fun j => runArgs j x) = x := by funext j; rfl
    rw [h0, htail]
    rfl
  have hout : Cobham (fun x : Fin k → ℕ =>
      decodeOutStack (unpackVec (r := numRegs m)
        ((simStep tm)^[(clock x).size] (init x)) (regOut m))) :=
    (Cobham.comp1 Cobham.decodeOutStack_mem (Cobham.unpackVec_mem hrun (regOut m))).of_eq
      fun _ => rfl
  refine hout.of_eq fun x => ?_
  have hT : t (encPi encNat x).length ≤ (clock x).size :=
    (hcd (encPi encNat x).length).trans (size_polyClock_ge c d x)
  have hcomp := htm x
  obtain ⟨u, hu_halt, hu_out⟩ := hcomp.1
  have hp_halt : (tm.runFrom (tm.initCfg (encPi encNat x)) (t (encPi encNat x).length)).Halted :=
    hcomp.2.1 (MultiTapeNTM.ComputationPath.ofDeterministic tm (encPi encNat x)
      (t (encPi encNat x).length)) le_rfl
  have hrun_eq : tm.runFrom (tm.initCfg (encPi encNat x)) (clock x).size =
      tm.runFrom (tm.initCfg (encPi encNat x)) u := by
    have h1 := tm.runFrom_eq_of_halt (tm.initCfg (encPi encNat x)) hT hp_halt
    rw [h1]
    rcases le_total u (t (encPi encNat x).length) with hle | hle
    · exact tm.runFrom_eq_of_halt _ hle hu_halt
    · exact (tm.runFrom_eq_of_halt _ hle hp_halt).symm
  have hrep := cfgCodeRep_iter tm (encPi encNat x) (clock x).size
  have hout_code : unpackVec (r := numRegs m) ((simStep tm)^[(clock x).size] (init x)) (regOut m) =
      encStack ((f x).bits.reverse.map some) := by
    rw [hrep.2.2.2.1, hrun_eq, hu_out, encNat_apply]
  rw [hout_code, decodeOutStack_bits]

/-- **Cobham's Theorem**: a function `f : (Fin k → ℕ) → ℕ` belongs to Cobham's function algebra
if and only if it is computable in polynomial time on a deterministic multi-tape Turing machine
with the standard binary tuple encoding `encPi encNat`. -/
theorem cobham_iff_computableInPolyTime {k : ℕ} (f : (Fin k → ℕ) → ℕ) :
    Cobham f ↔ ComputableInPolyTime f (encPi encNat) encNat :=
  ⟨Cobham.computableInPolyTime, Cobham.of_computableInPolyTime⟩

end Cslib.Logic.BoundedArithmetic

