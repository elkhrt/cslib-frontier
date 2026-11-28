/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.CompactEncoding
public import CslibFrontier.Computability.Circuit.StackProgramEncoding
public import CslibFrontier.Computability.Complexity.RangeAvoidance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.WordTransducers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truth-Table and Prefix Truth-Table Generators for Circuit Lower Bounds

This module defines the uniform prefix truth-table generator `evalPtt` (backed by compact circuit
encodings of length `compactLen s = 5 * s * Nat.log 2 s`) and the full exponential truth-table
generator `evalTt` (backed by Frandsen–Miltersen stack programs of length `2 ^ n - 1`), proves
that avoiding their ranges yields strict De Morgan circuit-size lower bounds, and establishes
explicit multi-tape Turing machine time and space bounds for both generators, all under standard
Lean axioms.

## Main definitions

* `CslibFrontier.Circuit.evalPttPrefix`: evaluates a compact-encoded circuit on the first `M` binary
  inputs of length `n`.
* `CslibFrontier.Circuit.evalPtt`: prefix truth-table generator mapping `{0, 1}^{compactLen s}` to
  `{0, 1}^{compactLen s + 1}`.
* `CslibFrontier.Circuit.evalTt`: full truth-table generator mapping `{0, 1}^{2 ^ n - 1}` stack
  programs to `{0, 1}^{2 ^ n}`.

## Main results

* `CslibFrontier.Circuit.evalPtt_avoid_implies_hard`: avoiding `evalPtt n s` implies circuit
  complexity strictly greater than `s` (for `12 ≤ n ≤ s` and `compactLen s + 1 ≤ 2 ^ n`).
* `CslibFrontier.Circuit.evalTt_avoid_implies_hard`: avoiding `evalTt n` implies circuit complexity
  strictly greater than `2 ^ n / n` (for `256 ≤ n`).
* `CslibFrontier.Circuit.computableInO_natAdd_linear`: linear-time binary addition on `encNat`.
* `CslibFrontier.Circuit.computableInO_fixedBits`: linear-time generation of `fixedBits n k`.
* `CslibFrontier.Circuit.computableInO_compactLen`: `O((log s + 1)^3)` computation of `compactLen
  s`.
* `CslibFrontier.Circuit.computableInO_evalPtt`: multi-tape TM evaluation of `evalPtt n s w` in
  time `O(s^3 (log s)^2)` on compact encodings of length `compactLen s` with `n ≤ s`.
* `CslibFrontier.Circuit.computableInO_evalTt`: multi-tape TM evaluation of `evalTt n w` in
  exponential time `2^{O(n)}` on length-`2 ^ n - 1` stack programs.
-/

namespace CslibFrontier.Circuit

open Cslib.Circuits Cslib.Circuits.Boolean CslibFrontier.Complexity Turing.MultiTapeTM

public section

/-! ### Prefix and full truth-table generators and hardness from avoidance -/

/-- Evaluate a compact circuit encoding `w` of size parameter `s` on the first `M` binary inputs of
length `n`. -/
@[expose] def evalPttPrefix (n s M : ℕ) (w : List Bool) : List Bool :=
  (List.range M).map fun k => evalCompactCircuit s w (fixedBits n k)

/-- **Prefix truth-table generator `PTT_{n,s}`**: maps a length-`compactLen s` bitstring to the
first `compactLen s + 1` entries of the truth table of the compact-encoded circuit. -/
@[expose] def evalPtt (n s : ℕ) (w : List Bool) : List Bool :=
  evalPttPrefix n s (compactLen s + 1) w

/-- **Full exponential truth-table generator `TT_n`**: maps a length-`(2 ^ n - 1)`
Frandsen–Miltersen stack program to its `2 ^ n`-bit truth table on `{0, 1}^n`. -/
@[expose] def evalTt (n : ℕ) (w : List Bool) : List Bool :=
  (List.range (2 ^ n)).map fun k => evalStackBits (stackWireWidth n) w (fixedBits n k)

/-- `evalPttPrefix n s M w` has exact bit length `M`. -/
@[simp] theorem length_evalPttPrefix (n s M : ℕ) (w : List Bool) :
    (evalPttPrefix n s M w).length = M := by
  simp [evalPttPrefix]

/-- Entrywise indexing of `evalPttPrefix`. -/
@[simp] theorem getElem_evalPttPrefix {n s M k : ℕ} (w : List Bool)
    (hk : k < (evalPttPrefix n s M w).length) :
    (evalPttPrefix n s M w)[k]'hk = evalCompactCircuit s w (fixedBits n k) := by
  simp [evalPttPrefix]

/-- `evalPtt n s w` has exact bit length `compactLen s + 1`. -/
@[simp] theorem length_evalPtt (n s : ℕ) (w : List Bool) :
    (evalPtt n s w).length = compactLen s + 1 :=
  length_evalPttPrefix n s (compactLen s + 1) w

/-- `evalTt n w` has exact bit length `2 ^ n`. -/
@[simp] theorem length_evalTt (n : ℕ) (w : List Bool) :
    (evalTt n w).length = 2 ^ n := by
  simp [evalTt]

/-- Entrywise evaluation of `evalPtt`. -/
theorem getD_evalPtt {n s k : ℕ} (w : List Bool) (hk : k < compactLen s + 1) :
    (evalPtt n s w).getD k false = evalCompactCircuit s w (fixedBits n k) := by
  simp [evalPtt, evalPttPrefix, List.getD_eq_getElem?_getD, hk]

/-- Entrywise evaluation of `evalTt`. -/
theorem getD_evalTt {n k : ℕ} (w : List Bool) (hk : k < 2 ^ n) :
    (evalTt n w).getD k false = evalStackBits (stackWireWidth n) w (fixedBits n k) := by
  simp [evalTt, List.getD_eq_getElem?_getD, hk]

/-- **Avoidance of `evalPtt` implies a circuit-size lower bound**: any string `f` avoiding the
range of `evalPtt n s` defines an `n`-input Boolean function of De Morgan circuit complexity
strictly greater than `s`. -/
theorem evalPtt_avoid_implies_hard {n s : ℕ} (hn : 12 ≤ n) (hns : n ≤ s)
    (hfit : compactLen s + 1 ≤ 2 ^ n) {f : List Bool}
    (hav : AvoidsMap (compactLen s) (compactLen s + 1) (evalPtt n s) f) :
    s < complexity Boolean.interpretation
      (single (fun x : Fin n → Bool => f.getD (natOfFixedBits (List.ofFn x)) false)) := by
  by_contra hle
  have hle' : complexity Boolean.interpretation
      (single (fun x : Fin n → Bool => f.getD (natOfFixedBits (List.ofFn x)) false)) ≤ s :=
    not_lt.mp hle
  obtain ⟨c, hc, hsize⟩ := exists_computes_size_eq_complexity (I := Boolean.interpretation)
    (f := single (fun x : Fin n → Bool => f.getD (natOfFixedBits (List.ofFn x)) false))
  have hcsize : c.size ≤ s := hsize.le.trans hle'
  let w := encodeCompactCircuit n s c
  apply hav.2 w (length_encodeCompactCircuit n s c)
  refine List.ext_getElem (by simp [hav.1]) fun k hk1 hk2 => ?_
  have hk_lt : k < compactLen s + 1 := by simpa using hk1
  have hk_pow : k < 2 ^ n := hk_lt.trans_le hfit
  let x : Fin n → Bool := fun i => Nat.testBit k i.val
  have hof : List.ofFn x = fixedBits n k := ofFn_testBit_eq_fixedBits n k
  have hnat : natOfFixedBits (List.ofFn x) = k := by
    rw [hof, natOfFixedBits_fixedBits hk_pow]
  have hev : (evalPtt n s w)[k]'hk1 = evalCompactCircuit s w (fixedBits n k) := by
    simp [evalPtt, evalPttPrefix]
  rw [hev, ← hof, evalCompactCircuit_encodeCompactCircuit (by omega) hns c hcsize x]
  have hcx := congrFun (hc x) 0
  rw [hcx, single_apply, hnat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2,
    Option.getD_some]

/-- **Avoidance of `evalTt` implies a near-maximum circuit-size lower bound**: for every `n ≥ 256`,
any length-`2 ^ n` string `f` avoiding the range of `evalTt n` defines an `n`-input Boolean function
of De Morgan circuit complexity strictly greater than `2 ^ n / n`. -/
theorem evalTt_avoid_implies_hard {n : ℕ} (hn : 256 ≤ n) {f : List Bool}
    (hav : AvoidsMap (2 ^ n - 1) (2 ^ n) (evalTt n) f) :
    2 ^ n / n < complexity Boolean.interpretation
      (single (fun x : Fin n → Bool => f.getD (natOfFixedBits (List.ofFn x)) false)) := by
  by_contra hle
  have hle' : complexity Boolean.interpretation
      (single (fun x : Fin n → Bool => f.getD (natOfFixedBits (List.ofFn x)) false)) ≤
      2 ^ n / n := not_lt.mp hle
  obtain ⟨c, hc, hsize⟩ := exists_computes_size_eq_complexity (I := Boolean.interpretation)
    (f := single (fun x : Fin n → Bool => f.getD (natOfFixedBits (List.ofFn x)) false))
  have hcsize : c.size ≤ 2 ^ n / n := hsize.le.trans hle'
  let w := encodeCircuitStack n c
  apply hav.2 w (length_encodeCircuitStack n c)
  refine List.ext_getElem (by simp [hav.1]) fun k hk1 hk2 => ?_
  have hk_pow : k < 2 ^ n := by simpa using hk1
  let x : Fin n → Bool := fun i => Nat.testBit k i.val
  have hof : List.ofFn x = fixedBits n k := ofFn_testBit_eq_fixedBits n k
  have hnat : natOfFixedBits (List.ofFn x) = k := by
    rw [hof, natOfFixedBits_fixedBits hk_pow]
  have hev : (evalTt n w)[k]'hk1 = evalStackBits (stackWireWidth n) w (fixedBits n k) := by
    simp [evalTt]
  rw [hev, ← hof, evalStackBits_encodeCircuitStack hn c hcsize x]
  have hcx := congrFun (hc x) 0
  rw [hcx, single_apply, hnat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2,
    Option.getD_some]

/-! ### Linear-time binary addition, `fixedBits`, and `compactLen` -/

private def addZipT : ZipTransducer Bool where
  q₀ := false
  step c p :=
    let a := p.1.getD false
    let b := p.2.getD false
    ((a && b) || (c && (a || b)), [Bool.xor (Bool.xor a b) c])
  final c := if c then [true] else []
  length_step_le _ _ := by simp
  length_final_le c := by cases c <;> simp

private lemma natOfFixedBits_addZipT_run (c : Bool) (u v : List Bool) :
    natOfFixedBits (addZipT.run c u v) =
      natOfFixedBits u + natOfFixedBits v + c.toNat := by
  induction u generalizing c v with
  | nil =>
    induction v generalizing c with
    | nil =>
      rw [ZipTransducer.run_nil_nil]
      cases c <;> decide
    | cons b v ihv =>
      rw [ZipTransducer.run_nil_cons]
      have hstep : addZipT.step c (none, some b) =
          (c && b, [Bool.xor b c]) := by cases c <;> cases b <;> rfl
      rw [hstep, List.singleton_append, natOfFixedBits_cons, natOfFixedBits_cons,
        natOfFixedBits_nil, ihv]
      cases c <;> cases b <;> simp [natOfFixedBits_nil]; omega
  | cons a u ihu =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      have hstep : addZipT.step c (some a, none) =
          (c && a, [Bool.xor a c]) := by cases c <;> cases a <;> rfl
      rw [hstep, List.singleton_append, natOfFixedBits_cons, natOfFixedBits_cons,
        natOfFixedBits_nil, ihu]
      cases c <;> cases a <;> simp [natOfFixedBits_nil]; omega
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      have hstep : addZipT.step c (some a, some b) =
          ((a && b) || (c && (a || b)), [Bool.xor (Bool.xor a b) c]) := rfl
      rw [hstep, List.singleton_append, natOfFixedBits_cons, natOfFixedBits_cons,
        natOfFixedBits_cons, ihu]
      cases c <;> cases a <;> cases b <;> simp <;> omega

private lemma natOfFixedBits_encNat (n : ℕ) : natOfFixedBits (encNat n) = n :=
  natOfFixedBits_bits n

private lemma stripTrailingFalse_eq_encNat_natOfFixedBits (l : List Bool) :
    stripTrailingFalse l = encNat (natOfFixedBits l) := by
  rw [encNat_apply, stripTrailingFalse_eq_bits_natOfFixedBits]

private lemma length_addZipT_run (c : Bool) (u v : List Bool) :
    (addZipT.run c u v).length ≤ u.length + v.length + 1 := by
  induction u generalizing c v with
  | nil =>
    induction v generalizing c with
    | nil =>
      rw [ZipTransducer.run_nil_nil]
      cases c <;> decide
    | cons b v ihv =>
      rw [ZipTransducer.run_nil_cons, List.length_append]
      have hstep : (addZipT.step c (none, some b)).2.length = 1 := rfl
      have := ihv (addZipT.step c (none, some b)).1
      simp only [List.length_nil, List.length_cons] at this ⊢
      omega
  | cons a u ihu =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil, List.length_append]
      have hstep : (addZipT.step c (some a, none)).2.length = 1 := rfl
      have := ihu (addZipT.step c (some a, none)).1 []
      simp only [List.length_nil, List.length_cons] at this ⊢
      omega
    | cons b v =>
      rw [ZipTransducer.run_cons_cons, List.length_append]
      have hstep : (addZipT.step c (some a, some b)).2.length = 1 := rfl
      have := ihu (addZipT.step c (some a, some b)).1 v
      simp only [List.length_cons] at this ⊢
      omega

/-- **Linear-time binary addition** on `encNat` via a single-pass ripple-carry zip transducer. -/
theorem computableInO_natAdd_linear :
    ComputableInO (fun p : ℕ × ℕ => p.1 + p.2) (encPair encNat encNat) encNat
      (fun p => (encNat p.1).length + (encNat p.2).length)
      (fun p => (encNat p.1).length + (encNat p.2).length) := by
  have htm : ComputableInTimeAndSpace (fun p : ℕ × ℕ => addZipT.run false (encNat p.1) (encNat p.2))
      (encPair encNat encNat) encBits
      (fun p => 3 * (frame (encNat p.1) ++ encNat p.2).length + 1)
      (fun p => (encNat p.1).length + 2) :=
    ⟨1, _, inferInstance, addZipT.toTM, fun p =>
      addZipT.computesInTimeAndSpace_toTM (encNat p.1) (encNat p.2)⟩
  have hraw : ComputableInO (fun p : ℕ × ℕ => addZipT.run false (encNat p.1) (encNat p.2))
      (encPair encNat encNat) encBits
      (fun p => (encNat p.1).length + (encNat p.2).length)
      (fun p => (encNat p.1).length + (encNat p.2).length) :=
    ComputableInO.of_bounds htm 16
      (fun p => by simp only [List.length_append, length_frame]; omega)
      (fun p => by omega)
      (fun p => by
        have hlen := length_addZipT_run false (encNat p.1) (encNat p.2)
        simp only [encBits_apply]; omega)
  have hstrip := computableInO_stripTrailingFalse.comp hraw
  refine (ComputableInO.of_enc_eq hstrip (g := fun p : ℕ × ℕ => p.1 + p.2) (encC := encNat)
    fun p => by
      simp only [Function.comp_apply, encBits_apply, stripTrailingFalse_eq_encNat_natOfFixedBits,
        natOfFixedBits_addZipT_run, natOfFixedBits_encNat, Bool.toNat_false, Nat.add_zero]).mono 16
    (fun p => by
      have hlen := length_addZipT_run false (encNat p.1) (encNat p.2)
      omega)
    (fun p => by
      have hlen := length_addZipT_run false (encNat p.1) (encNat p.2)
      omega)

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

private lemma fixedBits_eq_take_encNat (n k : ℕ) :
    fixedBits n k = ((encNat k) ++ List.replicate n false).take n := rfl

/-- **Linear-time generation of `fixedBits n k`** from `(1^n, k)`. -/
theorem computableInO_fixedBits :
    ComputableInO (fun p : ℕ × ℕ => fixedBits p.1 p.2) (encPair encUnary encNat) encBits
      (fun p => p.1 + (encNat p.2).length) (fun p => p.1 + (encNat p.2).length) := by
  have hn := ComputableInO.fst encUnary encNat
  have hk := ComputableInO.snd encUnary encNat
  have hzeros_u : ComputableInO (fun n : ℕ => List.replicate n false) encUnary encBits
      (fun n => n) (fun n => n) := by
    have hmap : ComputableInO (List.map fun _ : Bool => false) encBits encBits
        List.length List.length :=
      ComputableInO.of_bounds (ComputableInTimeAndSpace.map_bits fun _ => false) 8
        (fun _ => by omega) (fun _ => Nat.zero_le _) (fun l => by simp; omega)
    have h1 := hmap.of_encIn_eq (encD := encUnary) (fun k => List.replicate k true) (fun _ => rfl)
    refine (ComputableInO.of_enc_eq h1 (g := fun k => List.replicate k false) (encC := encBits)
      fun k => by simp [Function.comp_apply, encBits_apply]).mono 1
      (fun k => by simp) (fun k => by simp)
  have hzeros := hzeros_u.comp hn
  have hkBits : ComputableInO (fun p : ℕ × ℕ => encNat p.2) (encPair encUnary encNat) encBits
      (fun p => (encPair encUnary encNat p).length) (fun p => (encPair encUnary encNat p).length) :=
    ComputableInO.of_enc_eq hk (g := fun p => encNat p.2) (encC := encBits) fun _ => rfl
  have happ := hkBits.bitsAppend' hzeros
  have htake := (ComputableInDegree.bitsToList.inO_one.comp_linear happ).take' hn
  have hres := ComputableInDegree.listToBits.inO_one.comp_linear htake
  refine (ComputableInO.of_enc_eq hres (g := fun p : ℕ × ℕ => fixedBits p.1 p.2) (encC := encBits)
    fun p => by simp only [Function.comp_apply, encBits_apply, fixedBits_eq_take_encNat]).mono 32
    (fun p => ?_) (fun p => ?_) <;>
    · have hlenB : (encList encBool (encNat p.2 ++ List.replicate p.1 false)).length =
          3 * ((encNat p.2).length + p.1) := by
        have haux : ∀ l : List Bool, (encList encBool l).length = 3 * l.length := by
          intro l; induction l with
          | nil => simp [encList_nil]
          | cons a l ih =>
            rw [encList_cons, List.length_append, length_frame, encBool_apply,
              List.length_singleton, ih, List.length_cons]; omega
        rw [haux, List.length_append, List.length_replicate]
      simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate, hlenB]
      omega

private lemma length_encNat_eq_log_add_one {n : ℕ} (hn : 0 < n) :
    (encNat n).length = Nat.log 2 n + 1 := by
  have h1 := length_encNat_le_log_add_one n
  have h2 : n < 2 ^ (encNat n).length := by
    have := natOfFixedBits_lt_two_pow (encNat n)
    rwa [natOfFixedBits_encNat] at this
  have h3 := Nat.log_lt_of_lt_pow hn.ne' h2
  omega

/-- **Fast computation of `compactLen s = 5 * s * Nat.log 2 s`**: computable from `encNat s` in
time `O((Nat.log 2 s + 1)^3)` and space `O(Nat.log 2 s + 1)`. -/
theorem computableInO_compactLen :
    ComputableInO compactLen encNat encNat
      (fun s => (Nat.log 2 s + 1) ^ 3) (fun s => Nat.log 2 s + 1) := by
  have hlog : ComputableInO (fun s : ℕ => Nat.log 2 s) encNat encNat
      (fun s => (Nat.log 2 s + 1) ^ 2) (fun s => Nat.log 2 s + 1) := by
    have hid := ComputableInO.id' (encMid := encNat)
    have hbits : ComputableInO (fun s : ℕ => encNat s) encNat encBits
        (fun s => (encNat s).length) (fun s => (encNat s).length) :=
      ComputableInO.of_enc_eq hid (g := fun s => encNat s) (encC := encBits) fun _ => rfl
    have hlen := ComputableInO.lengthNat.comp hbits
    have hpred := ComputableInO.natPred.comp hlen
    refine (ComputableInO.of_enc_eq hpred (g := fun s => Nat.log 2 s) (encC := encNat) fun s => by
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · simp [encNat_apply]
      · simp only [Function.comp_apply]
        rw [length_encNat_eq_log_add_one hpos, Nat.add_sub_cancel]).mono 16
      (fun s => ?_) (fun s => ?_)
    · have h1 := length_encNat_le_log_add_one s
      have h2 : (encNat (encNat s).length).length ≤ (encNat s).length :=
        Universal.length_encNat_le _
      simp only [Function.comp_apply]
      nlinarith
    · have h1 := length_encNat_le_log_add_one s
      have h2 : (encNat (encNat s).length).length ≤ (encNat s).length :=
        Universal.length_encNat_le _
      simp only [Function.comp_apply]
      omega
  have h5s : ComputableInO (fun s : ℕ => 5 * s) encNat encNat
      (fun s => Nat.log 2 s + 1) (fun s => Nat.log 2 s + 1) := by
    have hid := ComputableInO.id' (encMid := encNat)
    have h2 := computableInO_natAdd_linear.comp (hid.prod hid)
    have h4 := computableInO_natAdd_linear.comp (h2.prod h2)
    have h5 := computableInO_natAdd_linear.comp (h4.prod hid)
    refine (ComputableInO.of_enc_eq h5 (g := fun s => 5 * s) (encC := encNat) fun s => by
      simp only [Function.comp_apply]; congr 1; ring).mono 32 (fun s => ?_) (fun s => ?_) <;>
      · have h1 := length_encNat_le_log_add_one s
        have h2l : (encNat (s + s)).length ≤ Nat.log 2 s + 2 := by
          have := length_encNat_le_log_add_one (s + s)
          rcases Nat.eq_zero_or_pos s with rfl | hpos
          · simp [encNat_apply]
          · have hl : Nat.log 2 (s + s) = Nat.log 2 s + 1 := by
              rw [show s + s = s * 2 by ring, Nat.log_mul_base (by decide) hpos.ne']
            omega
        have h4l : (encNat (s + s + (s + s))).length ≤ Nat.log 2 s + 3 := by
          have := length_encNat_le_log_add_one (s + s + (s + s))
          rcases Nat.eq_zero_or_pos s with rfl | hpos
          · simp [encNat_apply]
          · have hl : Nat.log 2 (s + s + (s + s)) = Nat.log 2 s + 2 := by
              rw [show s + s + (s + s) = s * 2 * 2 by ring,
                Nat.log_mul_base (by decide) (by omega), Nat.log_mul_base (by decide) hpos.ne']
            omega
        simp only [Function.comp_apply]; omega
  let step : ℕ × ℕ → ℕ × ℕ := fun st => (st.1 + st.2, st.2)
  have hstepO : ComputableInO step (encPair encNat encNat) (encPair encNat encNat)
      (fun st => (encNat st.1).length + (encNat st.2).length)
      (fun st => (encNat st.1).length + (encNat st.2).length) :=
    (computableInO_natAdd_linear.prod (ComputableInO.snd encNat encNat)).mono 8
      (fun st => by simp only [length_encPair]; omega)
      (fun st => by simp only [length_encPair]; omega)
  have hstep_iter : ∀ k (st : ℕ × ℕ), step^[k] st = (st.1 + k * st.2, st.2) := by
    intro k st
    induction k generalizing st with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, ih]
      simp only [step, Prod.mk.injEq, and_true]; ring
  have hinit := (ComputableInO.constZero (encIn := encNat) (encMid := encNat) 0).prod h5s
  have hbound_log : ∀ s k, k ≤ Nat.log 2 s →
      (encNat (k * (5 * s))).length ≤ 3 * (Nat.log 2 s + 1) + 4 := by
    intro s k hk
    rcases Nat.eq_zero_or_pos (k * (5 * s)) with h0 | hpos
    · simp [h0, encNat_apply]
    · have hle : k * (5 * s) < 2 ^ (3 * (Nat.log 2 s + 1) + 3) := by
        have hs_lt : s < 2 ^ (Nat.log 2 s + 1) :=
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
        have hk_lt : k < 2 ^ (Nat.log 2 s + 1) :=
          hk.trans_lt ((Nat.lt_succ_self _).trans_le (Nat.le_of_lt (Nat.lt_two_pow_self)))
        have h5_lt : 5 < 2 ^ 3 := by decide
        calc k * (5 * s) < 2 ^ (Nat.log 2 s + 1) * (2 ^ 3 * 2 ^ (Nat.log 2 s + 1)) :=
              Nat.mul_lt_mul'' hk_lt (Nat.mul_lt_mul'' h5_lt hs_lt)
          _ = 2 ^ (2 * (Nat.log 2 s + 1) + 3) := by rw [← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (3 * (Nat.log 2 s + 1) + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 := length_encNat_le_log_add_one (k * (5 * s))
      have h2 := Nat.log_lt_of_lt_pow hpos.ne' hle
      omega
  have h5s_len : ∀ s, (encNat (5 * s)).length ≤ Nat.log 2 s + 4 := by
    intro s
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · simp [encNat_apply]
    · have h1 := length_encNat_le_log_add_one (5 * s)
      have h2 : 5 * s < 2 ^ (Nat.log 2 s + 4) := by
        have hs := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
        have : 2 ^ (Nat.log 2 s + 4) = 8 * 2 ^ (Nat.log 2 s + 1) := by
          rw [show Nat.log 2 s + 4 = (Nat.log 2 s + 1) + 3 by omega, pow_add]; ring
        omega
      have := Nat.log_lt_of_lt_pow (by omega : 5 * s ≠ 0) h2
      omega
  have hiter := ComputableInO.iterate (encB := encPair encNat encNat) hlog hinit hstepO
    (R := fun s => 4 * (Nat.log 2 s + 1) + 8)
    (Q := fun s => 4 * (Nat.log 2 s + 1) + 8)
    (B := fun s => 10 * (Nat.log 2 s + 1) + 20)
    (fun s k hk => by
      simp only [hstep_iter, Nat.zero_add]
      have := hbound_log s k hk; have := h5s_len s; omega)
    (fun s k hk => by
      simp only [hstep_iter, Nat.zero_add]
      have := hbound_log s k hk; have := h5s_len s; omega)
    (fun s k hk => by
      simp only [length_encPair, hstep_iter, Nat.zero_add]
      have := hbound_log s k hk; have := h5s_len s; omega)
  have hres := (ComputableInO.fst encNat encNat).comp_linear hiter
  refine (ComputableInO.of_enc_eq hres (g := compactLen) (encC := encNat) fun s => by
    simp only [Function.comp_apply, hstep_iter, Nat.zero_add, mul_log_five_eq_compactLen]).mono 128
    (fun s => ?_) (fun s => ?_)
  · have h1 := length_encNat_le_log_add_one s
    have h2 : (encNat (Nat.log 2 s)).length ≤ Nat.log 2 s := Universal.length_encNat_le _
    have hsq : ((encNat (Nat.log 2 s)).length + 1) ^ 2 ≤ (Nat.log 2 s + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hcube : (Nat.log 2 s + 1) * (4 * (Nat.log 2 s + 1) + 8 +
        (10 * (Nat.log 2 s + 1) + 20) + ((encNat (Nat.log 2 s)).length + 1) ^ 2) ≤
        64 * (Nat.log 2 s + 1) ^ 3 := by
      have hinner : 4 * (Nat.log 2 s + 1) + 8 + (10 * (Nat.log 2 s + 1) + 20) +
          ((encNat (Nat.log 2 s)).length + 1) ^ 2 ≤ 64 * (Nat.log 2 s + 1) ^ 2 := by nlinarith
      calc _ ≤ (Nat.log 2 s + 1) * (64 * (Nat.log 2 s + 1) ^ 2) := Nat.mul_le_mul_left _ hinner
        _ = 64 * (Nat.log 2 s + 1) ^ 3 := by ring
    nlinarith
  · have h1 := length_encNat_le_log_add_one s
    have h2 : (encNat (Nat.log 2 s)).length ≤ Nat.log 2 s := Universal.length_encNat_le _
    omega

/-! ### Multi-tape Turing machine evaluation of `evalPtt` and `evalTt` -/

private abbrev PttLoopState : Type := ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ

private abbrev encPttLoopState : PttLoopState ↪ List Bool :=
  encPair (encPair (encPair encUnary encNat) (encPair encBits encBits)) encNat

private def pttLoopStep (st : PttLoopState) : PttLoopState :=
  let n := st.1.1.1
  let s := st.1.1.2
  let w := st.1.2.1
  let acc := st.1.2.2
  let k := st.2
  let b := evalCompactCircuit s w (fixedBits n k)
  (((n, s), (w, acc ++ [b])), k + 1)

private lemma iterate_pttLoopStep (m : ℕ) (n s : ℕ) (w acc : List Bool) (k : ℕ) :
    pttLoopStep^[m] (((n, s), (w, acc)), k) =
      (((n, s), (w, acc ++ (List.range m).map fun i =>
        evalCompactCircuit s w (fixedBits n (k + i)))), k + m) := by
  induction m generalizing acc k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, pttLoopStep, ih]
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      Nat.add_zero, List.append_assoc, List.singleton_append, Prod.mk.injEq, true_and]
    refine ⟨?_, by omega⟩
    congr 1; congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [show k + (i + 1) = k + 1 + i by omega]

private theorem computableInO_pttLoopStep :
    ComputableInO pttLoopStep encPttLoopState encPttLoopState
      (fun st => (st.1.1.2 + 1) * (st.1.2.1.length + (st.1.1.1 + st.1.1.2 + 1) *
        (Nat.log 2 st.1.1.2 + 1) + (Nat.log 2 st.1.1.2 + 1) ^ 2 + 1) +
        st.1.1.1 + st.1.2.2.length + (encNat st.2).length + 1)
      (fun st => st.1.2.1.length + st.1.2.2.length + st.1.1.1 + st.1.1.2 +
        (encNat st.2).length + 1) := by
  have h1 := ComputableInO.fst
    (encPair (encPair encUnary encNat) (encPair encBits encBits)) encNat
  have hk := ComputableInO.snd
    (encPair (encPair encUnary encNat) (encPair encBits encBits)) encNat
  have hns := (ComputableInO.fst (encPair encUnary encNat) (encPair encBits encBits)).comp_linear h1
  have hwa := (ComputableInO.snd (encPair encUnary encNat) (encPair encBits encBits)).comp_linear h1
  have hn := (ComputableInO.fst encUnary encNat).comp_linear hns
  have hs := (ComputableInO.snd encUnary encNat).comp_linear hns
  have hw := (ComputableInO.fst encBits encBits).comp_linear hwa
  have hacc := (ComputableInO.snd encBits encBits).comp_linear hwa
  have hfb := computableInO_fixedBits.comp (hn.prod hk)
  have hev := computableInO_evalCompactCircuit.comp (hs.prod (hw.prod hfb))
  have hbit : ComputableInO (fun b : Bool => [b]) encBool encBits
      (fun b => (encBool b).length) (fun b => (encBool b).length) :=
    (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBits) fun b => [b]).inO_one
  have hacc' := hacc.bitsAppend' (hbit.comp_linear hev)
  have h1c := ComputableInO.constZero (encIn := encPttLoopState) (encMid := encNat) 1
  have hk' := computableInO_natAdd_linear.comp (hk.prod h1c)
  refine (((hns.prod (hw.prod hacc')).prod hk').of_enc_eq
    (g := pttLoopStep) (encC := encPttLoopState) fun _ => rfl).mono 128
    (fun st => ?_) (fun st => ?_)
  · have hlenS := length_encNat_le_log_add_one st.1.1.2
    have hlogS : Nat.log 2 st.1.1.2 ≤ st.1.1.2 := Nat.log_le_self 2 _
    have h1l : (encNat 1).length = 1 := rfl
    simp only [Function.comp_apply, encPttLoopState, length_encPair, encUnary_apply,
      List.length_replicate, encBits_apply, length_fixedBits, h1l]
    have hprod : st.1.2.1.length + (st.1.1.1 + st.1.1.2 + 1) * (Nat.log 2 st.1.1.2 + 1) +
        (Nat.log 2 st.1.1.2 + 1) ^ 2 + 1 ≤
        (st.1.1.2 + 1) * (st.1.2.1.length + (st.1.1.1 + st.1.1.2 + 1) *
          (Nat.log 2 st.1.1.2 + 1) + (Nat.log 2 st.1.1.2 + 1) ^ 2 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hs_le : st.1.1.2 ≤ (st.1.1.1 + st.1.1.2 + 1) * (Nat.log 2 st.1.1.2 + 1) := by nlinarith
    omega
  · have hlenS := length_encNat_le_log_add_one st.1.1.2
    have hlogS : Nat.log 2 st.1.1.2 ≤ st.1.1.2 := Nat.log_le_self 2 _
    have h1l : (encNat 1).length = 1 := rfl
    simp only [Function.comp_apply, length_encPair, encUnary_apply,
      List.length_replicate, encBits_apply, length_fixedBits, h1l]
    omega

/-- **Multi-tape Turing machine evaluation of `evalPttPrefix`**: computes `evalPttPrefix n s M w`
from `((1^n, (s, M)), w)` in `O(M * s^2 log s)` time (for `|w| ≤ O(s log s)`, `n ≤ s`) and linear
space `O(M + |w| + n + s + 1)`. -/
theorem computableInO_evalPttPrefix :
    ComputableInO (fun p : (ℕ × ℕ × ℕ) × List Bool => evalPttPrefix p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair encNat encNat)) encBits) encBits
      (fun p => (p.1.2.2 + 1) *
        ((p.1.2.1 + 1) * (p.2.length + (p.1.1 + p.1.2.1 + 1) * (Nat.log 2 p.1.2.1 + 1) +
          (Nat.log 2 p.1.2.1 + 1) ^ 2 + 1) +
          p.1.1 + p.1.2.2 + (Nat.log 2 p.1.2.2 + 1) ^ 2 + 1))
      (fun p => p.1.2.2 + p.2.length + p.1.1 + p.1.2.1 + 1) := by
  let encIn := encPair (encPair encUnary (encPair encNat encNat)) encBits
  have h1 := ComputableInO.fst (encPair encUnary (encPair encNat encNat)) encBits
  have hw := ComputableInO.snd (encPair encUnary (encPair encNat encNat)) encBits
  have hn := (ComputableInO.fst encUnary (encPair encNat encNat)).comp_linear h1
  have hsm := (ComputableInO.snd encUnary (encPair encNat encNat)).comp_linear h1
  have hs := (ComputableInO.fst encNat encNat).comp_linear hsm
  have hM := (ComputableInO.snd encNat encNat).comp_linear hsm
  have hnil := ComputableInO.constZero (encIn := encIn) (encMid := encBits) ([] : List Bool)
  have h0 := ComputableInO.constZero (encIn := encIn) (encMid := encNat) 0
  have hinit := (((hn.prod hs).prod (hw.prod hnil)).prod h0)
  have hiter := ComputableInO.iterate (encB := encPttLoopState) hM hinit computableInO_pttLoopStep
    (R := fun p => (p.1.2.1 + 1) * (p.2.length + (p.1.1 + p.1.2.1 + 1) *
        (Nat.log 2 p.1.2.1 + 1) + (Nat.log 2 p.1.2.1 + 1) ^ 2 + 1) +
        p.1.1 + p.1.2.2 + (Nat.log 2 p.1.2.2 + 1) + 2)
    (Q := fun p => p.2.length + p.1.2.2 + p.1.1 + p.1.2.1 + (Nat.log 2 p.1.2.2 + 1) + 2)
    (B := fun p => 16 * (p.1.1 + p.1.2.1 + p.2.length + p.1.2.2) + 20)
    (fun p k hk => by
      simp only [Function.comp_apply, iterate_pttLoopStep, List.nil_append, List.length_map,
        List.length_range, Nat.zero_add] at hk ⊢
      have hkl : (encNat k).length ≤ Nat.log 2 p.1.2.2 + 1 :=
        (length_encNat_le_log_add_one k).trans (Nat.add_le_add_right (Nat.log_mono_right hk) 1)
      omega)
    (fun p k hk => by
      simp only [Function.comp_apply, iterate_pttLoopStep, List.nil_append, List.length_map,
        List.length_range, Nat.zero_add] at hk ⊢
      have hkl : (encNat k).length ≤ Nat.log 2 p.1.2.2 + 1 :=
        (length_encNat_le_log_add_one k).trans (Nat.add_le_add_right (Nat.log_mono_right hk) 1)
      omega)
    (fun p k hk => by
      simp only [Function.comp_apply, encPttLoopState, length_encPair, encUnary_apply,
        List.length_replicate, encBits_apply, iterate_pttLoopStep, List.nil_append,
        List.length_map, List.length_range, Nat.zero_add] at hk ⊢
      have hs1 := Universal.length_encNat_le p.1.2.1
      have hk1 := Universal.length_encNat_le k
      omega)
  have hproj : ComputableInO (fun st : PttLoopState => st.1.2.2) encPttLoopState encBits
      (fun st => (encPttLoopState st).length) (fun st => (encPttLoopState st).length) :=
    (ComputableInO.snd encBits encBits).comp_linear
      ((ComputableInO.snd (encPair encUnary encNat) (encPair encBits encBits)).comp_linear
        (ComputableInO.fst (encPair (encPair encUnary encNat) (encPair encBits encBits)) encNat))
  refine (ComputableInO.of_enc_eq (hproj.comp_linear hiter)
    (g := fun p : (ℕ × ℕ × ℕ) × List Bool => evalPttPrefix p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encC := encBits) fun p => by
      simp only [Function.comp_apply, iterate_pttLoopStep, List.nil_append, Nat.zero_add,
        evalPttPrefix]).mono 128 (fun p => ?_) (fun p => ?_)
  · have hMlen := length_encNat_le_log_add_one p.1.2.2
    have hSlen := Universal.length_encNat_le p.1.2.1
    have hMlog : Nat.log 2 p.1.2.2 ≤ p.1.2.2 := Nat.log_le_self 2 _
    have hsq : ((encNat p.1.2.2).length + 1) ^ 2 ≤ 4 * (Nat.log 2 p.1.2.2 + 1) ^ 2 := by nlinarith
    have h1 : p.1.2.1 ≤ (p.1.2.1 + 1) * (p.2.length + (p.1.1 + p.1.2.1 + 1) *
        (Nat.log 2 p.1.2.1 + 1) + (Nat.log 2 p.1.2.1 + 1) ^ 2 + 1) :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : p.2.length ≤ (p.1.2.1 + 1) * (p.2.length + (p.1.1 + p.1.2.1 + 1) *
        (Nat.log 2 p.1.2.1 + 1) + (Nat.log 2 p.1.2.1 + 1) ^ 2 + 1) :=
      (by omega : p.2.length ≤ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hinner : (p.1.2.1 + 1) * (p.2.length + (p.1.1 + p.1.2.1 + 1) * (Nat.log 2 p.1.2.1 + 1) +
        (Nat.log 2 p.1.2.1 + 1) ^ 2 + 1) + p.1.1 + p.1.2.2 + (Nat.log 2 p.1.2.2 + 1) + 2 +
        (16 * (p.1.1 + p.1.2.1 + p.2.length + p.1.2.2) + 20) + ((encNat p.1.2.2).length + 1) ^ 2 ≤
        48 * ((p.1.2.1 + 1) * (p.2.length + (p.1.1 + p.1.2.1 + 1) * (Nat.log 2 p.1.2.1 + 1) +
          (Nat.log 2 p.1.2.1 + 1) ^ 2 + 1) +
          p.1.1 + p.1.2.2 + (Nat.log 2 p.1.2.2 + 1) ^ 2 + 1) := by nlinarith
    have hmul := Nat.mul_le_mul_left (p.1.2.2 + 1) hinner
    have hbase : (p.1.2.1 + 1) * (p.2.length + (p.1.1 + p.1.2.1 + 1) * (Nat.log 2 p.1.2.1 + 1) +
        (Nat.log 2 p.1.2.1 + 1) ^ 2 + 1) + p.1.1 + p.1.2.2 + (Nat.log 2 p.1.2.2 + 1) ^ 2 + 1 ≤
        (p.1.2.2 + 1) * ((p.1.2.1 + 1) * (p.2.length + (p.1.1 + p.1.2.1 + 1) *
          (Nat.log 2 p.1.2.1 + 1) + (Nat.log 2 p.1.2.1 + 1) ^ 2 + 1) +
          p.1.1 + p.1.2.2 + (Nat.log 2 p.1.2.2 + 1) ^ 2 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    simp only [Function.comp_apply, encIn, length_encPair, encUnary_apply, List.length_replicate,
      encBits_apply] at hmul ⊢
    nlinarith
  · have hMlen := Universal.length_encNat_le p.1.2.2
    have hSlen := Universal.length_encNat_le p.1.2.1
    have hMlog : Nat.log 2 p.1.2.2 ≤ p.1.2.2 := Nat.log_le_self 2 _
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
      encBits_apply]
    omega

/-- **Multi-tape Turing machine evaluation of `evalPtt`**: computes `evalPtt n s w` from
`((1^n, s), w)` in time `O(s^3 (log s)^2)` (on compact encodings with `n ≤ s`) and space
`O(compactLen s + |w| + n + s + 1)`. -/
theorem computableInO_evalPtt :
    ComputableInO (fun p : (ℕ × ℕ) × List Bool => evalPtt p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encBits) encBits
      (fun p => (compactLen p.1.2 + 1) *
        ((p.1.2 + 1) * (p.2.length + (p.1.1 + p.1.2 + 1) * (Nat.log 2 p.1.2 + 1) +
          (Nat.log 2 p.1.2 + 1) ^ 2 + 1) +
          p.1.1 + compactLen p.1.2 + (Nat.log 2 (compactLen p.1.2 + 1) + 1) ^ 2 + 1))
      (fun p => compactLen p.1.2 + p.2.length + p.1.1 + p.1.2 + 1) := by
  let encIn := encPair (encPair encUnary encNat) encBits
  have h1 := ComputableInO.fst (encPair encUnary encNat) encBits
  have hw := ComputableInO.snd (encPair encUnary encNat) encBits
  have hn := (ComputableInO.fst encUnary encNat).comp_linear h1
  have hs := (ComputableInO.snd encUnary encNat).comp_linear h1
  have h1c := ComputableInO.constZero (encIn := encIn) (encMid := encNat) 1
  have hM := computableInO_natAdd_linear.comp ((computableInO_compactLen.comp hs).prod h1c)
  have harg := (hn.prod (hs.prod hM)).prod hw
  refine (ComputableInO.of_enc_eq (computableInO_evalPttPrefix.comp harg)
    (g := fun p : (ℕ × ℕ) × List Bool => evalPtt p.1.1 p.1.2 p.2) (encC := encBits) fun _ =>
      rfl).mono 64 (fun p => ?_) (fun p => ?_)
  · have hSlen := length_encNat_le_log_add_one p.1.2
    have hMlen := length_encNat_le_log_add_one (compactLen p.1.2 + 1)
    have hClen := length_encNat_le_log_add_one (compactLen p.1.2)
    have hlogC : Nat.log 2 (compactLen p.1.2) ≤ Nat.log 2 (compactLen p.1.2 + 1) :=
      Nat.log_mono_right (Nat.le_succ _)
    have hcube : (Nat.log 2 p.1.2 + 1) ^ 3 ≤
        (p.1.2 + 1) * ((Nat.log 2 p.1.2 + 1) ^ 2) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.log_le_self 2 p.1.2))
    have h1l : (encNat 1).length = 1 := rfl
    simp only [Function.comp_apply, encIn, length_encPair, encUnary_apply, List.length_replicate,
      encBits_apply, h1l]
    have hbig : (p.1.2 + 1) * (p.2.length + (p.1.1 + p.1.2 + 1) * (Nat.log 2 p.1.2 + 1) +
        (Nat.log 2 p.1.2 + 1) ^ 2 + 1) + p.1.1 + (compactLen p.1.2 + 1) +
        (Nat.log 2 (compactLen p.1.2 + 1) + 1) ^ 2 + 1 ≤
        2 * ((p.1.2 + 1) * (p.2.length + (p.1.1 + p.1.2 + 1) * (Nat.log 2 p.1.2 + 1) +
          (Nat.log 2 p.1.2 + 1) ^ 2 + 1) + p.1.1 + compactLen p.1.2 +
          (Nat.log 2 (compactLen p.1.2 + 1) + 1) ^ 2 + 1) := by omega
    have hmul : (compactLen p.1.2 + 1 + 1) * ((p.1.2 + 1) * (p.2.length + (p.1.1 + p.1.2 + 1) *
        (Nat.log 2 p.1.2 + 1) + (Nat.log 2 p.1.2 + 1) ^ 2 + 1) + p.1.1 + (compactLen p.1.2 + 1) +
        (Nat.log 2 (compactLen p.1.2 + 1) + 1) ^ 2 + 1) ≤
        4 * ((compactLen p.1.2 + 1) * ((p.1.2 + 1) * (p.2.length + (p.1.1 + p.1.2 + 1) *
          (Nat.log 2 p.1.2 + 1) + (Nat.log 2 p.1.2 + 1) ^ 2 + 1) + p.1.1 + compactLen p.1.2 +
          (Nat.log 2 (compactLen p.1.2 + 1) + 1) ^ 2 + 1)) := by
      have h2 : compactLen p.1.2 + 1 + 1 ≤ 2 * (compactLen p.1.2 + 1) := by omega
      calc _ ≤ (2 * (compactLen p.1.2 + 1)) * (2 * ((p.1.2 + 1) * (p.2.length +
            (p.1.1 + p.1.2 + 1) * (Nat.log 2 p.1.2 + 1) + (Nat.log 2 p.1.2 + 1) ^ 2 + 1) +
            p.1.1 + compactLen p.1.2 + (Nat.log 2 (compactLen p.1.2 + 1) + 1) ^ 2 + 1)) :=
            Nat.mul_le_mul h2 hbig
        _ = _ := by ring
    have hS : (Nat.log 2 p.1.2 + 1) ^ 3 ≤ (compactLen p.1.2 + 1) *
        ((p.1.2 + 1) * (p.2.length + (p.1.1 + p.1.2 + 1) * (Nat.log 2 p.1.2 + 1) +
          (Nat.log 2 p.1.2 + 1) ^ 2 + 1) + p.1.1 + compactLen p.1.2 +
          (Nat.log 2 (compactLen p.1.2 + 1) + 1) ^ 2 + 1) := by
      have hle1 : (Nat.log 2 p.1.2 + 1) ^ 3 ≤ (p.1.2 + 1) * (p.2.length +
          (p.1.1 + p.1.2 + 1) * (Nat.log 2 p.1.2 + 1) + (Nat.log 2 p.1.2 + 1) ^ 2 + 1) :=
        hcube.trans (Nat.mul_le_mul_left _ (by omega))
      exact hle1.trans ((by omega : _ ≤ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have hlogC2 : Nat.log 2 (compactLen p.1.2 + 1) + 1 ≤
        (Nat.log 2 (compactLen p.1.2 + 1) + 1) ^ 2 := by nlinarith
    have hlogC3 : Nat.log 2 (compactLen p.1.2 + 1) + 1 ≤ (compactLen p.1.2 + 1) *
        ((p.1.2 + 1) * (p.2.length + (p.1.1 + p.1.2 + 1) * (Nat.log 2 p.1.2 + 1) +
          (Nat.log 2 p.1.2 + 1) ^ 2 + 1) + p.1.1 + compactLen p.1.2 +
          (Nat.log 2 (compactLen p.1.2 + 1) + 1) ^ 2 + 1) :=
      (hlogC2.trans (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hp2 : p.2.length ≤ (compactLen p.1.2 + 1) *
        ((p.1.2 + 1) * (p.2.length + (p.1.1 + p.1.2 + 1) * (Nat.log 2 p.1.2 + 1) +
          (Nat.log 2 p.1.2 + 1) ^ 2 + 1) + p.1.1 + compactLen p.1.2 +
          (Nat.log 2 (compactLen p.1.2 + 1) + 1) ^ 2 + 1) := by
      have hle1 : p.2.length ≤ p.2.length + (p.1.1 + p.1.2 + 1) * (Nat.log 2 p.1.2 + 1) +
          (Nat.log 2 p.1.2 + 1) ^ 2 + 1 := by omega
      have hle2 : p.2.length ≤ (p.1.2 + 1) * (p.2.length + (p.1.1 + p.1.2 + 1) *
          (Nat.log 2 p.1.2 + 1) + (Nat.log 2 p.1.2 + 1) ^ 2 + 1) :=
        hle1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      exact (hle2.trans (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hp11 : p.1.1 ≤ (compactLen p.1.2 + 1) *
        ((p.1.2 + 1) * (p.2.length + (p.1.1 + p.1.2 + 1) * (Nat.log 2 p.1.2 + 1) +
          (Nat.log 2 p.1.2 + 1) ^ 2 + 1) + p.1.1 + compactLen p.1.2 +
          (Nat.log 2 (compactLen p.1.2 + 1) + 1) ^ 2 + 1) :=
      (by omega : p.1.1 ≤ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hlogS1 : Nat.log 2 p.1.2 + 1 ≤ (Nat.log 2 p.1.2 + 1) ^ 3 := by nlinarith
    omega
  · have hSlen := Universal.length_encNat_le p.1.2
    have hMlen := Universal.length_encNat_le (compactLen p.1.2 + 1)
    have hClen := Universal.length_encNat_le (compactLen p.1.2)
    have hlogS : Nat.log 2 p.1.2 ≤ p.1.2 := Nat.log_le_self 2 _
    have h1l : (encNat 1).length = 1 := rfl
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
      encBits_apply, h1l]
    omega

/-! ### Exponential-time multi-tape evaluation of `evalTt` -/

private lemma encNat_two_pow (n : ℕ) : encNat (2 ^ n) = List.replicate n false ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', encNat_apply, Nat.bit0_bits (2 ^ n) (by positivity), ← encNat_apply, ih,
      List.replicate_succ, List.cons_append]

private theorem computableInO_two_pow_encNat :
    ComputableInO (fun n : ℕ => 2 ^ n) encUnary encNat (fun n => n + 1) (fun n => n + 1) := by
  let hT : Transducer Bool Unit :=
    { q₀ := ()
      step _ _ := ((), [false])
      final _ := [true]
      length_step_le _ _ := by simp
      length_final_le _ := by simp }
  have hrun : ∀ n : ℕ, hT.run () (encUnary n) = encNat (2 ^ n) := by
    intro n
    rw [encNat_two_pow, encUnary_apply]
    induction n with
    | zero => rw [List.replicate_zero, Transducer.run_nil]; rfl
    | succ n ih =>
      rw [List.replicate_succ, Transducer.run_cons]
      change [false] ++ hT.run () (List.replicate n true) = _
      simp [ih, List.replicate_succ]
  refine ComputableInO.of_bounds
    (hT.computableInTimeAndSpace fun n => (hrun n).symm) 8
    (fun n => by simp [encUnary_apply]; omega)
    (fun _ => Nat.zero_le _)
    (fun n => by rw [encNat_two_pow]; simp; omega)

private theorem computableInO_stackWireWidth_unary :
    ComputableInO stackWireWidth encUnary encUnary
      (fun n => (2 ^ n + 1) * (n ^ 2 + 1)) (fun n => n + 1) := by
  -- Compute `2 ^ n / n` via `2 ^ n` steps of a `(q, r)` counter mod `n` (with `q = 0` for `n = 0`).
  let divStep : (ℕ × ℕ) × ℕ → (ℕ × ℕ) × ℕ := fun st =>
    if decide (st.1.2 + 1 = st.2) then ((st.1.1 + 1, 0), st.2) else ((st.1.1, st.1.2 + 1), st.2)
  have hdiv_iter : ∀ n m : ℕ, 0 < n →
      divStep^[m] ((0, 0), n) = ((m / n, m % n), n) := by
    intro n m hn
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [divStep]
      have hmod : m % n < n := Nat.mod_lt m hn
      by_cases h : m % n + 1 = n
      · simp only [h, decide_true, ↓reduceIte, Prod.mk.injEq, and_true]
        have hm : m + 1 = (m / n + 1) * n := by
          have := Nat.div_add_mod m n; nlinarith
        exact ⟨by rw [hm, Nat.mul_div_cancel _ hn], by rw [hm, Nat.mul_mod_left]⟩
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
        have hm : m + 1 = n * (m / n) + (m % n + 1) := by
          have := Nat.div_add_mod m n; omega
        have hlt : m % n + 1 < n := by omega
        exact ⟨by rw [hm, Nat.mul_add_div hn, Nat.div_eq_of_lt hlt, Nat.add_zero],
          by rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩
  let encD := encPair (encPair encNat encNat) encNat
  have hdivStepO : ComputableInO divStep encD encD
      (fun st => (encNat st.1.1).length + (encNat st.1.2).length + (encNat st.2).length + 1)
      (fun st => (encNat st.1.1).length + (encNat st.1.2).length + (encNat st.2).length + 1) := by
    have hqr := ComputableInO.fst (encPair encNat encNat) encNat
    have hn := ComputableInO.snd (encPair encNat encNat) encNat
    have hq := (ComputableInO.fst encNat encNat).comp_linear hqr
    have hr := (ComputableInO.snd encNat encNat).comp_linear hqr
    have h1 := ComputableInO.constZero (encIn := encD) (encMid := encNat) 1
    have h0 := ComputableInO.constZero (encIn := encD) (encMid := encNat) 0
    have hr1 := computableInO_natAdd_linear.comp (hr.prod h1)
    have hq1 := computableInO_natAdd_linear.comp (hq.prod h1)
    have hcond := (computableInO_eq_linear encNat).comp (hr1.prod hn)
    have hthen := (hq1.prod h0).prod hn
    have helse := (hq.prod hr1).prod hn
    refine (hcond.ite hthen helse).mono 64 (fun st => ?_) (fun st => ?_) <;>
      · have h1l : (encNat 1).length = 1 := rfl
        have hr1l : (encNat (st.1.2 + 1)).length ≤ (encNat st.1.2).length + 1 := by
          rcases Nat.eq_zero_or_pos st.1.2 with h0 | hp
          · simp [h0, encNat_apply]
          · rw [length_encNat_eq_log_add_one (by omega : 0 < st.1.2 + 1),
              length_encNat_eq_log_add_one hp]
            have hle : st.1.2 + 1 ≤ st.1.2 * 2 := by omega
            have := (Nat.log_mono_right hle).trans_eq (Nat.log_mul_base (by decide) hp.ne')
            omega
        simp only [Function.comp_apply, encD, length_encPair, h1l]
        split_ifs <;> omega
  have hlenNat : ComputableInO (fun n : ℕ => n) encUnary encNat
      (fun n => n + 1) (fun n => n + 1) := by
    have h1 := ComputableInO.lengthNat.of_encIn_eq (encD := encUnary)
      (fun n => List.replicate n true) (fun _ => rfl)
    refine (ComputableInO.of_enc_eq h1 (g := id) (encC := encNat) fun n => by
      simp [Function.comp_apply]).mono 2 (fun n => by simp; omega) (fun n => by simp; omega)
  have h0u := ComputableInO.constZero (encIn := encUnary) (encMid := encNat) 0
  have hinit := (h0u.prod h0u).prod hlenNat
  have hdiv_raw := ComputableInO.iterate (encB := encD) computableInO_two_pow_encNat hinit hdivStepO
    (R := fun n => 3 * (n + 1) + 4)
    (Q := fun n => 3 * (n + 1) + 4)
    (B := fun n => 12 * (n + 1) + 20)
    (fun n k hk => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hstep0 : ∀ m, divStep^[m] ((0, 0), 0) = ((0, m), 0) := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply', ih]; simp [divStep]
        rw [hstep0]
        have hk1 : k ≤ 1 := by simpa using hk
        have : k.bits.length ≤ 1 := by interval_cases k <;> decide
        simp [encNat_apply]; omega
      · rw [hdiv_iter n k hn]
        have hq : (encNat (k / n)).length ≤ n + 1 :=
          (length_encNat_le_log_add_one _).trans (Nat.add_le_add_right
            (Nat.log_mono_right ((Nat.div_le_self k n).trans hk) |>.trans_eq
              (Nat.log_pow (by decide) n)) 1)
        have hr : (encNat (k % n)).length ≤ n + 1 :=
          (length_encNat_le_log_add_one _).trans (Nat.add_le_add_right
            (Nat.log_mono_right ((Nat.mod_lt k hn).le.trans (Nat.le_of_lt Nat.lt_two_pow_self))
              |>.trans_eq (Nat.log_pow (by decide) n)) 1)
        have hn1 : (encNat n).length ≤ n + 1 :=
          (Universal.length_encNat_le n).trans (Nat.le_succ n)
        dsimp only; omega)
    (fun n k hk => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hstep0 : ∀ m, divStep^[m] ((0, 0), 0) = ((0, m), 0) := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply', ih]; simp [divStep]
        rw [hstep0]
        have hk1 : k ≤ 1 := by simpa using hk
        have : k.bits.length ≤ 1 := by interval_cases k <;> decide
        simp [encNat_apply]; omega
      · rw [hdiv_iter n k hn]
        have hq : (encNat (k / n)).length ≤ n + 1 :=
          (length_encNat_le_log_add_one _).trans (Nat.add_le_add_right
            (Nat.log_mono_right ((Nat.div_le_self k n).trans hk) |>.trans_eq
              (Nat.log_pow (by decide) n)) 1)
        have hr : (encNat (k % n)).length ≤ n + 1 :=
          (length_encNat_le_log_add_one _).trans (Nat.add_le_add_right
            (Nat.log_mono_right ((Nat.mod_lt k hn).le.trans (Nat.le_of_lt Nat.lt_two_pow_self))
              |>.trans_eq (Nat.log_pow (by decide) n)) 1)
        have hn1 : (encNat n).length ≤ n + 1 :=
          (Universal.length_encNat_le n).trans (Nat.le_succ n)
        dsimp only; omega)
    (fun n k hk => by
      simp only [encD, length_encPair] at hk ⊢
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hstep0 : ∀ m, divStep^[m] ((0, 0), 0) = ((0, m), 0) := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply', ih]; simp [divStep]
        rw [hstep0]
        have hk1 : k ≤ 1 := by simpa using hk
        have : k.bits.length ≤ 1 := by interval_cases k <;> decide
        simp [encNat_apply]; omega
      · rw [hdiv_iter n k hn]
        have hq : (encNat (k / n)).length ≤ n + 1 :=
          (length_encNat_le_log_add_one _).trans (Nat.add_le_add_right
            (Nat.log_mono_right ((Nat.div_le_self k n).trans hk) |>.trans_eq
              (Nat.log_pow (by decide) n)) 1)
        have hr : (encNat (k % n)).length ≤ n + 1 :=
          (length_encNat_le_log_add_one _).trans (Nat.add_le_add_right
            (Nat.log_mono_right ((Nat.mod_lt k hn).le.trans (Nat.le_of_lt Nat.lt_two_pow_self))
              |>.trans_eq (Nat.log_pow (by decide) n)) 1)
        have hn1 : (encNat n).length ≤ n + 1 :=
          (Universal.length_encNat_le n).trans (Nat.le_succ n)
        dsimp only; omega)
  have hq_out : ComputableInO (fun n : ℕ => 2 ^ n / n) encUnary encNat
      (fun n => (2 ^ n + 1) * (n ^ 2 + 1)) (fun n => n + 1) := by
    have hproj := (ComputableInO.fst encNat encNat).comp_linear
      ((ComputableInO.fst (encPair encNat encNat) encNat).comp_linear hdiv_raw)
    refine (ComputableInO.of_enc_eq hproj (g := fun n => 2 ^ n / n) (encC := encNat) fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [divStep]
      · simp [Function.comp_apply, hdiv_iter n (2 ^ n) hn]).mono 128 (fun n => ?_) (fun n => ?_)
    · have h2l : (encNat (2 ^ n)).length = n + 1 := by rw [encNat_two_pow]; simp
      simp only [encUnary_apply, List.length_replicate, h2l]
      have hinner : 3 * (n + 1) + 4 + (12 * (n + 1) + 20) + (n + 1 + 1) ^ 2 ≤
          64 * (n ^ 2 + 1) := by nlinarith
      have hmul := Nat.mul_le_mul_left (2 ^ n + 1) hinner
      have hpow1 : n ^ 2 + 1 ≤ (2 ^ n + 1) * (n ^ 2 + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      nlinarith
    · have h2l : (encNat (2 ^ n)).length = n + 1 := by rw [encNat_two_pow]; simp
      rw [h2l]; omega
  have hsum := computableInO_natAdd_linear.comp (hlenNat.prod hq_out)
  have hpred := ComputableInO.natPred.comp hsum
  have hlenU : ComputableInO (fun k : ℕ => (encNat k).length) encNat encUnary
      (fun k => (encNat k).length + 1) (fun k => (encNat k).length + 1) := by
    have h1 : ComputableInO List.length encBits encUnary List.length List.length :=
      ComputableInO.of_bounds ComputableInTimeAndSpace.length_bits 8
        (fun _ => by omega) (fun _ => Nat.zero_le _)
        (fun l => by simp [encUnary_apply]; omega)
    exact (h1.of_encIn_eq (encD := encNat) (fun k => encNat k) (fun _ => rfl)).mono 2
      (fun _ => by dsimp only [Function.comp_apply]; omega)
      (fun _ => by dsimp only [Function.comp_apply]; omega)
  have hclog_pos := hlenU.comp hpred
  have hle1 : ComputableInO (fun k : ℕ => decide (k ≤ 1)) encNat encBool
      (fun k => (encNat k).length + 1) (fun k => (encNat k).length + 1) := by
    have h1 := computableInO_natLe_linear.comp
      ((ComputableInO.id' (encMid := encNat)).prod
        (ComputableInO.constZero (encIn := encNat) (encMid := encNat) 1))
    refine h1.mono 8 (fun k => ?_) (fun k => ?_) <;>
      · have h1l : (encNat 1).length = 1 := rfl
        simp only [h1l]; omega
  have hsw := (hle1.comp hsum).ite
    (ComputableInO.constZero (encIn := encUnary) (encMid := encUnary) 0) hclog_pos
  refine (ComputableInO.of_enc_eq hsw (g := stackWireWidth) (encC := encUnary) fun n => by
    simp only [Function.comp_apply, stackWireWidth_eq_ite_length_bits, encNat_apply,
      decide_eq_true_eq]).mono 64
    (fun n => ?_) (fun n => ?_)
  · have hsum_le : (encNat (n + 2 ^ n / n)).length ≤ n + 2 := by
      have h1 := length_encNat_le_log_add_one (n + 2 ^ n / n)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [encNat_apply]
      · have hle : n + 2 ^ n / n ≤ 2 ^ (n + 1) := by
          have : 2 ^ n / n ≤ 2 ^ n := Nat.div_le_self _ _
          have : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
          rw [pow_succ']; omega
        have := (Nat.log_mono_right hle).trans_eq (Nat.log_pow (by decide) (n + 1))
        omega
    have hpred_le : (encNat (n + 2 ^ n / n - 1)).length ≤ n + 2 :=
      (length_encNat_le_log_add_one _).trans
        (Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le _ _)) 1) |>.trans (by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · have hle : n + 2 ^ n / n ≤ 2 ^ (n + 1) := by
              have : 2 ^ n / n ≤ 2 ^ n := Nat.div_le_self _ _
              have : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
              rw [pow_succ']; omega
            have := (Nat.log_mono_right hle).trans_eq (Nat.log_pow (by decide) (n + 1))
            omega)
    have hn_le : (encNat n).length ≤ n := Universal.length_encNat_le n
    have hq_le : (encNat (2 ^ n / n)).length ≤ n + 1 := by
      have h1 := length_encNat_le_log_add_one (2 ^ n / n)
      have := (Nat.log_mono_right (Nat.div_le_self (2 ^ n) n)).trans_eq (Nat.log_pow (by decide) n)
      omega
    have hsq : ((encNat (n + 2 ^ n / n)).length + 1) ^ 2 ≤ 16 * (n ^ 2 + 1) :=
      (Nat.pow_le_pow_left (by omega : (encNat (n + 2 ^ n / n)).length + 1 ≤ n + 3) 2).trans
        (by nlinarith)
    have hpow1 : 1 ≤ 2 ^ n + 1 := Nat.succ_pos _
    have hn2_le : n ^ 2 + 1 ≤ (2 ^ n + 1) * (n ^ 2 + 1) := Nat.le_mul_of_pos_left _ hpow1
    simp only [Function.comp_apply, encUnary_apply, List.length_replicate]
    split_ifs <;> nlinarith
  · have hsum_le : (encNat (n + 2 ^ n / n)).length ≤ n + 2 := by
      have h1 := length_encNat_le_log_add_one (n + 2 ^ n / n)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [encNat_apply]
      · have hle : n + 2 ^ n / n ≤ 2 ^ (n + 1) := by
          have : 2 ^ n / n ≤ 2 ^ n := Nat.div_le_self _ _
          have : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
          rw [pow_succ']; omega
        have := (Nat.log_mono_right hle).trans_eq (Nat.log_pow (by decide) (n + 1))
        omega
    have hpred_le : (encNat (n + 2 ^ n / n - 1)).length ≤ n + 2 := by
      have h1 := length_encNat_le_log_add_one (n + 2 ^ n / n - 1)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [encNat_apply]
      · have hle : n + 2 ^ n / n - 1 ≤ 2 ^ (n + 1) := by
          have : 2 ^ n / n ≤ 2 ^ n := Nat.div_le_self _ _
          have : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
          rw [pow_succ']; omega
        have := (Nat.log_mono_right hle).trans_eq (Nat.log_pow (by decide) (n + 1))
        omega
    have hn_le : (encNat n).length ≤ n := Universal.length_encNat_le n
    have hq_le : (encNat (2 ^ n / n)).length ≤ n + 1 := by
      have h1 := length_encNat_le_log_add_one (2 ^ n / n)
      have := (Nat.log_mono_right (Nat.div_le_self (2 ^ n) n)).trans_eq (Nat.log_pow (by decide) n)
      omega
    simp only [Function.comp_apply]
    split_ifs <;> omega

private abbrev TtLoopState : Type := ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ

private abbrev encTtLoopState : TtLoopState ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) (encPair encBits encBits)) encNat

private def ttLoopStep (st : TtLoopState) : TtLoopState :=
  let n := st.1.1.1
  let b := st.1.1.2
  let w := st.1.2.1
  let acc := st.1.2.2
  let k := st.2
  (((n, b), (w, acc ++ [evalStackBits b w (fixedBits n k)])), k + 1)

private lemma iterate_ttLoopStep (m : ℕ) (n b : ℕ) (w acc : List Bool) (k : ℕ) :
    ttLoopStep^[m] (((n, b), (w, acc)), k) =
      (((n, b), (w, acc ++ (List.range m).map fun i =>
        evalStackBits b w (fixedBits n (k + i)))), k + m) := by
  induction m generalizing acc k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ttLoopStep, ih]
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      Nat.add_zero, List.append_assoc, List.singleton_append, Prod.mk.injEq, true_and]
    refine ⟨?_, by omega⟩
    congr 1; congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [show k + (i + 1) = k + 1 + i by omega]

private theorem computableInO_ttLoopStep :
    ComputableInO ttLoopStep encTtLoopState encTtLoopState
      (fun st => (st.1.2.1.length + 1) * (st.1.2.1.length +
        (st.1.1.1 + st.1.2.1.length + 1) * (st.1.1.2 + 1) +
        (Nat.log 2 st.1.2.1.length + 1) ^ 2 + 1) +
        st.1.1.1 + st.1.1.2 + st.1.2.2.length + (encNat st.2).length + 1)
      (fun st => st.1.2.1.length + st.1.2.2.length + st.1.1.1 + st.1.1.2 +
        (encNat st.2).length + 1) := by
  have h1 := ComputableInO.fst
    (encPair (encPair encUnary encUnary) (encPair encBits encBits)) encNat
  have hk := ComputableInO.snd
    (encPair (encPair encUnary encUnary) (encPair encBits encBits)) encNat
  have hnb := (ComputableInO.fst (encPair encUnary encUnary) (encPair encBits encBits)).comp_linear
    h1
  have hwa := (ComputableInO.snd (encPair encUnary encUnary) (encPair encBits encBits)).comp_linear
    h1
  have hn := (ComputableInO.fst encUnary encUnary).comp_linear hnb
  have hb := (ComputableInO.snd encUnary encUnary).comp_linear hnb
  have hw := (ComputableInO.fst encBits encBits).comp_linear hwa
  have hacc := (ComputableInO.snd encBits encBits).comp_linear hwa
  have hfb := computableInO_fixedBits.comp (hn.prod hk)
  have hev := computableInO_evalStackBits.comp (hb.prod (hw.prod hfb))
  have hbit : ComputableInO (fun b : Bool => [b]) encBool encBits
      (fun b => (encBool b).length) (fun b => (encBool b).length) :=
    (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBits) fun b => [b]).inO_one
  have hacc' := hacc.bitsAppend' (hbit.comp_linear hev)
  have h1c := ComputableInO.constZero (encIn := encTtLoopState) (encMid := encNat) 1
  have hk' := computableInO_natAdd_linear.comp (hk.prod h1c)
  refine (((hnb.prod (hw.prod hacc')).prod hk').of_enc_eq
    (g := ttLoopStep) (encC := encTtLoopState) fun _ => rfl).mono 128
    (fun st => ?_) (fun st => ?_)
  · have h1l : (encNat 1).length = 1 := rfl
    simp only [Function.comp_apply, encTtLoopState, length_encPair, encUnary_apply,
      List.length_replicate, encBits_apply, length_fixedBits, h1l]
    have hw_le : st.1.2.1.length ≤ (st.1.2.1.length + 1) * (st.1.2.1.length +
        (st.1.1.1 + st.1.2.1.length + 1) * (st.1.1.2 + 1) +
        (Nat.log 2 st.1.2.1.length + 1) ^ 2 + 1) :=
      (by omega : st.1.2.1.length ≤ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega
  · have h1l : (encNat 1).length = 1 := rfl
    simp only [Function.comp_apply, length_encPair, encUnary_apply,
      List.length_replicate, encBits_apply, length_fixedBits, h1l]
    omega

/-- **Exponential-time multi-tape Turing machine evaluation of `evalTt`**: computes `evalTt n w`
from `(1^n, w)` in time `2^{O(n)}` (on length-`2 ^ n - 1` stack programs) and space
`O(2 ^ n + |w| + n + 1)`. -/
theorem computableInO_evalTt :
    ComputableInO (fun p : ℕ × List Bool => evalTt p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => (2 ^ p.1 + 1) *
        ((p.2.length + 1) * (p.2.length + (p.1 + p.2.length + 1) * (p.1 + 2) +
          (Nat.log 2 p.2.length + 1) ^ 2 + 1) + 2 ^ p.1 + p.1 ^ 2 + 1))
      (fun p => 2 ^ p.1 + p.2.length + p.1 + 1) := by
  have hn := ComputableInO.fst encUnary encBits
  have hw := ComputableInO.snd encUnary encBits
  have hb := computableInO_stackWireWidth_unary.comp hn
  have hM := computableInO_two_pow_encNat.comp hn
  have hnil := ComputableInO.constZero (encIn := encPair encUnary encBits) (encMid := encBits)
    ([] : List Bool)
  have h0 := ComputableInO.constZero (encIn := encPair encUnary encBits) (encMid := encNat) 0
  have hinit := ((hn.prod hb).prod (hw.prod hnil)).prod h0
  have hiter := ComputableInO.iterate (encB := encTtLoopState) hM hinit computableInO_ttLoopStep
    (R := fun p => (p.2.length + 1) * (p.2.length + (p.1 + p.2.length + 1) * (p.1 + 2) +
        (Nat.log 2 p.2.length + 1) ^ 2 + 1) + 2 ^ p.1 + 3 * p.1 + 4)
    (Q := fun p => p.2.length + 2 ^ p.1 + 3 * p.1 + 4)
    (B := fun p => 16 * (p.1 + p.2.length + 2 ^ p.1) + 32)
    (fun p k hk => by
      simp only [Function.comp_apply, iterate_ttLoopStep, List.nil_append, List.length_map,
        List.length_range, Nat.zero_add] at hk ⊢
      have hsw := stackWireWidth_le p.1
      have hkl : (encNat k).length ≤ p.1 + 1 :=
        (length_encNat_le_log_add_one k).trans (Nat.add_le_add_right
          ((Nat.log_mono_right hk).trans_eq (Nat.log_pow (by decide) p.1)) 1)
      have hmul : (p.1 + p.2.length + 1) * (stackWireWidth p.1 + 1) ≤
          (p.1 + p.2.length + 1) * (p.1 + 2) := Nat.mul_le_mul_left _ (by omega)
      have hmul2 : (p.2.length + 1) * (p.2.length + (p.1 + p.2.length + 1) *
          (stackWireWidth p.1 + 1) + (Nat.log 2 p.2.length + 1) ^ 2 + 1) ≤
          (p.2.length + 1) * (p.2.length + (p.1 + p.2.length + 1) * (p.1 + 2) +
            (Nat.log 2 p.2.length + 1) ^ 2 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega)
    (fun p k hk => by
      simp only [Function.comp_apply, iterate_ttLoopStep, List.nil_append, List.length_map,
        List.length_range, Nat.zero_add] at hk ⊢
      have hsw := stackWireWidth_le p.1
      have hkl : (encNat k).length ≤ p.1 + 1 :=
        (length_encNat_le_log_add_one k).trans (Nat.add_le_add_right
          ((Nat.log_mono_right hk).trans_eq (Nat.log_pow (by decide) p.1)) 1)
      omega)
    (fun p k hk => by
      simp only [Function.comp_apply, encTtLoopState, length_encPair, encUnary_apply,
        List.length_replicate, encBits_apply, iterate_ttLoopStep, List.nil_append,
        List.length_map, List.length_range, Nat.zero_add] at hk ⊢
      have hsw := stackWireWidth_le p.1
      have hkl : (encNat k).length ≤ p.1 + 1 :=
        (length_encNat_le_log_add_one k).trans (Nat.add_le_add_right
          ((Nat.log_mono_right hk).trans_eq (Nat.log_pow (by decide) p.1)) 1)
      omega)
  have hproj : ComputableInO (fun st : TtLoopState => st.1.2.2) encTtLoopState encBits
      (fun st => (encTtLoopState st).length) (fun st => (encTtLoopState st).length) :=
    (ComputableInO.snd encBits encBits).comp_linear
      ((ComputableInO.snd (encPair encUnary encUnary) (encPair encBits encBits)).comp_linear
        (ComputableInO.fst (encPair (encPair encUnary encUnary) (encPair encBits encBits)) encNat))
  refine (ComputableInO.of_enc_eq (hproj.comp_linear hiter)
    (g := fun p : ℕ × List Bool => evalTt p.1 p.2) (encC := encBits) fun p => by
      simp only [Function.comp_apply, iterate_ttLoopStep, List.nil_append, Nat.zero_add,
        evalTt]).mono 256 (fun p => ?_) (fun p => ?_)
  · have h2l : (encNat (2 ^ p.1)).length = p.1 + 1 := by rw [encNat_two_pow]; simp
    have hsw := stackWireWidth_le p.1
    have h2pos : 0 ≤ 2 ^ p.1 := Nat.zero_le _
    have hsq : (p.1 + 1 + 1) ^ 2 ≤ 8 * (p.1 ^ 2 + 1) := by nlinarith
    have hp1 : p.1 ≤ p.1 ^ 2 + 1 := by nlinarith
    have hw_le : p.2.length ≤ (p.2.length + 1) * (p.2.length + (p.1 + p.2.length + 1) *
        (p.1 + 2) + (Nat.log 2 p.2.length + 1) ^ 2 + 1) :=
      (by omega : p.2.length ≤ p.2.length + (p.1 + p.2.length + 1) * (p.1 + 2) +
        (Nat.log 2 p.2.length + 1) ^ 2 + 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hinner : (p.2.length + 1) * (p.2.length + (p.1 + p.2.length + 1) * (p.1 + 2) +
        (Nat.log 2 p.2.length + 1) ^ 2 + 1) + 2 ^ p.1 + 3 * p.1 + 4 +
        (16 * (p.1 + p.2.length + 2 ^ p.1) + 32) + (p.1 + 1 + 1) ^ 2 ≤
        128 * ((p.2.length + 1) * (p.2.length + (p.1 + p.2.length + 1) * (p.1 + 2) +
          (Nat.log 2 p.2.length + 1) ^ 2 + 1) + 2 ^ p.1 + p.1 ^ 2 + 1) := by omega
    have hmul : (2 ^ p.1 + 1) * ((p.2.length + 1) * (p.2.length + (p.1 + p.2.length + 1) *
        (p.1 + 2) + (Nat.log 2 p.2.length + 1) ^ 2 + 1) + 2 ^ p.1 + 3 * p.1 + 4 +
        (16 * (p.1 + p.2.length + 2 ^ p.1) + 32) + (p.1 + 1 + 1) ^ 2) ≤
        128 * ((2 ^ p.1 + 1) * ((p.2.length + 1) * (p.2.length + (p.1 + p.2.length + 1) *
          (p.1 + 2) + (Nat.log 2 p.2.length + 1) ^ 2 + 1) + 2 ^ p.1 + p.1 ^ 2 + 1)) := by
      have h := Nat.mul_le_mul_left (2 ^ p.1 + 1) hinner
      rwa [mul_left_comm] at h
    have hhb : (2 ^ p.1 + 1) * (p.1 ^ 2 + 1) ≤ (2 ^ p.1 + 1) *
        ((p.2.length + 1) * (p.2.length + (p.1 + p.2.length + 1) * (p.1 + 2) +
          (Nat.log 2 p.2.length + 1) ^ 2 + 1) + 2 ^ p.1 + p.1 ^ 2 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hbase : (p.2.length + 1) * (p.2.length + (p.1 + p.2.length + 1) * (p.1 + 2) +
        (Nat.log 2 p.2.length + 1) ^ 2 + 1) + 2 ^ p.1 + p.1 ^ 2 + 1 ≤
        (2 ^ p.1 + 1) * ((p.2.length + 1) * (p.2.length + (p.1 + p.2.length + 1) * (p.1 + 2) +
          (Nat.log 2 p.2.length + 1) ^ 2 + 1) + 2 ^ p.1 + p.1 ^ 2 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
      encBits_apply, h2l]
    omega
  · have h2l : (encNat (2 ^ p.1)).length = p.1 + 1 := by rw [encNat_two_pow]; simp
    have hsw := stackWireWidth_le p.1
    have h2pos : 0 ≤ 2 ^ p.1 := Nat.zero_le _
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
      encBits_apply, h2l]
    omega

end

end CslibFrontier.Circuit
