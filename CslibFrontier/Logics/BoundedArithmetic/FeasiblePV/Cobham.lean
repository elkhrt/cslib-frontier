/-
Copyright (c) 2026 Lean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Foundations.Data.Nat.BinarySize
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cobham's Function Algebra and Polynomial-Time Soundness

This module formalizes Cobham's characterization of polynomial-time computable functions on the
natural numbers via limited recursion on notation (`Cslib.Logic.BoundedArithmetic.Cobham`).

A function `f : (Fin k → ℕ) → ℕ` belongs to Cobham's algebra when it is generated from zero,
coordinate projections, the binary successors `x ↦ 2 * x` and `x ↦ 2 * x + 1`, and the smash
operation `smash x y = 2 ^ (x.size * y.size)` under composition and limited recursion on notation
(recursion along the binary expansion of the first argument, bounded by a function already in the
algebra).

We prove that every function in Cobham's algebra is computable in polynomial time on deterministic
multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`) with the standard binary
tuple encoding `encPi encNat`. We then develop a self-contained library of Cobham-computable
operations: binary arithmetic, comparisons, division and remainder, bit-length shifts,
bit-interleaving pairing (`interleave`, `unpairLeft`, `unpairRight`), and bounded sequence coding
(`seqGet`, `seqEncode`).

## Main definitions

* `Cslib.Logic.BoundedArithmetic.smash`: the smash function `x # y = 2 ^ (x.size * y.size)`.
* `Cslib.Logic.BoundedArithmetic.lrnRec`: the canonical operator for recursion on binary notation.
* `Cslib.Logic.BoundedArithmetic.Cobham`: inductive characterization of Cobham's function algebra.
* `Cslib.Logic.BoundedArithmetic.interleave`, `unpairLeft`, `unpairRight`: linear-size
  bit-interleaving pairing on `ℕ`.
* `Cslib.Logic.BoundedArithmetic.seqGet`, `seqEncode`: fixed-width sequence coding on `ℕ`.

## Main results

* `Cslib.Logic.BoundedArithmetic.Cobham.computableInPolyTime`: every Cobham function is
  computable in polynomial time on a multi-tape Turing machine.
* `Cslib.Logic.BoundedArithmetic.Cobham.add`, `.sub`, `.mul`, `.div`, `.mod`, `.leInd`:
  standard binary arithmetic and comparisons lie in Cobham's algebra.
* `Cslib.Logic.BoundedArithmetic.Cobham.interleave_mem`, `.unpairLeft_mem`, `.unpairRight_mem`,
  `.seqGet_mem`, `.seqEncode_mem`: pairing and sequence coding lie in Cobham's algebra.
-/

@[expose] public section

namespace Cslib.Logic.BoundedArithmetic

open Turing.MultiTapeTM

private lemma fin_cons_one {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 1) → α) :
    (Fin.cons a v : Fin (n + 2) → α) 1 = v 0 := rfl

private lemma fin_cons_two {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 2) → α) :
    (Fin.cons a v : Fin (n + 3) → α) 2 = v 1 := rfl

private lemma fin_cons_three {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 3) → α) :
    (Fin.cons a v : Fin (n + 4) → α) 3 = v 2 := rfl

/-! ### Smash function and binary size bounds -/

/-- The smash function `x # y = 2 ^ (|x| * |y|)`, where `|n| = Nat.size n` is the binary
bit-length of `n`. -/
def smash (x y : ℕ) : ℕ := 2 ^ (x.size * y.size)

@[simp] theorem smash_zero_left (y : ℕ) : smash 0 y = 1 := by
  simp [smash]

@[simp] theorem smash_zero_right (x : ℕ) : smash x 0 = 1 := by
  simp [smash]

@[simp] theorem smash_one_right (x : ℕ) : smash x 1 = 2 ^ x.size := by
  simp [smash]

@[simp] theorem smash_one_left (y : ℕ) : smash 1 y = 2 ^ y.size := by
  simp [smash]

/-- The binary bit-length of `smash x y` is `x.size * y.size + 1`. -/
theorem size_smash (x y : ℕ) : (smash x y).size = x.size * y.size + 1 := by
  simp [smash, Nat.size_pow]

/-- `smash` is monotone in both arguments. -/
theorem smash_mono {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    smash x₁ y₁ ≤ smash x₂ y₂ :=
  Nat.pow_le_pow_right (by omega)
    (Nat.mul_le_mul (Nat.size_le_size hx) (Nat.size_le_size hy))

/-- The binary size of `2 * n + 1` is `n.size + 1`. -/
theorem size_two_mul_add_one (n : ℕ) : (2 * n + 1).size = n.size + 1 := by
  rw [← Nat.size_eq_bits_len, ← Nat.size_eq_bits_len, Nat.bit1_bits, List.length_cons]

/-- The binary size of `2 * n` for positive `n` is `n.size + 1`. -/
theorem size_two_mul_of_pos {n : ℕ} (hn : 0 < n) : (2 * n).size = n.size + 1 := by
  rw [← Nat.size_eq_bits_len, ← Nat.size_eq_bits_len, Nat.bit0_bits n (by omega),
    List.length_cons]

/-- The binary size of `2 ^ k` is `k + 1`. -/
theorem size_two_pow (k : ℕ) : (2 ^ k).size = k + 1 := by
  simp [Nat.size_pow]

/-- The binary size of `2 ^ k - 1` is `k`. -/
theorem size_two_pow_sub_one (k : ℕ) : (2 ^ k - 1).size = k := by
  cases k with
  | zero => simp
  | succ k =>
    refine le_antisymm ?_ ?_
    · exact Nat.size_le.mpr (by have := Nat.two_pow_pos (k + 1); omega)
    · refine Nat.lt_size.mpr ?_
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos k
      omega

/-- The binary size of `n / 2` is `n.size - 1`. -/
theorem size_div_two (n : ℕ) : (n / 2).size = n.size - 1 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · cases m with
    | zero => simp
    | succ m =>
      rw [Nat.mul_div_right _ (by omega), size_two_mul_of_pos (by omega)]
      omega
  · rw [show (2 * m + 1) / 2 = m by omega, size_two_mul_add_one]
    omega

/-- `a + b` is bounded by `smash (2 * a + 1) (2 * b + 1)`. -/
theorem add_le_smash_s1 (a b : ℕ) : a + b ≤ smash (2 * a + 1) (2 * b + 1) := by
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have hexp : max a.size b.size + 1 ≤ (2 * a + 1).size * (2 * b + 1).size := by
    rw [size_two_mul_add_one, size_two_mul_add_one]
    have h1 : a.size + 1 ≤ (a.size + 1) * (b.size + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : b.size + 1 ≤ (a.size + 1) * (b.size + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have ha' : a < 2 ^ max a.size b.size :=
    ha.trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb' : b < 2 ^ max a.size b.size :=
    hb.trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hsum : a + b < 2 ^ (max a.size b.size + 1) := by rw [Nat.pow_succ]; omega
  exact hsum.le.trans (Nat.pow_le_pow_right (by omega) hexp)

/-- `a` is bounded by `smash (2 * a + 1) (2 * b + 1)`. -/
theorem le_smash_s1_left (a b : ℕ) : a ≤ smash (2 * a + 1) (2 * b + 1) :=
  (Nat.le_add_right a b).trans (add_le_smash_s1 a b)

/-- `b` is bounded by `smash (2 * a + 1) (2 * b + 1)`. -/
theorem le_smash_s1_right (a b : ℕ) : b ≤ smash (2 * a + 1) (2 * b + 1) :=
  (Nat.le_add_left b a).trans (add_le_smash_s1 a b)

/-- `a * b` is bounded by `smash (2 * a + 1) (2 * b + 1)`. -/
theorem mul_le_smash_s1 (a b : ℕ) : a * b ≤ smash (2 * a + 1) (2 * b + 1) := by
  have hmul : a * b < 2 ^ (a.size + b.size) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
  have hexp : a.size + b.size ≤ (2 * a + 1).size * (2 * b + 1).size := by
    rw [size_two_mul_add_one, size_two_mul_add_one]
    nlinarith
  exact hmul.le.trans (Nat.pow_le_pow_right (by omega) hexp)

/-- `a * 2 ^ b.size` is bounded by `smash (2 * a + 1) (2 * b + 1)`. -/
theorem mul_two_pow_size_le_smash_s1 (a b : ℕ) :
    a * 2 ^ b.size ≤ smash (2 * a + 1) (2 * b + 1) := by
  have hmul : a * 2 ^ b.size < 2 ^ (a.size + b.size) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (Nat.two_pow_pos _)
  have hexp : a.size + b.size ≤ (2 * a + 1).size * (2 * b + 1).size := by
    rw [size_two_mul_add_one, size_two_mul_add_one]
    nlinarith
  exact hmul.le.trans (Nat.pow_le_pow_right (by omega) hexp)

/-! ### Recursion on binary notation -/

/-- Canonical operator for recursion on binary notation:
* `lrnRec g h0 h1 0 x = g x`,
* `lrnRec g h0 h1 (2 * y) x = h0 (y, lrnRec g h0 h1 y x, x)` for `0 < y`,
* `lrnRec g h0 h1 (2 * y + 1) x = h1 (y, lrnRec g h0 h1 y x, x)`. -/
def lrnRec {k : ℕ} (g : (Fin k → ℕ) → ℕ) (h0 h1 : (Fin (k + 2) → ℕ) → ℕ)
    (y : ℕ) (x : Fin k → ℕ) : ℕ :=
  if hy : y = 0 then g x
  else
    let q := y / 2
    let r := lrnRec g h0 h1 q x
    if y % 2 = 0 then h0 (Fin.cons q (Fin.cons r x))
    else h1 (Fin.cons q (Fin.cons r x))
termination_by y
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hy) (by omega)

@[simp] theorem lrnRec_zero {k : ℕ} (g : (Fin k → ℕ) → ℕ) (h0 h1 : (Fin (k + 2) → ℕ) → ℕ)
    (x : Fin k → ℕ) : lrnRec g h0 h1 0 x = g x := by
  rw [lrnRec]
  simp

theorem lrnRec_two_mul {k : ℕ} (g : (Fin k → ℕ) → ℕ) (h0 h1 : (Fin (k + 2) → ℕ) → ℕ)
    {y : ℕ} (hy : 0 < y) (x : Fin k → ℕ) :
    lrnRec g h0 h1 (2 * y) x = h0 (Fin.cons y (Fin.cons (lrnRec g h0 h1 y x) x)) := by
  rw [lrnRec]
  have hne : 2 * y ≠ 0 := by omega
  have hdiv : 2 * y / 2 = y := by omega
  have hmod : 2 * y % 2 = 0 := by omega
  simp [hne, hdiv, hmod]

theorem lrnRec_two_mul_add_one {k : ℕ} (g : (Fin k → ℕ) → ℕ) (h0 h1 : (Fin (k + 2) → ℕ) → ℕ)
    (y : ℕ) (x : Fin k → ℕ) :
    lrnRec g h0 h1 (2 * y + 1) x = h1 (Fin.cons y (Fin.cons (lrnRec g h0 h1 y x) x)) := by
  rw [lrnRec]
  have hdiv : (2 * y + 1) / 2 = y := by omega
  simp [hdiv]

/-- Any function satisfying the three notation-recursion equations agrees with `lrnRec`. -/
theorem lrnRec_unique {k : ℕ} {f : (Fin (k + 1) → ℕ) → ℕ}
    {g : (Fin k → ℕ) → ℕ} {h0 h1 : (Fin (k + 2) → ℕ) → ℕ}
    (hf0 : ∀ x, f (Fin.cons 0 x) = g x)
    (hfe : ∀ y x, 0 < y →
      f (Fin.cons (2 * y) x) = h0 (Fin.cons y (Fin.cons (f (Fin.cons y x)) x)))
    (hfo : ∀ y x,
      f (Fin.cons (2 * y + 1) x) = h1 (Fin.cons y (Fin.cons (f (Fin.cons y x)) x)))
    (y : ℕ) (x : Fin k → ℕ) :
    f (Fin.cons y x) = lrnRec g h0 h1 y x := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.even_or_odd' y with ⟨q, rfl | rfl⟩
    · cases q with
      | zero => simp [hf0]
      | succ q =>
        rw [hfe (q + 1) x (by omega), lrnRec_two_mul g h0 h1 (by omega), ih (q + 1) (by omega)]
    · rw [hfo q x, lrnRec_two_mul_add_one, ih q (by omega)]

/-- One MSB-first bit step computing `(y, lrnRec g h0 h1 y x)`. -/
def lrnStep {k : ℕ} (g : (Fin k → ℕ) → ℕ) (h0 h1 : (Fin (k + 2) → ℕ) → ℕ)
    (x : Fin k → ℕ) (st : ℕ × ℕ) (bit : Bool) : ℕ × ℕ :=
  if bit then
    (2 * st.1 + 1, h1 (Fin.cons st.1 (Fin.cons st.2 x)))
  else
    (2 * st.1, if st.1 = 0 then g x else h0 (Fin.cons st.1 (Fin.cons st.2 x)))

/-- Folding `lrnStep` over any MSB-first bit string computes `(binaryValue w, lrnRec ...)`. -/
theorem foldl_lrnStep {k : ℕ} (g : (Fin k → ℕ) → ℕ) (h0 h1 : (Fin (k + 2) → ℕ) → ℕ)
    (x : Fin k → ℕ) (w : List Bool) :
    w.foldl (lrnStep g h0 h1 x) (0, g x) =
      (Cslib.BitString.binaryValue w, lrnRec g h0 h1 (Cslib.BitString.binaryValue w) x) := by
  induction w using List.reverseRecOn with
  | nil => simp [Cslib.BitString.binaryValue]
  | append_singleton w bit ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Cslib.BitString.binaryValue_snoc]
    cases bit with
    | true =>
      simp only [lrnStep, ↓reduceIte, Bool.toNat_true]
      rw [lrnRec_two_mul_add_one]
    | false =>
      simp only [lrnStep, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero]
      by_cases hv : Cslib.BitString.binaryValue w = 0
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        rw [lrnRec_two_mul g h0 h1 (Nat.pos_of_ne_zero hv)]

private lemma binaryValue_append_eq (u v : List Bool) :
    Cslib.BitString.binaryValue (u ++ v) =
      Cslib.BitString.binaryValue u * 2 ^ v.length + Cslib.BitString.binaryValue v := by
  induction v using List.reverseRecOn with
  | nil => simp [Cslib.BitString.binaryValue]
  | append_singleton v b ih =>
    rw [← List.append_assoc, Cslib.BitString.binaryValue_snoc, Cslib.BitString.binaryValue_snoc,
      ih, List.length_append, List.length_singleton, Nat.pow_succ]
    ring

/-! ### Cobham's function algebra -/

/-- Cobham's function algebra on `ℕ`, generated by zero, projections, binary successors, smash,
composition, and limited recursion on notation. -/
inductive Cobham : {k : ℕ} → ((Fin k → ℕ) → ℕ) → Prop where
  | zero {k : ℕ} : Cobham (fun _ : Fin k → ℕ => 0)
  | proj {k : ℕ} (i : Fin k) : Cobham (fun x : Fin k → ℕ => x i)
  | s0 : Cobham (fun x : Fin 1 → ℕ => 2 * x 0)
  | s1 : Cobham (fun x : Fin 1 → ℕ => 2 * x 0 + 1)
  | smashOp : Cobham (fun x : Fin 2 → ℕ => smash (x 0) (x 1))
  | comp {m k : ℕ} {g : (Fin m → ℕ) → ℕ} {hs : Fin m → (Fin k → ℕ) → ℕ} :
      Cobham g → (∀ j, Cobham (hs j)) → Cobham (fun x => g (fun j => hs j x))
  | lrn {k : ℕ} {f : (Fin (k + 1) → ℕ) → ℕ} {g : (Fin k → ℕ) → ℕ}
      {h0 h1 : (Fin (k + 2) → ℕ) → ℕ} {b : (Fin (k + 1) → ℕ) → ℕ} :
      Cobham g → Cobham h0 → Cobham h1 → Cobham b →
      (∀ x, f (Fin.cons 0 x) = g x) →
      (∀ y x, 0 < y →
        f (Fin.cons (2 * y) x) = h0 (Fin.cons y (Fin.cons (f (Fin.cons y x)) x))) →
      (∀ y x,
        f (Fin.cons (2 * y + 1) x) = h1 (Fin.cons y (Fin.cons (f (Fin.cons y x)) x))) →
      (∀ y x, f (Fin.cons y x) ≤ b (Fin.cons y x)) →
      Cobham f

/-! ### Polynomial-time soundness of Cobham's algebra -/

private lemma length_encList_mono {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (h : ∀ i (hi₁ : i < l₁.length) (hi₂ : i < l₂.length),
      (encNat l₁[i]).length ≤ (encNat l₂[i]).length) :
    (encList encNat l₁).length ≤ (encList encNat l₂).length := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact le_rfl
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      simp only [encList_cons, List.length_append, length_frame]
      have hhead : (encNat a).length ≤ (encNat b).length :=
        h 0 (by simp) (by simp)
      have htail := ih (by simpa using hlen) fun i hi₁ hi₂ =>
        h (i + 1) (by simpa using hi₁) (by simpa using hi₂)
      omega

private lemma length_encPi_mono {k : ℕ} {x y : Fin k → ℕ} (h : ∀ i, x i ≤ y i) :
    (encPi encNat x).length ≤ (encPi encNat y).length := by
  rw [encPi_apply, encPi_apply]
  apply length_encList_mono (by simp)
  intro i hi₁ hi₂
  simp only [List.getElem_ofFn, encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size (h _)

private theorem computableInPolyTime_finCons {k : ℕ} :
    ComputableInPolyTime (fun p : ℕ × (Fin k → ℕ) => Fin.cons p.1 p.2)
      (encPair encNat (encPi encNat)) (encPi encNat) := by
  refine ComputableInPolyTime.pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using ComputableInPolyTime.fst encNat (encPi encNat)
  · simpa only [Fin.cons_succ, Function.comp_def] using
      (ComputableInPolyTime.pi_apply encNat j).comp
        (ComputableInPolyTime.snd encNat (encPi encNat))

private theorem computableInPolyTime_finTail {k : ℕ} :
    ComputableInPolyTime (fun x : Fin (k + 1) → ℕ => Fin.tail x)
      (encPi encNat) (encPi encNat) :=
  ComputableInPolyTime.pi fun j => ComputableInPolyTime.pi_apply encNat j.succ

/-- Every function in Cobham's algebra is computable in polynomial time on a deterministic
multi-tape Turing machine with the binary tuple encoding `encPi encNat`. -/
theorem Cobham.computableInPolyTime {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) :
    ComputableInPolyTime f (encPi encNat) encNat := by
  induction hf with
  | zero => exact ComputableInPolyTime.const 0
  | proj i => exact ComputableInPolyTime.pi_apply encNat i
  | s0 =>
    have h0 : ComputableInPolyTime (fun x : Fin 1 → ℕ => x 0) (encPi encNat) encNat :=
      ComputableInPolyTime.pi_apply encNat 0
    have h := ComputableInPolyTime.binary_add' h0 h0
    convert h using 1
    funext x
    omega
  | s1 =>
    have h0 : ComputableInPolyTime (fun x : Fin 1 → ℕ => x 0) (encPi encNat) encNat :=
      ComputableInPolyTime.pi_apply encNat 0
    have h := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' h0 h0) (ComputableInPolyTime.const 1)
    convert h using 1
    funext x
    omega
  | smashOp =>
    have h0 : ComputableInPolyTime (fun x : Fin 2 → ℕ => (x 0).size) (encPi encNat) encUnary :=
      ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.pi_apply encNat 0)
    have h1 : ComputableInPolyTime (fun x : Fin 2 → ℕ => (x 1).size) (encPi encNat) encUnary :=
      ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.pi_apply encNat 1)
    exact ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.unary_mul' h0 h1)
  | comp _ _ ihg ihh =>
    exact ihg.comp (ComputableInPolyTime.pi ihh)
  | @lrn k f g h0 h1 b _ _ _ _ hf0 hfe hfo hfb ihg ih0 ih1 ihb =>
    have hpar : ComputableInPolyTime (fun x : Fin (k + 1) → ℕ => Fin.tail x)
        (encPi encNat) (encPi encNat) := computableInPolyTime_finTail
    have hlist : ComputableInPolyTime (fun x : Fin (k + 1) → ℕ => (x 0).bits.reverse)
        (encPi encNat) encBits :=
      ComputableInPolyTime.bitsReverse.comp
        (ComputableInPolyTime.natBits.comp (ComputableInPolyTime.pi_apply encNat 0))
    have hinit : ComputableInPolyTime (fun x : Fin (k + 1) → ℕ => (0, g (Fin.tail x)))
        (encPi encNat) (encPair encNat encNat) :=
      (ComputableInPolyTime.const 0).prod (ihg.comp hpar)
    let encTail : (Fin k → ℕ) ↪ List Bool := encPi encNat
    let encArg := encPair (encPair encTail (encPair encNat encNat)) encBool
    have hstep : ComputableInPolyTime
        (fun p : ((Fin k → ℕ) × (ℕ × ℕ)) × Bool => lrnStep g h0 h1 p.1.1 p.1.2 p.2)
        encArg (encPair encNat encNat) := by
      have hpTail : ComputableInPolyTime (fun p : ((Fin k → ℕ) × (ℕ × ℕ)) × Bool => p.1.1)
          encArg encTail :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hpY : ComputableInPolyTime (fun p : ((Fin k → ℕ) × (ℕ × ℕ)) × Bool => p.1.2.1)
          encArg encNat :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hpR : ComputableInPolyTime (fun p : ((Fin k → ℕ) × (ℕ × ℕ)) × Bool => p.1.2.2)
          encArg encNat :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hpBit : ComputableInPolyTime (fun p : ((Fin k → ℕ) × (ℕ × ℕ)) × Bool => p.2)
          encArg encBool := ComputableInPolyTime.snd _ _
      have hp2Y : ComputableInPolyTime (fun p : ((Fin k → ℕ) × (ℕ × ℕ)) × Bool => 2 * p.1.2.1)
          encArg encNat := by
        convert ComputableInPolyTime.binary_add' hpY hpY using 1
        funext p; omega
      have hp2Y1 : ComputableInPolyTime
          (fun p : ((Fin k → ℕ) × (ℕ × ℕ)) × Bool => 2 * p.1.2.1 + 1) encArg encNat :=
        ComputableInPolyTime.binary_add' hp2Y (ComputableInPolyTime.const 1)
      have hpTuple : ComputableInPolyTime
          (fun p : ((Fin k → ℕ) × (ℕ × ℕ)) × Bool => Fin.cons p.1.2.1 (Fin.cons p.1.2.2 p.1.1))
          encArg (encPi encNat) :=
        computableInPolyTime_finCons.comp
          (hpY.prod (computableInPolyTime_finCons.comp (hpR.prod hpTail)))
      have hpIsZero : ComputableInPolyTime
          (fun p : ((Fin k → ℕ) × (ℕ × ℕ)) × Bool => decide (p.1.2.1 = 0)) encArg encBool :=
        ComputableInPolyTime.decide_eq' hpY (ComputableInPolyTime.const 0)
      have hTrueBranch : ComputableInPolyTime
          (fun p : ((Fin k → ℕ) × (ℕ × ℕ)) × Bool =>
            (2 * p.1.2.1 + 1, h1 (Fin.cons p.1.2.1 (Fin.cons p.1.2.2 p.1.1))))
          encArg (encPair encNat encNat) := hp2Y1.prod (ih1.comp hpTuple)
      have hFalseVal : ComputableInPolyTime
          (fun p : ((Fin k → ℕ) × (ℕ × ℕ)) × Bool =>
            if p.1.2.1 = 0 then g p.1.1 else h0 (Fin.cons p.1.2.1 (Fin.cons p.1.2.2 p.1.1)))
          encArg encNat := by
        have hite := ComputableInPolyTime.ite' hpIsZero (ihg.comp hpTail) (ih0.comp hpTuple)
        convert hite using 1
        funext p
        simp
      have hFalseBranch : ComputableInPolyTime
          (fun p : ((Fin k → ℕ) × (ℕ × ℕ)) × Bool =>
            (2 * p.1.2.1,
              if p.1.2.1 = 0 then g p.1.1 else h0 (Fin.cons p.1.2.1 (Fin.cons p.1.2.2 p.1.1))))
          encArg (encPair encNat encNat) := hp2Y.prod hFalseVal
      exact ComputableInPolyTime.ite' hpBit hTrueBranch hFalseBranch
    obtain ⟨cb, db, hcb⟩ := ihb.polyBounded_length.exists_le
    let B : (Fin (k + 1) → ℕ) → ℕ :=
      fun x => 2 * (encPi encNat x).length + 1 + cb * ((encPi encNat x).length + 1) ^ db
    have hB : PolyBounded (fun x => (encPi encNat x).length) B :=
      ((PolyBounded.self.mul (.const 2)).mono (fun _ => by omega)).add (.const 1) |>.add
        (PolyBounded.of_forall_le cb db (fun _ => le_rfl))
    have hfold := ComputableInPolyTime.foldlWith (encA := encBool) (encL := encBits)
      (encB := encPair encNat encNat) (encP := encTail)
      (par := fun x : Fin (k + 1) → ℕ => Fin.tail x)
      (list := fun x : Fin (k + 1) → ℕ => (x 0).bits.reverse)
      (init := fun x : Fin (k + 1) → ℕ => (0, g (Fin.tail x)))
      (step := fun tail st bit => lrnStep g h0 h1 tail st bit)
      hpar hlist hinit hstep hB (fun x i _ => by
        rw [foldl_lrnStep]
        set y := Cslib.BitString.binaryValue ((x 0).bits.reverse.take i)
        have hyle : y ≤ x 0 := by
          have hval : Cslib.BitString.binaryValue ((x 0).bits.reverse) =
              y * 2 ^ ((x 0).bits.reverse.drop i).length +
              Cslib.BitString.binaryValue ((x 0).bits.reverse.drop i) := by
            conv_lhs => rw [← List.take_append_drop i (x 0).bits.reverse]
            exact binaryValue_append_eq _ _
          rw [Cslib.BitString.binaryValue_reverse_bits] at hval
          have hpos : 1 ≤ 2 ^ ((x 0).bits.reverse.drop i).length := Nat.two_pow_pos _
          nlinarith
        have hcons_le : ∀ j : Fin (k + 1), Fin.cons y (Fin.tail x) j ≤ x j := fun j =>
          Fin.cases hyle (fun _ => le_rfl) j
        have henc_y : (encNat y).length ≤ (encPi encNat x).length := by
          have hyx : (encNat y).length ≤ (encNat (x 0)).length := by
            simp only [encNat_apply, Nat.size_eq_bits_len]
            exact Nat.size_le_size hyle
          exact hyx.trans (length_le_encPi encNat x 0)
        have hval_le : lrnRec g h0 h1 y (Fin.tail x) ≤ b (Fin.cons y (Fin.tail x)) := by
          rw [← lrnRec_unique hf0 hfe hfo]
          exact hfb y (Fin.tail x)
        have henc_val : (encNat (lrnRec g h0 h1 y (Fin.tail x))).length ≤
            cb * ((encPi encNat x).length + 1) ^ db := by
          have hs1 : (encNat (lrnRec g h0 h1 y (Fin.tail x))).length ≤
              (encNat (b (Fin.cons y (Fin.tail x)))).length := by
            simp only [encNat_apply, Nat.size_eq_bits_len]
            exact Nat.size_le_size hval_le
          have hs2 := hcb (Fin.cons y (Fin.tail x))
          have hs3 := length_encPi_mono hcons_le
          exact hs1.trans (hs2.trans (Nat.mul_le_mul_left cb
            (Nat.pow_le_pow_left (Nat.add_le_add_right hs3 1) db)))
        change (encPair encNat encNat (y, lrnRec g h0 h1 y (Fin.tail x))).length ≤
          2 * (encPi encNat x).length + 1 + cb * ((encPi encNat x).length + 1) ^ db
        rw [length_encPair]
        dsimp only
        omega)
    have hres := (ComputableInPolyTime.snd encNat encNat).comp hfold
    convert hres using 1
    funext x
    simp only [Function.comp_def, foldl_lrnStep]
    rw [Cslib.BitString.binaryValue_reverse_bits]
    have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    rw [← lrnRec_unique hf0 hfe hfo, hcons]

/-! ### Cobham closure helpers and elementary combinators -/

namespace Cobham

/-- Extensionality for `Cobham`. -/
theorem of_eq {k : ℕ} {f g : (Fin k → ℕ) → ℕ} (hf : Cobham f) (h : ∀ x, f x = g x) :
    Cobham g := by
  have hfg : f = g := funext h
  rwa [← hfg]

/-- Compose a unary Cobham function with a `k`-ary Cobham function. -/
theorem comp1 {k : ℕ} {g : (Fin 1 → ℕ) → ℕ} {h : (Fin k → ℕ) → ℕ}
    (hg : Cobham g) (hh : Cobham h) :
    Cobham (fun x => g ![h x]) := by
  refine (Cobham.comp (hs := ![h]) hg (fun i => by fin_cases i; exact hh)).of_eq fun x => ?_
  congr 1; funext i; fin_cases i; rfl

/-- Compose a binary Cobham function with two `k`-ary Cobham functions. -/
theorem comp2 {k : ℕ} {g : (Fin 2 → ℕ) → ℕ} {h₁ h₂ : (Fin k → ℕ) → ℕ}
    (hg : Cobham g) (hh₁ : Cobham h₁) (hh₂ : Cobham h₂) :
    Cobham (fun x => g ![h₁ x, h₂ x]) := by
  refine (Cobham.comp (hs := ![h₁, h₂]) hg (fun i => by
    fin_cases i
    · exact hh₁
    · exact hh₂)).of_eq fun x => ?_
  congr 1; funext i; fin_cases i <;> rfl

/-- Compose a ternary Cobham function with three `k`-ary Cobham functions. -/
theorem comp3 {k : ℕ} {g : (Fin 3 → ℕ) → ℕ} {h₁ h₂ h₃ : (Fin k → ℕ) → ℕ}
    (hg : Cobham g) (hh₁ : Cobham h₁) (hh₂ : Cobham h₂) (hh₃ : Cobham h₃) :
    Cobham (fun x => g ![h₁ x, h₂ x, h₃ x]) := by
  refine (Cobham.comp (hs := ![h₁, h₂, h₃]) hg (fun i => by
    fin_cases i
    · exact hh₁
    · exact hh₂
    · exact hh₃)).of_eq fun x => ?_
  congr 1; funext i; fin_cases i <;> rfl

/-- Doubling a Cobham function stays in Cobham. -/
theorem s0' {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) :
    Cobham (fun x => 2 * f x) :=
  (Cobham.comp1 Cobham.s0 hf).of_eq fun _ => rfl

/-- `2 * f x + 1` stays in Cobham. -/
theorem s1' {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) :
    Cobham (fun x => 2 * f x + 1) :=
  (Cobham.comp1 Cobham.s1 hf).of_eq fun _ => rfl

/-- `smash (f x) (g x)` stays in Cobham. -/
theorem smash' {k : ℕ} {f g : (Fin k → ℕ) → ℕ} (hf : Cobham f) (hg : Cobham g) :
    Cobham (fun x => smash (f x) (g x)) :=
  (Cobham.comp2 Cobham.smashOp hf hg).of_eq fun _ => rfl

/-- Every constant function belongs to Cobham's algebra. -/
theorem const {k : ℕ} (c : ℕ) : Cobham (fun _ : Fin k → ℕ => c) := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rcases Nat.even_or_odd' c with ⟨q, rfl | rfl⟩
    · cases q with
      | zero => exact Cobham.zero
      | succ q => exact Cobham.s0' (ih (q + 1) (by omega))
    · exact Cobham.s1' (ih q (by omega))

/-- Limited recursion on notation phrased directly with `lrnRec`. -/
theorem lrnRec_mem {k : ℕ} {g : (Fin k → ℕ) → ℕ} {h0 h1 : (Fin (k + 2) → ℕ) → ℕ}
    {b : (Fin (k + 1) → ℕ) → ℕ}
    (hg : Cobham g) (hh0 : Cobham h0) (hh1 : Cobham h1) (hb : Cobham b)
    (hbound : ∀ y x, lrnRec g h0 h1 y x ≤ b (Fin.cons y x)) :
    Cobham (fun v : Fin (k + 1) → ℕ => lrnRec g h0 h1 (v 0) (Fin.tail v)) :=
  Cobham.lrn hg hh0 hh1 hb
    (fun x => by simp)
    (fun y x hy => by simp [lrnRec_two_mul g h0 h1 hy])
    (fun y x => by simp [lrnRec_two_mul_add_one])
    (fun y x => by simpa using hbound y x)

/-- Reindex arguments of a Cobham function by any map `Fin m → Fin k`. -/
theorem reindex {m k : ℕ} {f : (Fin m → ℕ) → ℕ} (hf : Cobham f) (ρ : Fin m → Fin k) :
    Cobham (fun x : Fin k → ℕ => f (fun j => x (ρ j))) :=
  Cobham.comp hf (fun j => Cobham.proj (ρ j))

/-- Unary halving `x ↦ x / 2` belongs to Cobham's algebra. -/
theorem div2 : Cobham (fun x : Fin 1 → ℕ => x 0 / 2) :=
  Cobham.lrn Cobham.zero (Cobham.proj 0) (Cobham.proj 0) (Cobham.proj 0)
    (fun _ => by simp)
    (fun y _ _ => by simp)
    (fun y _ => by simp; omega)
    (fun y _ => by simp; omega)

/-- `f x / 2` stays in Cobham. -/
theorem div2' {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) :
    Cobham (fun x => f x / 2) :=
  (Cobham.comp1 Cobham.div2 hf).of_eq fun _ => rfl

/-- Unary parity `x ↦ x % 2` belongs to Cobham's algebra. -/
theorem mod2 : Cobham (fun x : Fin 1 → ℕ => x 0 % 2) :=
  Cobham.lrn Cobham.zero Cobham.zero (Cobham.const 1) (Cobham.const 1)
    (fun _ => by simp)
    (fun y _ _ => by simp)
    (fun y _ => by simp)
    (fun y _ => by simp; omega)

/-- `f x % 2` stays in Cobham. -/
theorem mod2' {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) :
    Cobham (fun x => f x % 2) :=
  (Cobham.comp1 Cobham.mod2 hf).of_eq fun _ => rfl

/-- Conditional branching `cond c a b = if c = 0 then a else b` belongs to Cobham's algebra. -/
theorem cond : Cobham (fun x : Fin 3 → ℕ => if x 0 = 0 then x 1 else x 2) := by
  refine Cobham.lrn (Cobham.proj 0) (Cobham.proj 3) (Cobham.proj 3)
    (Cobham.smash' (Cobham.s1' (Cobham.proj 1)) (Cobham.s1' (Cobham.proj 2)))
    (fun x => by simp)
    (fun y x hy => by
      have hne : 2 * y ≠ 0 := by omega
      simp [hne, fin_cons_two, fin_cons_three])
    (fun y x => by
      simp [fin_cons_two, fin_cons_three])
    (fun y x => by
      by_cases hy : y = 0
      · simp [hy, fin_cons_two, le_smash_s1_left]
      · simp [hy, fin_cons_two, le_smash_s1_right])

/-- Conditional branching on Cobham functions stays in Cobham. -/
theorem cond' {k : ℕ} {c a b : (Fin k → ℕ) → ℕ}
    (hc : Cobham c) (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => if c x = 0 then a x else b x) :=
  (Cobham.comp3 Cobham.cond hc ha hb).of_eq fun _ => rfl

/-- Successor `x ↦ x + 1` belongs to Cobham's algebra. -/
theorem succ : Cobham (fun x : Fin 1 → ℕ => x 0 + 1) :=
  Cobham.lrn (Cobham.const 1) (Cobham.s1' (Cobham.proj 0)) (Cobham.s0' (Cobham.proj 1))
    (Cobham.s1' (Cobham.proj 0))
    (fun _ => by simp)
    (fun y _ _ => by simp)
    (fun y _ => by simp; omega)
    (fun y _ => by simp; omega)

/-- `f x + 1` stays in Cobham. -/
theorem succ' {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) :
    Cobham (fun x => f x + 1) :=
  (Cobham.comp1 Cobham.succ hf).of_eq fun _ => rfl

/-- Predecessor `x ↦ x - 1` belongs to Cobham's algebra. -/
theorem pred : Cobham (fun x : Fin 1 → ℕ => x 0 - 1) :=
  Cobham.lrn Cobham.zero (Cobham.s1' (Cobham.proj 1)) (Cobham.s0' (Cobham.proj 0))
    (Cobham.proj 0)
    (fun _ => by simp)
    (fun y _ hy => by simp; omega)
    (fun y _ => by simp)
    (fun y _ => by simp)

/-- `f x - 1` stays in Cobham. -/
theorem pred' {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) :
    Cobham (fun x => f x - 1) :=
  (Cobham.comp1 Cobham.pred hf).of_eq fun _ => rfl

/-- Iterating a Cobham step `y.size` times from `init x`, under a Cobham bound, stays in
Cobham's algebra. -/
theorem iterLen {k : ℕ} {init : (Fin k → ℕ) → ℕ} {step : (Fin (k + 1) → ℕ) → ℕ}
    {b : (Fin (k + 1) → ℕ) → ℕ}
    (hinit : Cobham init) (hstep : Cobham step) (hb : Cobham b)
    (hbound : ∀ y x, (fun z => step (Fin.cons z x))^[y.size] (init x) ≤ b (Fin.cons y x)) :
    Cobham (fun v : Fin (k + 1) → ℕ =>
      (fun z => step (Fin.cons z (Fin.tail v)))^[(v 0).size] (init (Fin.tail v))) := by
  have hstep' : Cobham (fun w : Fin (k + 2) → ℕ => step (Fin.tail w)) :=
    Cobham.reindex hstep Fin.succ
  refine Cobham.lrn hinit hstep' hstep' hb
    (fun x => by simp)
    (fun y x hy => by
      simp only [Fin.cons_zero, Fin.tail_cons, size_two_mul_of_pos hy,
        Function.iterate_succ_apply'])
    (fun y x => by
      simp only [Fin.cons_zero, Fin.tail_cons, size_two_mul_add_one,
        Function.iterate_succ_apply'])
    (fun y x => by simpa using hbound y x)

/-- `y ↦ 2 ^ y.size` belongs to Cobham's algebra (`smash y 1`). -/
theorem pow2Size {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) :
    Cobham (fun x => 2 ^ (f x).size) :=
  (Cobham.smash' hf (Cobham.const 1)).of_eq fun x => smash_one_right (f x)

/-- `x * 2 ^ y.size` belongs to Cobham's algebra. -/
theorem shiftLeftLen : Cobham (fun v : Fin 2 → ℕ => v 1 * 2 ^ (v 0).size) := by
  have hpow : ∀ n a, (fun z => 2 * z)^[n] a = a * 2 ^ n := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, Nat.pow_succ]; ring
  have hiter := Cobham.iterLen (k := 1)
    (init := fun x : Fin 1 → ℕ => x 0)
    (step := fun w : Fin 2 → ℕ => 2 * w 0)
    (b := fun v : Fin 2 → ℕ => smash (2 * v 1 + 1) (2 * v 0 + 1))
    (Cobham.proj 0)
    (Cobham.s0' (Cobham.proj 0))
    (Cobham.smash' (Cobham.s1' (Cobham.proj 1)) (Cobham.s1' (Cobham.proj 0)))
    (fun y x => by
      simp only [Fin.cons_zero, fin_cons_one]
      rw [hpow]
      exact mul_two_pow_size_le_smash_s1 (x 0) y)
  refine hiter.of_eq fun v => ?_
  exact hpow (v 0).size (v 1)

/-- `a * 2 ^ b.size` stays in Cobham. -/
theorem shiftLeftLen' {k : ℕ} {a b : (Fin k → ℕ) → ℕ} (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => a x * 2 ^ (b x).size) :=
  (Cobham.comp2 Cobham.shiftLeftLen hb ha).of_eq fun _ => rfl

/-- `x / 2 ^ y.size` belongs to Cobham's algebra. -/
theorem shiftRightLen : Cobham (fun v : Fin 2 → ℕ => v 1 / 2 ^ (v 0).size) := by
  have hdiv : ∀ n a, (fun z => z / 2)^[n] a = a / 2 ^ n := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Nat.div_div_eq_div_mul, Nat.pow_succ]
  have hiter := Cobham.iterLen (k := 1)
    (init := fun x : Fin 1 → ℕ => x 0)
    (step := fun w : Fin 2 → ℕ => w 0 / 2)
    (b := fun v : Fin 2 → ℕ => v 1)
    (Cobham.proj 0)
    (Cobham.div2' (Cobham.proj 0))
    (Cobham.proj 1)
    (fun y x => by
      simp only [Fin.cons_zero, fin_cons_one]
      rw [hdiv]
      exact Nat.div_le_self (x 0) (2 ^ y.size))
  refine hiter.of_eq fun v => ?_
  exact hdiv (v 0).size (v 1)

/-- `a / 2 ^ b.size` stays in Cobham. -/
theorem shiftRightLen' {k : ℕ} {a b : (Fin k → ℕ) → ℕ} (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => a x / 2 ^ (b x).size) :=
  (Cobham.comp2 Cobham.shiftRightLen hb ha).of_eq fun _ => rfl

/-- Binary bit-length `x ↦ x.size` belongs to Cobham's algebra. -/
theorem bitlen : Cobham (fun v : Fin 1 → ℕ => (v 0).size) := by
  have hsucc : ∀ n, (fun z => z + 1)^[n] 0 = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]
  have hiter := Cobham.iterLen (k := 0)
    (init := fun _ => 0)
    (step := fun w : Fin 1 → ℕ => w 0 + 1)
    (b := fun v : Fin 1 → ℕ => v 0)
    Cobham.zero
    (Cobham.succ' (Cobham.proj 0))
    (Cobham.proj 0)
    (fun y _ => by
      simp only [Fin.cons_zero]
      rw [hsucc]
      exact Nat.size_le_self y)
  refine hiter.of_eq fun v => ?_
  exact hsucc (v 0).size

/-- `(f x).size` stays in Cobham. -/
theorem bitlen' {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) :
    Cobham (fun x => (f x).size) :=
  (Cobham.comp1 Cobham.bitlen hf).of_eq fun _ => rfl

/-! ### MSB-first bounded loop combinator -/

/-- Auxiliary shift mask for MSB-first traversal: when `M = 2 ^ L` and `y = 2 ^ (i + 1)` with
`i < L`, `M / 2 ^ y.size` has binary length `L - 1 - i`. -/
theorem size_div_two_pow_size_two_pow {L i : ℕ} (hi : i < L) :
    (2 ^ L / 2 ^ (2 ^ (i + 1)).size).size = L - 1 - i := by
  rw [size_two_pow]
  by_cases hlt : i + 1 < L
  · have hdiv : 2 ^ L / 2 ^ (i + 2) = 2 ^ (L - (i + 2)) := by
      have hL : L = (L - (i + 2)) + (i + 2) := by omega
      conv_lhs => rw [hL, Nat.pow_add]
      exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
    rw [hdiv, size_two_pow]
    omega
  · have heq : L = i + 1 := by omega
    subst heq
    have hdiv : 2 ^ (i + 1) / 2 ^ (i + 2) = 0 :=
      Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    rw [hdiv]
    simp

/-- Run an MSB-first loop for `L` steps (`j = L - 1, L - 2, ..., 0`), where at step `j` the
transition receives a mask `m` with `m.size = j`, the previous accumulator, and parameters `x`. -/
def msbAux {k : ℕ} (init : (Fin k → ℕ) → ℕ) (step : (Fin (k + 2) → ℕ) → ℕ)
    (L : ℕ) (x : Fin k → ℕ) : ℕ → ℕ
  | 0 => init x
  | i + 1 => step (Fin.cons (2 ^ L / 2 ^ (2 ^ (i + 1)).size) (Fin.cons (msbAux init step L x i) x))

/-- An MSB-first `L`-step loop (with `L = (clock x).size`) stays in Cobham's algebra whenever
intermediate values along the binary prefixes of `2 ^ L` are bounded by a Cobham function `B`. -/
theorem msbLoop {k : ℕ} {init clock B : (Fin k → ℕ) → ℕ}
    {step : (Fin (k + 2) → ℕ) → ℕ}
    (hinit : Cobham init) (hclock : Cobham clock) (hstep : Cobham step) (hB : Cobham B)
    (hstep_le : ∀ m z x, z ≤ B x → step (Fin.cons m (Fin.cons z x)) ≤ B x)
    (hinit_le : ∀ x, init x ≤ B x) :
    Cobham (fun x => msbAux init step (clock x).size x (clock x).size) := by
  let g : (Fin (k + 1) → ℕ) → ℕ := fun v => init (Fin.tail v)
  let h0 : (Fin (k + 3) → ℕ) → ℕ := fun w =>
    step (Fin.cons (w 2 / 2 ^ (2 * w 0).size) (Fin.cons (w 1) (Fin.tail (Fin.tail (Fin.tail w)))))
  let h1 : (Fin (k + 3) → ℕ) → ℕ := fun w => init (Fin.tail (Fin.tail (Fin.tail w)))
  have hg : Cobham g := Cobham.reindex hinit Fin.succ
  have hh0 : Cobham h0 := by
    let args : Fin (k + 2) → (Fin (k + 3) → ℕ) → ℕ :=
      Fin.cases (fun w => w 2 / 2 ^ (2 * w 0).size)
        (Fin.cases (fun w => w 1) (fun j'' w => w j''.succ.succ.succ))
    have hargs : ∀ j, Cobham (args j) := fun j =>
      Fin.cases (Cobham.shiftRightLen' (Cobham.proj 2) (Cobham.s0' (Cobham.proj 0)))
        (fun j' => Fin.cases (Cobham.proj 1) (fun j'' => Cobham.proj j''.succ.succ.succ) j') j
    refine (Cobham.comp hstep hargs).of_eq fun w => ?_
    congr 1; funext j
    refine Fin.cases rfl (fun j' => Fin.cases rfl (fun j'' => rfl) j') j
  have hh1 : Cobham h1 := Cobham.reindex hinit (fun j => j.succ.succ.succ)
  have hB' : Cobham (fun v : Fin (k + 2) → ℕ => B (Fin.tail (Fin.tail v))) :=
    Cobham.reindex hB (fun j => j.succ.succ)
  have hrec_le : ∀ y v, lrnRec g h0 h1 y v ≤ B (Fin.tail v) := by
    intro y v
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      rcases Nat.even_or_odd' y with ⟨q, rfl | rfl⟩
      · cases q with
        | zero => simpa [g] using hinit_le (Fin.tail v)
        | succ q =>
          rw [lrnRec_two_mul g h0 h1 (by omega)]
          exact hstep_le _ _ _ (ih (q + 1) (by omega))
      · rw [lrnRec_two_mul_add_one]
        exact hinit_le (Fin.tail v)
  have hrec := Cobham.lrnRec_mem hg hh0 hh1 hB' (fun y v => by simpa using hrec_le y v)
  let compArgs : Fin (k + 2) → (Fin k → ℕ) → ℕ :=
    Fin.cases (fun x => 2 ^ (clock x).size)
      (Fin.cases (fun x => 2 ^ (clock x).size) (fun j'' x => x j''))
  have hcompArgs : ∀ j, Cobham (compArgs j) := fun j =>
    Fin.cases (Cobham.pow2Size hclock)
      (fun j' => Fin.cases (Cobham.pow2Size hclock) (fun j'' => Cobham.proj j'') j') j
  have hcomp : Cobham (fun x : Fin k → ℕ =>
      lrnRec g h0 h1 (2 ^ (clock x).size) (Fin.cons (2 ^ (clock x).size) x)) := by
    refine (Cobham.comp hrec hcompArgs).of_eq fun x => ?_
    simp only [compArgs, Fin.cases_zero]
    congr 1
    funext j
    refine Fin.cases rfl (fun j' => rfl) j
  refine hcomp.of_eq fun x => ?_
  have hpow_eq : ∀ i, lrnRec g h0 h1 (2 ^ i) (Fin.cons (2 ^ (clock x).size) x) =
      msbAux init step (clock x).size x i := by
    intro i
    induction i with
    | zero =>
      have h1_eq : (2 ^ 0 : ℕ) = 2 * 0 + 1 := rfl
      rw [h1_eq, lrnRec_two_mul_add_one]
      rfl
    | succ i ih =>
      have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, lrnRec_two_mul g h0 h1 (Nat.two_pow_pos i)]
      simp only [h0, msbAux, Fin.cons_zero, fin_cons_one, fin_cons_two, Fin.tail_cons, ih, ← hpow]
  exact hpow_eq (clock x).size

/-! ### Binary arithmetic and comparisons in Cobham's algebra -/

private theorem add_step_val (a b L i : ℕ) (hi : i < L) :
    a / 2 ^ (L - (i + 1)) + b / 2 ^ (L - (i + 1)) =
      2 * (a / 2 ^ (L - i) + b / 2 ^ (L - i)) +
        (a / 2 ^ (L - 1 - i)) % 2 + (b / 2 ^ (L - 1 - i)) % 2 := by
  have hsub : L - i = (L - 1 - i) + 1 := by omega
  have hsub' : L - (i + 1) = L - 1 - i := by omega
  rw [hsub', hsub, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have ha := Nat.div_add_mod (a / 2 ^ (L - 1 - i)) 2
  have hb := Nat.div_add_mod (b / 2 ^ (L - 1 - i)) 2
  omega

private theorem size_shiftLeft_s1 (a b : ℕ) :
    ((2 * a + 1) * 2 ^ b.size).size = a.size + 1 + b.size := by
  have hpos : 0 < 2 * a + 1 := by omega
  have hmul : ∀ n, ((2 * a + 1) * 2 ^ n).size = (2 * a + 1).size + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2,
        size_two_mul_of_pos (Nat.mul_pos hpos (Nat.two_pow_pos _)), ih]
      omega
  rw [hmul, size_two_mul_add_one]

/-- Addition `a + b` belongs to Cobham's algebra. -/
theorem add : Cobham (fun x : Fin 2 → ℕ => x 0 + x 1) := by
  let step : (Fin 4 → ℕ) → ℕ := fun w =>
    let ba := (w 2 / 2 ^ (w 0).size) % 2
    let bb := (w 3 / 2 ^ (w 0).size) % 2
    if ba = 0 then
      if bb = 0 then 2 * w 1 else 2 * w 1 + 1
    else
      if bb = 0 then 2 * w 1 + 1 else 2 * (w 1 + 1)
  have hstep : Cobham step := by
    have hba : Cobham (fun w : Fin 4 → ℕ => (w 2 / 2 ^ (w 0).size) % 2) :=
      Cobham.mod2' (Cobham.shiftRightLen' (Cobham.proj 2) (Cobham.proj 0))
    have hbb : Cobham (fun w : Fin 4 → ℕ => (w 3 / 2 ^ (w 0).size) % 2) :=
      Cobham.mod2' (Cobham.shiftRightLen' (Cobham.proj 3) (Cobham.proj 0))
    exact Cobham.cond' hba
      (Cobham.cond' hbb (Cobham.s0' (Cobham.proj 1)) (Cobham.s1' (Cobham.proj 1)))
      (Cobham.cond' hbb (Cobham.s1' (Cobham.proj 1))
        (Cobham.s0' (Cobham.succ' (Cobham.proj 1))))
  let clock : (Fin 2 → ℕ) → ℕ := fun x => (2 * x 0 + 1) * 2 ^ (x 1).size
  have hclock : Cobham clock := Cobham.shiftLeftLen' (Cobham.s1' (Cobham.proj 0)) (Cobham.proj 1)
  let cap : (Fin 2 → ℕ) → ℕ := fun x => smash (2 * x 0 + 1) (2 * x 1 + 1)
  have hcap : Cobham cap :=
    Cobham.smash' (Cobham.s1' (Cobham.proj 0)) (Cobham.s1' (Cobham.proj 1))
  let stepC : (Fin 4 → ℕ) → ℕ := fun w =>
    let v := step w
    if (v / 2 ^ (smash (2 * w 2 + 1) (2 * w 3 + 1)).size) = 0 then v
    else smash (2 * w 2 + 1) (2 * w 3 + 1)
  have hstepC : Cobham stepC := by
    have hcap4 : Cobham (fun w : Fin 4 → ℕ => smash (2 * w 2 + 1) (2 * w 3 + 1)) :=
      Cobham.smash' (Cobham.s1' (Cobham.proj 2)) (Cobham.s1' (Cobham.proj 3))
    exact Cobham.cond' (Cobham.shiftRightLen' hstep hcap4) hstep hcap4
  have hstepC_le : ∀ m z (x : Fin 2 → ℕ),
      z ≤ 2 ^ (cap x).size → stepC (Fin.cons m (Fin.cons z x)) ≤ 2 ^ (cap x).size := by
    intro m z x _
    dsimp [stepC, cap]
    simp only [fin_cons_two, fin_cons_three, fin_cons_one]
    by_cases h : step (Fin.cons m (Fin.cons z x)) /
        2 ^ (smash (2 * x 0 + 1) (2 * x 1 + 1)).size = 0
    · simp only [h, ↓reduceIte]
      exact ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp h).le
    · simp only [h, ↓reduceIte]
      exact (Nat.lt_size_self _).le
  have hloop := Cobham.msbLoop (k := 2) (init := fun _ => 0) (clock := clock)
    (step := stepC) (B := fun x => 2 ^ (cap x).size)
    Cobham.zero hclock hstepC (Cobham.pow2Size hcap) hstepC_le (fun _ => Nat.zero_le _)
  refine hloop.of_eq fun x => ?_
  set L := (clock x).size
  have hL : max (x 0).size (x 1).size ≤ L := by
    have hsz : L = (x 0).size + 1 + (x 1).size := size_shiftLeft_s1 (x 0) (x 1)
    omega
  have hinv : ∀ i ≤ L, msbAux (fun _ => 0) stepC L x i = x 0 / 2 ^ (L - i) + x 1 / 2 ^ (L - i) := by
    intro i hi
    induction i with
    | zero =>
      have ha : x 0 < 2 ^ L :=
        (Nat.lt_size_self (x 0)).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      have hb : x 1 < 2 ^ L :=
        (Nat.lt_size_self (x 1)).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      simp [msbAux, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
    | succ i ih =>
      rw [msbAux, ih (by omega)]
      have hmask := size_div_two_pow_size_two_pow (L := L) (i := i) (by omega)
      have hstep_eq : step (Fin.cons (2 ^ L / 2 ^ (2 ^ (i + 1)).size)
          (Fin.cons (x 0 / 2 ^ (L - i) + x 1 / 2 ^ (L - i)) x)) =
          x 0 / 2 ^ (L - (i + 1)) + x 1 / 2 ^ (L - (i + 1)) := by
        have hstep_val := add_step_val (x 0) (x 1) L i (by omega)
        dsimp [step]
        simp only [Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three, hmask]
        have hm0 : (x 0 / 2 ^ (L - 1 - i)) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hm1 : (x 1 / 2 ^ (L - 1 - i)) % 2 < 2 := Nat.mod_lt _ (by omega)
        split_ifs <;> omega
      dsimp [stepC]
      rw [hstep_eq]
      simp only [fin_cons_two, fin_cons_three, fin_cons_one]
      have hlt : x 0 / 2 ^ (L - (i + 1)) + x 1 / 2 ^ (L - (i + 1)) < 2 ^ (cap x).size := by
        have hle : x 0 / 2 ^ (L - (i + 1)) + x 1 / 2 ^ (L - (i + 1)) ≤ cap x :=
          (Nat.add_le_add (Nat.div_le_self _ _) (Nat.div_le_self _ _)).trans
            (add_le_smash_s1 (x 0) (x 1))
        exact hle.trans_lt (Nat.lt_size_self _)
      simp [cap, Nat.div_eq_of_lt hlt]
  simpa using hinv L le_rfl

/-- `a x + b x` stays in Cobham. -/
theorem add' {k : ℕ} {a b : (Fin k → ℕ) → ℕ} (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => a x + b x) :=
  (Cobham.comp2 Cobham.add ha hb).of_eq fun _ => rfl

/-- Comparison indicator `leInd a b = if a ≤ b then 1 else 0` belongs to Cobham's algebra. -/
theorem leInd : Cobham (fun x : Fin 2 → ℕ => if x 0 ≤ x 1 then 1 else 0) := by
  let step : (Fin 4 → ℕ) → ℕ := fun w =>
    let ba := (w 2 / 2 ^ (w 0).size) % 2
    let bb := (w 3 / 2 ^ (w 0).size) % 2
    if w 1 = 0 then
      if ba = 0 then (if bb = 0 then 0 else 1)
      else (if bb = 0 then 2 else 0)
    else w 1
  have hstep : Cobham step := by
    have hba : Cobham (fun w : Fin 4 → ℕ => (w 2 / 2 ^ (w 0).size) % 2) :=
      Cobham.mod2' (Cobham.shiftRightLen' (Cobham.proj 2) (Cobham.proj 0))
    have hbb : Cobham (fun w : Fin 4 → ℕ => (w 3 / 2 ^ (w 0).size) % 2) :=
      Cobham.mod2' (Cobham.shiftRightLen' (Cobham.proj 3) (Cobham.proj 0))
    exact Cobham.cond' (Cobham.proj 1)
      (Cobham.cond' hba
        (Cobham.cond' hbb Cobham.zero (Cobham.const 1))
        (Cobham.cond' hbb (Cobham.const 2) Cobham.zero))
      (Cobham.proj 1)
  let clock : (Fin 2 → ℕ) → ℕ := fun x => (2 * x 0 + 1) * 2 ^ (x 1).size
  have hclock : Cobham clock := Cobham.shiftLeftLen' (Cobham.s1' (Cobham.proj 0)) (Cobham.proj 1)
  have hloop := Cobham.msbLoop (k := 2) (init := fun _ => 0) (clock := clock)
    (step := step) (B := fun _ => 2)
    Cobham.zero hclock hstep (Cobham.const 2)
    (fun m z x hz => by
      dsimp [step]
      simp only [Fin.cons_zero, fin_cons_one]
      split_ifs <;> omega)
    (fun _ => by omega)
  have hfin : Cobham (fun x : Fin 2 → ℕ =>
      if msbAux (fun _ => 0) step (clock x).size x (clock x).size - 1 = 0 then 1 else 0) :=
    Cobham.cond' (Cobham.pred' hloop) (Cobham.const 1) Cobham.zero
  refine hfin.of_eq fun x => ?_
  set L := (clock x).size
  have hL : max (x 0).size (x 1).size ≤ L := by
    have hsz : L = (x 0).size + 1 + (x 1).size := size_shiftLeft_s1 (x 0) (x 1)
    omega
  have hinv : ∀ i ≤ L,
      msbAux (fun _ => 0) step L x i =
        if x 0 / 2 ^ (L - i) = x 1 / 2 ^ (L - i) then 0
        else if x 0 / 2 ^ (L - i) < x 1 / 2 ^ (L - i) then 1 else 2 := by
    intro i hi
    induction i with
    | zero =>
      have ha : x 0 < 2 ^ L :=
        (Nat.lt_size_self (x 0)).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      have hb : x 1 < 2 ^ L :=
        (Nat.lt_size_self (x 1)).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      simp [msbAux, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
    | succ i ih =>
      rw [msbAux, ih (by omega)]
      have hmask := size_div_two_pow_size_two_pow (L := L) (i := i) (by omega)
      have hsub : L - i = (L - 1 - i) + 1 := by omega
      have hsub' : L - (i + 1) = L - 1 - i := by omega
      set a' := x 0 / 2 ^ (L - 1 - i)
      set b' := x 1 / 2 ^ (L - 1 - i)
      have ha_eq : x 0 / 2 ^ (L - i) = a' / 2 := by
        rw [hsub, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have hb_eq : x 1 / 2 ^ (L - i) = b' / 2 := by
        rw [hsub, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have ha_div := Nat.div_add_mod a' 2
      have hb_div := Nat.div_add_mod b' 2
      have ha_mod : a' % 2 < 2 := Nat.mod_lt _ (by omega)
      have hb_mod : b' % 2 < 2 := Nat.mod_lt _ (by omega)
      dsimp [step]
      simp only [Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three, hmask, hsub']
      rw [ha_eq, hb_eq]
      rcases lt_trichotomy (a' / 2) (b' / 2) with hlt | heq | hgt
      · have hne : a' / 2 ≠ b' / 2 := by omega
        have hlt' : x 0 / 2 ^ (L - 1 - i) < x 1 / 2 ^ (L - 1 - i) := by omega
        have hne' : x 0 / 2 ^ (L - 1 - i) ≠ x 1 / 2 ^ (L - 1 - i) := by omega
        simp [hne, hlt, hne', hlt']
      · simp only [heq, ↓reduceIte]
        split_ifs <;> omega
      · have hne : a' / 2 ≠ b' / 2 := by omega
        have hnl : ¬ a' / 2 < b' / 2 := by omega
        have hne' : x 0 / 2 ^ (L - 1 - i) ≠ x 1 / 2 ^ (L - 1 - i) := by omega
        have hnl' : ¬ x 0 / 2 ^ (L - 1 - i) < x 1 / 2 ^ (L - 1 - i) := by omega
        simp [hne, hnl, hne', hnl']
  have hfinal := hinv L le_rfl
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hfinal
  rw [hfinal]
  split_ifs <;> omega

/-- `if a x ≤ b x then 1 else 0` stays in Cobham. -/
theorem leInd' {k : ℕ} {a b : (Fin k → ℕ) → ℕ} (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => if a x ≤ b x then 1 else 0) :=
  (Cobham.comp2 Cobham.leInd ha hb).of_eq fun _ => rfl

/-- `if a x ≤ b x then t x else e x` stays in Cobham. -/
theorem iteLe {k : ℕ} {a b t e : (Fin k → ℕ) → ℕ}
    (ha : Cobham a) (hb : Cobham b) (ht : Cobham t) (he : Cobham e) :
    Cobham (fun x => if a x ≤ b x then t x else e x) :=
  (Cobham.cond' (Cobham.leInd' ha hb) he ht).of_eq fun x => by
    by_cases h : a x ≤ b x <;> simp [h]

/-- `if a x < b x then t x else e x` stays in Cobham. -/
theorem iteLt {k : ℕ} {a b t e : (Fin k → ℕ) → ℕ}
    (ha : Cobham a) (hb : Cobham b) (ht : Cobham t) (he : Cobham e) :
    Cobham (fun x => if a x < b x then t x else e x) :=
  (Cobham.iteLe hb ha he ht).of_eq fun x => by
    by_cases h : a x < b x
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.le_of_not_lt h]

/-- `if a x = b x then t x else e x` stays in Cobham. -/
theorem iteEq {k : ℕ} {a b t e : (Fin k → ℕ) → ℕ}
    (ha : Cobham a) (hb : Cobham b) (ht : Cobham t) (he : Cobham e) :
    Cobham (fun x => if a x = b x then t x else e x) :=
  (Cobham.iteLe ha hb (Cobham.iteLe hb ha ht he) he).of_eq fun x => by
    by_cases h : a x = b x
    · simp [h]
    · by_cases h1 : a x ≤ b x
      · have h2 : ¬ b x ≤ a x := by omega
        simp [h, h1, h2]
      · simp [h, h1]

/-- `min (a x) (b x)` stays in Cobham. -/
theorem min' {k : ℕ} {a b : (Fin k → ℕ) → ℕ} (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => min (a x) (b x)) :=
  (Cobham.iteLe ha hb ha hb).of_eq fun x => by simp [min_def]

/-- `max (a x) (b x)` stays in Cobham. -/
theorem max' {k : ℕ} {a b : (Fin k → ℕ) → ℕ} (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => max (a x) (b x)) :=
  (Cobham.iteLe ha hb hb ha).of_eq fun x => by simp [max_def]

/-- Truncated subtraction `a - b` belongs to Cobham's algebra. -/
theorem sub : Cobham (fun x : Fin 2 → ℕ => x 0 - x 1) := by
  let step : (Fin 4 → ℕ) → ℕ := fun w =>
    let ba := (w 2 / 2 ^ (w 0).size) % 2
    let bb := (w 3 / 2 ^ (w 0).size) % 2
    let raw :=
      if ba = 0 then
        if bb = 0 then 2 * w 1 else 2 * w 1 - 1
      else
        if bb = 0 then 2 * w 1 + 1 else 2 * w 1
    min raw (w 2)
  have hstep : Cobham step := by
    have hba : Cobham (fun w : Fin 4 → ℕ => (w 2 / 2 ^ (w 0).size) % 2) :=
      Cobham.mod2' (Cobham.shiftRightLen' (Cobham.proj 2) (Cobham.proj 0))
    have hbb : Cobham (fun w : Fin 4 → ℕ => (w 3 / 2 ^ (w 0).size) % 2) :=
      Cobham.mod2' (Cobham.shiftRightLen' (Cobham.proj 3) (Cobham.proj 0))
    have hraw := Cobham.cond' hba
      (Cobham.cond' hbb (Cobham.s0' (Cobham.proj 1)) (Cobham.pred' (Cobham.s0' (Cobham.proj 1))))
      (Cobham.cond' hbb (Cobham.s1' (Cobham.proj 1)) (Cobham.s0' (Cobham.proj 1)))
    exact Cobham.min' hraw (Cobham.proj 2)
  have hloop := Cobham.msbLoop (k := 2) (init := fun _ => 0) (clock := fun x => x 0)
    (step := step) (B := fun x => x 0)
    Cobham.zero (Cobham.proj 0) hstep (Cobham.proj 0)
    (fun _ _ _ _ => Nat.min_le_right _ _) (fun _ => Nat.zero_le _)
  have hsub := Cobham.iteLe (Cobham.proj 1) (Cobham.proj 0) hloop Cobham.zero
  refine hsub.of_eq fun x => ?_
  by_cases hle : x 1 ≤ x 0
  · simp only [hle, ↓reduceIte]
    set L := (x 0).size
    have hinv : ∀ i ≤ L,
        msbAux (fun _ => 0) step L x i = x 0 / 2 ^ (L - i) - x 1 / 2 ^ (L - i) := by
      intro i hi
      induction i with
      | zero =>
        have ha : x 0 < 2 ^ L := Nat.lt_size_self (x 0)
        have hb : x 1 < 2 ^ L := hle.trans_lt ha
        simp [msbAux, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
      | succ i ih =>
        rw [msbAux, ih (by omega)]
        have hmask := size_div_two_pow_size_two_pow (L := L) (i := i) (by omega)
        have hsub_i : L - i = (L - 1 - i) + 1 := by omega
        have hsub' : L - (i + 1) = L - 1 - i := by omega
        set a' := x 0 / 2 ^ (L - 1 - i)
        set b' := x 1 / 2 ^ (L - 1 - i)
        have hab' : b' ≤ a' := Nat.div_le_div_right hle
        have ha_eq : x 0 / 2 ^ (L - i) = a' / 2 := by
          rw [hsub_i, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        have hb_eq : x 1 / 2 ^ (L - i) = b' / 2 := by
          rw [hsub_i, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        have ha_div := Nat.div_add_mod a' 2
        have hb_div := Nat.div_add_mod b' 2
        have ha_mod : a' % 2 < 2 := Nat.mod_lt _ (by omega)
        have hb_mod : b' % 2 < 2 := Nat.mod_lt _ (by omega)
        have ha_le : a' ≤ x 0 := Nat.div_le_self _ _
        dsimp [step]
        simp only [Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three, hmask, hsub',
          ha_eq, hb_eq]
        have hval : (if a' % 2 = 0 then if b' % 2 = 0 then 2 * (a' / 2 - b' / 2)
            else 2 * (a' / 2 - b' / 2) - 1
          else if b' % 2 = 0 then 2 * (a' / 2 - b' / 2) + 1 else 2 * (a' / 2 - b' / 2)) =
          a' - b' := by
          split_ifs <;> omega
        rw [hval]
        exact Nat.min_eq_left (by omega)
    simpa using hinv L le_rfl
  · simp only [hle, ↓reduceIte]
    omega

/-- `a x - b x` stays in Cobham. -/
theorem sub' {k : ℕ} {a b : (Fin k → ℕ) → ℕ} (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => a x - b x) :=
  (Cobham.comp2 Cobham.sub ha hb).of_eq fun _ => rfl

/-- Remainder `a % 2 ^ b.size` belongs to Cobham's algebra. -/
theorem rem2powLen' {k : ℕ} {a b : (Fin k → ℕ) → ℕ} (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => a x % 2 ^ (b x).size) :=
  (Cobham.sub' ha (Cobham.shiftLeftLen' (Cobham.shiftRightLen' ha hb) hb)).of_eq fun x => by
    have h := Nat.div_add_mod (a x) (2 ^ (b x).size)
    rw [Nat.mul_comm] at h
    omega

/-- Multiplication `a * b` belongs to Cobham's algebra. -/
theorem mul : Cobham (fun x : Fin 2 → ℕ => x 0 * x 1) := by
  let cap : (Fin 2 → ℕ) → ℕ := fun x => smash (2 * x 0 + 1) (2 * x 1 + 1)
  have hcap : Cobham cap :=
    Cobham.smash' (Cobham.s1' (Cobham.proj 0)) (Cobham.s1' (Cobham.proj 1))
  let step : (Fin 4 → ℕ) → ℕ := fun w =>
    let ba := (w 2 / 2 ^ (w 0).size) % 2
    let raw := if ba = 0 then 2 * w 1 else 2 * w 1 + w 3
    min raw (smash (2 * w 2 + 1) (2 * w 3 + 1))
  have hstep : Cobham step := by
    have hba : Cobham (fun w : Fin 4 → ℕ => (w 2 / 2 ^ (w 0).size) % 2) :=
      Cobham.mod2' (Cobham.shiftRightLen' (Cobham.proj 2) (Cobham.proj 0))
    have hraw := Cobham.cond' hba (Cobham.s0' (Cobham.proj 1))
      (Cobham.add' (Cobham.s0' (Cobham.proj 1)) (Cobham.proj 3))
    have hcap4 : Cobham (fun w : Fin 4 → ℕ => smash (2 * w 2 + 1) (2 * w 3 + 1)) :=
      Cobham.smash' (Cobham.s1' (Cobham.proj 2)) (Cobham.s1' (Cobham.proj 3))
    exact Cobham.min' hraw hcap4
  have hloop := Cobham.msbLoop (k := 2) (init := fun _ => 0) (clock := fun x => x 0)
    (step := step) (B := cap)
    Cobham.zero (Cobham.proj 0) hstep hcap
    (fun m z x _ => by
      dsimp [step, cap]
      simp only [fin_cons_two, fin_cons_three, fin_cons_one, Fin.cons_zero]
      exact Nat.min_le_right _ _)
    (fun _ => Nat.zero_le _)
  refine hloop.of_eq fun x => ?_
  set L := (x 0).size
  have hinv : ∀ i ≤ L, msbAux (fun _ => 0) step L x i = (x 0 / 2 ^ (L - i)) * x 1 := by
    intro i hi
    induction i with
    | zero =>
      have ha : x 0 / 2 ^ L = 0 := Nat.div_eq_of_lt (Nat.lt_size_self (x 0))
      simp [msbAux, ha]
    | succ i ih =>
      rw [msbAux, ih (by omega)]
      have hmask := size_div_two_pow_size_two_pow (L := L) (i := i) (by omega)
      have hsub_i : L - i = (L - 1 - i) + 1 := by omega
      have hsub' : L - (i + 1) = L - 1 - i := by omega
      set a' := x 0 / 2 ^ (L - 1 - i)
      have ha_eq : x 0 / 2 ^ (L - i) = a' / 2 := by
        rw [hsub_i, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have ha_div := Nat.div_add_mod a' 2
      have ha_mod : a' % 2 < 2 := Nat.mod_lt _ (by omega)
      dsimp [step]
      simp only [Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three, hmask, hsub', ha_eq]
      have hval : (if a' % 2 = 0 then 2 * (a' / 2 * x 1) else 2 * (a' / 2 * x 1) + x 1) =
          a' * x 1 := by
        split_ifs with hm
        · have h2 : 2 * (a' / 2) = a' := by omega
          calc 2 * (a' / 2 * x 1) = 2 * (a' / 2) * x 1 := by ring
            _ = a' * x 1 := by rw [h2]
        · have h2 : 2 * (a' / 2) + 1 = a' := by omega
          calc 2 * (a' / 2 * x 1) + x 1 = (2 * (a' / 2) + 1) * x 1 := by ring
            _ = a' * x 1 := by rw [h2]
      rw [hval]
      exact Nat.min_eq_left
        ((Nat.mul_le_mul_right _ (Nat.div_le_self _ _)).trans (mul_le_smash_s1 (x 0) (x 1)))
  simpa using hinv L le_rfl

/-- `a x * b x` stays in Cobham. -/
theorem mul' {k : ℕ} {a b : (Fin k → ℕ) → ℕ} (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => a x * b x) :=
  (Cobham.comp2 Cobham.mul ha hb).of_eq fun _ => rfl

private lemma mod_step_eq (v b bit : ℕ) (hbit : bit < 2) :
    (2 * v + bit) % b =
      if b = 0 then 2 * (v % b) + bit
      else if b ≤ 2 * (v % b) + bit then 2 * (v % b) + bit - b
      else 2 * (v % b) + bit := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    have hmod_lt : v % b < b := Nat.mod_lt v hb_pos
    have hdiv := Nat.div_add_mod v b
    have hm1 : 2 * (v / b) * b = 2 * (b * (v / b)) := by ring
    have hm2 : (2 * (v / b) + 1) * b = 2 * (b * (v / b)) + b := by ring
    have hm3 : (2 * (v / b) + 1 + 1) * b = 2 * (b * (v / b)) + 2 * b := by ring
    have hm4 : b * (2 * (v / b)) = 2 * (b * (v / b)) := by ring
    have hm5 : b * (2 * (v / b) + 1) = 2 * (b * (v / b)) + b := by ring
    simp only [hb, ↓reduceIte]
    split_ifs with hle
    · have hq : (2 * v + bit) / b = 2 * (v / b) + 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      have hr := Nat.div_add_mod (2 * v + bit) b
      rw [hq] at hr
      omega
    · have hq : (2 * v + bit) / b = 2 * (v / b) := by
        apply Nat.div_eq_of_lt_le <;> omega
      have hr := Nat.div_add_mod (2 * v + bit) b
      rw [hq] at hr
      omega

private lemma div_step_eq (v b bit : ℕ) (hbit : bit < 2) :
    (2 * v + bit) / b =
      if b = 0 then 0
      else if b ≤ 2 * (v % b) + bit then 2 * (v / b) + 1
      else 2 * (v / b) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    have hmod_lt : v % b < b := Nat.mod_lt v hb_pos
    have hdiv := Nat.div_add_mod v b
    have hm1 : 2 * (v / b) * b = 2 * (b * (v / b)) := by ring
    have hm2 : (2 * (v / b) + 1) * b = 2 * (b * (v / b)) + b := by ring
    have hm3 : (2 * (v / b) + 1 + 1) * b = 2 * (b * (v / b)) + 2 * b := by ring
    simp only [hb, ↓reduceIte]
    split_ifs with hle
    · apply Nat.div_eq_of_lt_le <;> omega
    · apply Nat.div_eq_of_lt_le <;> omega

/-- Remainder `a % b` belongs to Cobham's algebra. -/
theorem mod : Cobham (fun x : Fin 2 → ℕ => x 0 % x 1) := by
  let step : (Fin 4 → ℕ) → ℕ := fun w =>
    let r' := 2 * w 1 + (w 2 / 2 ^ (w 0).size) % 2
    let raw := if w 3 = 0 then r' else if w 3 ≤ r' then r' - w 3 else r'
    min raw (w 2)
  have hstep : Cobham step := by
    have hr' : Cobham (fun w : Fin 4 → ℕ => 2 * w 1 + (w 2 / 2 ^ (w 0).size) % 2) :=
      Cobham.add' (Cobham.s0' (Cobham.proj 1))
        (Cobham.mod2' (Cobham.shiftRightLen' (Cobham.proj 2) (Cobham.proj 0)))
    have hraw := Cobham.cond' (Cobham.proj 3) hr'
      (Cobham.iteLe (Cobham.proj 3) hr' (Cobham.sub' hr' (Cobham.proj 3)) hr')
    exact Cobham.min' hraw (Cobham.proj 2)
  have hloop := Cobham.msbLoop (k := 2) (init := fun _ => 0) (clock := fun x => x 0)
    (step := step) (B := fun x => x 0)
    Cobham.zero (Cobham.proj 0) hstep (Cobham.proj 0)
    (fun _ _ _ _ => Nat.min_le_right _ _) (fun _ => Nat.zero_le _)
  refine hloop.of_eq fun x => ?_
  set L := (x 0).size
  have hinv : ∀ i ≤ L, msbAux (fun _ => 0) step L x i = (x 0 / 2 ^ (L - i)) % x 1 := by
    intro i hi
    induction i with
    | zero =>
      have ha : x 0 / 2 ^ L = 0 := Nat.div_eq_of_lt (Nat.lt_size_self (x 0))
      simp [msbAux, ha]
    | succ i ih =>
      rw [msbAux, ih (by omega)]
      have hmask := size_div_two_pow_size_two_pow (L := L) (i := i) (by omega)
      have hsub_i : L - i = (L - 1 - i) + 1 := by omega
      have hsub' : L - (i + 1) = L - 1 - i := by omega
      set a' := x 0 / 2 ^ (L - 1 - i)
      have ha_eq : x 0 / 2 ^ (L - i) = a' / 2 := by
        rw [hsub_i, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have ha_div : 2 * (a' / 2) + a' % 2 = a' := Nat.div_add_mod a' 2
      have hstep_mod := mod_step_eq (a' / 2) (x 1) (a' % 2) (Nat.mod_lt _ (by omega))
      rw [ha_div] at hstep_mod
      dsimp [step]
      simp only [Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three, hmask, hsub', ha_eq]
      rw [← hstep_mod]
      exact Nat.min_eq_left ((Nat.mod_le _ _).trans (Nat.div_le_self _ _))
  simpa using hinv L le_rfl

/-- `a x % b x` stays in Cobham. -/
theorem mod' {k : ℕ} {a b : (Fin k → ℕ) → ℕ} (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => a x % b x) :=
  (Cobham.comp2 Cobham.mod ha hb).of_eq fun _ => rfl

/-- Integer division `a / b` belongs to Cobham's algebra. -/
theorem div : Cobham (fun x : Fin 2 → ℕ => x 0 / x 1) := by
  let step : (Fin 4 → ℕ) → ℕ := fun w =>
    let v := (w 2 / 2 ^ (w 0).size) / 2
    let bit := (w 2 / 2 ^ (w 0).size) % 2
    let r' := 2 * (v % w 3) + bit
    let raw := if w 3 = 0 then 0 else if w 3 ≤ r' then 2 * w 1 + 1 else 2 * w 1
    min raw (w 2)
  have hstep : Cobham step := by
    have ha' : Cobham (fun w : Fin 4 → ℕ => w 2 / 2 ^ (w 0).size) :=
      Cobham.shiftRightLen' (Cobham.proj 2) (Cobham.proj 0)
    have hv := Cobham.div2' ha'
    have hbit := Cobham.mod2' ha'
    have hr' := Cobham.add' (Cobham.s0' (Cobham.mod' hv (Cobham.proj 3))) hbit
    have hraw := Cobham.cond' (Cobham.proj 3) Cobham.zero
      (Cobham.iteLe (Cobham.proj 3) hr' (Cobham.s1' (Cobham.proj 1)) (Cobham.s0' (Cobham.proj 1)))
    exact Cobham.min' hraw (Cobham.proj 2)
  have hloop := Cobham.msbLoop (k := 2) (init := fun _ => 0) (clock := fun x => x 0)
    (step := step) (B := fun x => x 0)
    Cobham.zero (Cobham.proj 0) hstep (Cobham.proj 0)
    (fun _ _ _ _ => Nat.min_le_right _ _) (fun _ => Nat.zero_le _)
  refine hloop.of_eq fun x => ?_
  set L := (x 0).size
  have hinv : ∀ i ≤ L, msbAux (fun _ => 0) step L x i = (x 0 / 2 ^ (L - i)) / x 1 := by
    intro i hi
    induction i with
    | zero =>
      have ha : x 0 / 2 ^ L = 0 := Nat.div_eq_of_lt (Nat.lt_size_self (x 0))
      simp [msbAux, ha]
    | succ i ih =>
      rw [msbAux, ih (by omega)]
      have hmask := size_div_two_pow_size_two_pow (L := L) (i := i) (by omega)
      have hsub_i : L - i = (L - 1 - i) + 1 := by omega
      have hsub' : L - (i + 1) = L - 1 - i := by omega
      set a' := x 0 / 2 ^ (L - 1 - i)
      have ha_eq : x 0 / 2 ^ (L - i) = a' / 2 := by
        rw [hsub_i, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have ha_div : 2 * (a' / 2) + a' % 2 = a' := Nat.div_add_mod a' 2
      have hstep_div := div_step_eq (a' / 2) (x 1) (a' % 2) (Nat.mod_lt _ (by omega))
      rw [ha_div] at hstep_div
      dsimp [step]
      simp only [Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three, hmask, hsub', ha_eq]
      rw [← hstep_div]
      exact Nat.min_eq_left ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))
  simpa using hinv L le_rfl

/-- `a x / b x` stays in Cobham. -/
theorem div' {k : ℕ} {a b : (Fin k → ℕ) → ℕ} (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => a x / b x) :=
  (Cobham.comp2 Cobham.div ha hb).of_eq fun _ => rfl

end Cobham

/-! ### Bit-interleaving pairing (`interleave`, `unpairLeft`, `unpairRight`) -/

/-- Bit-interleaving pairing on `ℕ`: places bit `i` of `a` at position `2 * i` and bit `i` of `b`
at position `2 * i + 1`. -/
def interleave (a b : ℕ) : ℕ :=
  if h : a = 0 ∧ b = 0 then 0
  else 4 * interleave (a / 2) (b / 2) + 2 * (b % 2) + a % 2
termination_by a + b
decreasing_by
  have : a ≠ 0 ∨ b ≠ 0 := not_and_or.mp h
  omega

/-- Left projection of bit-interleaving pairing: extracts even-indexed bits `2 * i`. -/
def unpairLeft (c : ℕ) : ℕ :=
  if h : c = 0 then 0
  else 2 * unpairLeft (c / 4) + c % 2
termination_by c
decreasing_by omega

/-- Right projection of bit-interleaving pairing: extracts odd-indexed bits `2 * i + 1`. -/
def unpairRight (c : ℕ) : ℕ :=
  if h : c = 0 then 0
  else 2 * unpairRight (c / 4) + (c / 2) % 2
termination_by c
decreasing_by omega

@[simp] theorem interleave_zero_zero : interleave 0 0 = 0 := by
  rw [interleave]; simp

theorem interleave_step (a b : ℕ) :
    interleave a b = 4 * interleave (a / 2) (b / 2) + 2 * (b % 2) + a % 2 := by
  rw [interleave]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp
  · rfl

@[simp] theorem unpairLeft_zero : unpairLeft 0 = 0 := by
  rw [unpairLeft]; simp

theorem unpairLeft_step (c : ℕ) : unpairLeft c = 2 * unpairLeft (c / 4) + c % 2 := by
  rw [unpairLeft]
  split_ifs with h
  · subst h; simp
  · rfl

@[simp] theorem unpairRight_zero : unpairRight 0 = 0 := by
  rw [unpairRight]; simp

theorem unpairRight_step (c : ℕ) : unpairRight c = 2 * unpairRight (c / 4) + (c / 2) % 2 := by
  rw [unpairRight]
  split_ifs with h
  · subst h; simp
  · rfl

/-- `unpairLeft` inverts `interleave` on the first coordinate. -/
@[simp] theorem unpairLeft_interleave (a b : ℕ) : unpairLeft (interleave a b) = a := by
  induction ha : a + b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · rw [interleave_step, unpairLeft_step]
      have hdiv : (4 * interleave (a / 2) (b / 2) + 2 * (b % 2) + a % 2) / 4 =
          interleave (a / 2) (b / 2) := by
        have := Nat.mod_lt a (by omega : 0 < 2)
        have := Nat.mod_lt b (by omega : 0 < 2)
        omega
      have hmod : (4 * interleave (a / 2) (b / 2) + 2 * (b % 2) + a % 2) % 2 = a % 2 := by
        have := Nat.mod_lt a (by omega : 0 < 2)
        omega
      rw [hdiv, hmod, ih (a / 2 + b / 2) (by have := not_and_or.mp h0; omega) (a / 2) (b / 2) rfl]
      exact Nat.div_add_mod a 2

/-- `unpairRight` inverts `interleave` on the second coordinate. -/
@[simp] theorem unpairRight_interleave (a b : ℕ) : unpairRight (interleave a b) = b := by
  induction ha : a + b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · rw [interleave_step, unpairRight_step]
      have hdiv4 : (4 * interleave (a / 2) (b / 2) + 2 * (b % 2) + a % 2) / 4 =
          interleave (a / 2) (b / 2) := by
        have := Nat.mod_lt a (by omega : 0 < 2)
        have := Nat.mod_lt b (by omega : 0 < 2)
        omega
      have hdiv2 : (4 * interleave (a / 2) (b / 2) + 2 * (b % 2) + a % 2) / 2 % 2 = b % 2 := by
        have := Nat.mod_lt a (by omega : 0 < 2)
        have := Nat.mod_lt b (by omega : 0 < 2)
        omega
      rw [hdiv4, hdiv2, ih (a / 2 + b / 2) (by have := not_and_or.mp h0; omega) (a / 2) (b / 2) rfl]
      exact Nat.div_add_mod b 2

/-- `unpairLeft c ≤ c`. -/
theorem unpairLeft_le (c : ℕ) : unpairLeft c ≤ c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    by_cases h : c = 0
    · subst h; simp
    · rw [unpairLeft_step]
      have := ih (c / 4) (by omega)
      omega

/-- `unpairRight c ≤ c`. -/
theorem unpairRight_le (c : ℕ) : unpairRight c ≤ c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    by_cases h : c = 0
    · subst h; simp
    · rw [unpairRight_step]
      have := ih (c / 4) (by omega)
      omega

/-- `interleave` is bounded by `2 ^ (2 * max a.size b.size)`. -/
theorem interleave_lt_two_pow (a b : ℕ) : interleave a b < 2 ^ (2 * max a.size b.size) := by
  have hgen : ∀ k a b, a < 2 ^ k → b < 2 ^ k → interleave a b < 2 ^ (2 * k) := by
    intro k
    induction k with
    | zero =>
      intro a b ha hb
      have ha0 : a = 0 := by simpa using ha
      have hb0 : b = 0 := by simpa using hb
      subst ha0; subst hb0; simp
    | succ k ih =>
      intro a b ha hb
      rw [interleave_step]
      have ha' : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
      have hb' : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
      have hrec := ih (a / 2) (b / 2) ha' hb'
      have hma : a % 2 < 2 := Nat.mod_lt _ (by omega)
      have hmb : b % 2 < 2 := Nat.mod_lt _ (by omega)
      have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_add]; ring
      omega
  exact hgen (max a.size b.size) a b
    ((Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    ((Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

/-- Explicit Cobham-monotone upper bound for `interleave a b`. -/
def interleaveBound (a b : ℕ) : ℕ :=
  smash (2 * a + 1) (2 * b + 1) * smash (2 * a + 1) (2 * b + 1)

/-- `interleave a b ≤ interleaveBound a b`. -/
theorem interleave_le_bound (a b : ℕ) : interleave a b ≤ interleaveBound a b := by
  have h1 := interleave_lt_two_pow a b
  have h2 : 2 ^ (2 * max a.size b.size) ≤ interleaveBound a b := by
    dsimp [interleaveBound, smash]
    rw [← Nat.pow_add]
    refine Nat.pow_le_pow_right (by omega) ?_
    rw [size_two_mul_add_one, size_two_mul_add_one]
    have ha : a.size ≤ (a.size + 1) * (b.size + 1) := by nlinarith
    have hb : b.size ≤ (a.size + 1) * (b.size + 1) := by nlinarith
    omega
  exact h1.le.trans h2

/-- `interleaveBound` is monotone in both arguments. -/
theorem interleaveBound_mono {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    interleaveBound a₁ b₁ ≤ interleaveBound a₂ b₂ :=
  Nat.mul_le_mul
    (smash_mono (by omega) (by omega))
    (smash_mono (by omega) (by omega))

/-- `interleave` belongs to Cobham's algebra. -/
theorem Cobham.interleave_mem : Cobham (fun x : Fin 2 → ℕ => interleave (x 0) (x 1)) := by
  let B : (Fin 2 → ℕ) → ℕ := fun x => interleaveBound (x 0) (x 1)
  have hB : Cobham B :=
    Cobham.mul'
      (Cobham.smash' (Cobham.s1' (Cobham.proj 0)) (Cobham.s1' (Cobham.proj 1)))
      (Cobham.smash' (Cobham.s1' (Cobham.proj 0)) (Cobham.s1' (Cobham.proj 1)))
  let step : (Fin 4 → ℕ) → ℕ := fun w =>
    let ba := (w 2 / 2 ^ (w 0).size) % 2
    let bb := (w 3 / 2 ^ (w 0).size) % 2
    min (4 * w 1 + 2 * bb + ba) (interleaveBound (w 2) (w 3))
  have hstep : Cobham step := by
    have hba : Cobham (fun w : Fin 4 → ℕ => (w 2 / 2 ^ (w 0).size) % 2) :=
      Cobham.mod2' (Cobham.shiftRightLen' (Cobham.proj 2) (Cobham.proj 0))
    have hbb : Cobham (fun w : Fin 4 → ℕ => (w 3 / 2 ^ (w 0).size) % 2) :=
      Cobham.mod2' (Cobham.shiftRightLen' (Cobham.proj 3) (Cobham.proj 0))
    have h4 : Cobham (fun w : Fin 4 → ℕ => 2 * (2 * w 1)) :=
      Cobham.s0' (Cobham.s0' (Cobham.proj 1))
    have hraw := Cobham.add' (Cobham.add' h4 (Cobham.s0' hbb)) hba
    have hraw' : Cobham (fun w : Fin 4 → ℕ =>
        4 * w 1 + 2 * ((w 3 / 2 ^ (w 0).size) % 2) + (w 2 / 2 ^ (w 0).size) % 2) :=
      hraw.of_eq fun w => by ring
    exact Cobham.min' hraw' (Cobham.comp2 hB (Cobham.proj 2) (Cobham.proj 3))
  let clock : (Fin 2 → ℕ) → ℕ := fun x => (2 * x 0 + 1) * 2 ^ (x 1).size
  have hclock : Cobham clock := Cobham.shiftLeftLen' (Cobham.s1' (Cobham.proj 0)) (Cobham.proj 1)
  have hloop := Cobham.msbLoop (k := 2) (init := fun _ => 0) (clock := clock)
    (step := step) (B := B) Cobham.zero hclock hstep hB
    (fun m z x _ => by
      dsimp [step, B]
      simp only [fin_cons_two, fin_cons_three, fin_cons_one, Fin.cons_zero]
      exact Nat.min_le_right _ _)
    (fun _ => Nat.zero_le _)
  refine hloop.of_eq fun x => ?_
  set L := (clock x).size
  have hL : max (x 0).size (x 1).size ≤ L := by
    have hsz : L = (x 0).size + 1 + (x 1).size := size_shiftLeft_s1 (x 0) (x 1)
    omega
  have hinv : ∀ i ≤ L,
      msbAux (fun _ => 0) step L x i = interleave (x 0 / 2 ^ (L - i)) (x 1 / 2 ^ (L - i)) := by
    intro i hi
    induction i with
    | zero =>
      have ha : x 0 < 2 ^ L :=
        (Nat.lt_size_self (x 0)).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      have hb : x 1 < 2 ^ L :=
        (Nat.lt_size_self (x 1)).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      simp [msbAux, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
    | succ i ih =>
      rw [msbAux, ih (by omega)]
      have hmask := size_div_two_pow_size_two_pow (L := L) (i := i) (by omega)
      have hsub_i : L - i = (L - 1 - i) + 1 := by omega
      have hsub' : L - (i + 1) = L - 1 - i := by omega
      set a' := x 0 / 2 ^ (L - 1 - i)
      set b' := x 1 / 2 ^ (L - 1 - i)
      have ha_eq : x 0 / 2 ^ (L - i) = a' / 2 := by
        rw [hsub_i, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have hb_eq : x 1 / 2 ^ (L - i) = b' / 2 := by
        rw [hsub_i, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      dsimp [step]
      simp only [Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three, hmask, hsub',
        ha_eq, hb_eq]
      rw [← interleave_step]
      exact Nat.min_eq_left
        ((interleave_le_bound a' b').trans
          (interleaveBound_mono (Nat.div_le_self _ _) (Nat.div_le_self _ _)))
  simpa using hinv L le_rfl

/-- `interleave (a x) (b x)` stays in Cobham. -/
theorem Cobham.interleave' {k : ℕ} {a b : (Fin k → ℕ) → ℕ} (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => interleave (a x) (b x)) :=
  (Cobham.comp2 Cobham.interleave_mem ha hb).of_eq fun _ => rfl

/-- `unpairLeft` belongs to Cobham's algebra. -/
theorem Cobham.unpairLeft_mem : Cobham (fun x : Fin 1 → ℕ => unpairLeft (x 0)) := by
  let step : (Fin 3 → ℕ) → ℕ := fun w =>
    let shifted := (w 2 / 2 ^ (w 0).size) / 2 ^ (w 0).size
    min (2 * w 1 + shifted % 2) (w 2)
  have hstep : Cobham step := by
    have hsh : Cobham (fun w : Fin 3 → ℕ => (w 2 / 2 ^ (w 0).size) / 2 ^ (w 0).size) :=
      Cobham.shiftRightLen' (Cobham.shiftRightLen' (Cobham.proj 2) (Cobham.proj 0)) (Cobham.proj 0)
    exact Cobham.min' (Cobham.add' (Cobham.s0' (Cobham.proj 1)) (Cobham.mod2' hsh)) (Cobham.proj 2)
  have hloop := Cobham.msbLoop (k := 1) (init := fun _ => 0) (clock := fun x => x 0)
    (step := step) (B := fun x => x 0)
    Cobham.zero (Cobham.proj 0) hstep (Cobham.proj 0)
    (fun _ _ _ _ => Nat.min_le_right _ _) (fun _ => Nat.zero_le _)
  refine hloop.of_eq fun x => ?_
  set L := (x 0).size
  have hinv : ∀ i ≤ L, msbAux (fun _ => 0) step L x i = unpairLeft (x 0 / 4 ^ (L - i)) := by
    intro i hi
    induction i with
    | zero =>
      have hlt : x 0 < 4 ^ L :=
        (Nat.lt_size_self (x 0)).trans_le (Nat.pow_le_pow_left (by omega) L)
      have hdiv : x 0 / 4 ^ L = 0 := Nat.div_eq_of_lt hlt
      simp [msbAux, hdiv]
    | succ i ih =>
      rw [msbAux, ih (by omega)]
      have hmask := size_div_two_pow_size_two_pow (L := L) (i := i) (by omega)
      have hsub_i : L - i = (L - 1 - i) + 1 := by omega
      have hsub' : L - (i + 1) = L - 1 - i := by omega
      have h4 : ∀ n, 4 ^ n = 2 ^ n * 2 ^ n := by
        intro n; rw [← Nat.mul_pow]
      set c' := x 0 / 4 ^ (L - 1 - i)
      have hc_eq : x 0 / 4 ^ (L - i) = c' / 4 := by
        rw [hsub_i, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have hsh_eq : (x 0 / 2 ^ (L - 1 - i)) / 2 ^ (L - 1 - i) = c' := by
        rw [Nat.div_div_eq_div_mul, ← h4]
      dsimp [step]
      simp only [Fin.cons_zero, fin_cons_one, fin_cons_two, hmask, hsub', hc_eq, hsh_eq]
      rw [← unpairLeft_step]
      exact Nat.min_eq_left ((unpairLeft_le c').trans (Nat.div_le_self _ _))
  simpa using hinv L le_rfl

/-- `unpairLeft (f x)` stays in Cobham. -/
theorem Cobham.unpairLeft' {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) :
    Cobham (fun x => unpairLeft (f x)) :=
  (Cobham.comp1 Cobham.unpairLeft_mem hf).of_eq fun _ => rfl

/-- `unpairRight` belongs to Cobham's algebra. -/
theorem Cobham.unpairRight_mem : Cobham (fun x : Fin 1 → ℕ => unpairRight (x 0)) := by
  let step : (Fin 3 → ℕ) → ℕ := fun w =>
    let shifted := (w 2 / 2 ^ (w 0).size) / 2 ^ (w 0).size
    min (2 * w 1 + (shifted / 2) % 2) (w 2)
  have hstep : Cobham step := by
    have hsh : Cobham (fun w : Fin 3 → ℕ => (w 2 / 2 ^ (w 0).size) / 2 ^ (w 0).size) :=
      Cobham.shiftRightLen' (Cobham.shiftRightLen' (Cobham.proj 2) (Cobham.proj 0)) (Cobham.proj 0)
    exact Cobham.min'
      (Cobham.add' (Cobham.s0' (Cobham.proj 1)) (Cobham.mod2' (Cobham.div2' hsh)))
      (Cobham.proj 2)
  have hloop := Cobham.msbLoop (k := 1) (init := fun _ => 0) (clock := fun x => x 0)
    (step := step) (B := fun x => x 0)
    Cobham.zero (Cobham.proj 0) hstep (Cobham.proj 0)
    (fun _ _ _ _ => Nat.min_le_right _ _) (fun _ => Nat.zero_le _)
  refine hloop.of_eq fun x => ?_
  set L := (x 0).size
  have hinv : ∀ i ≤ L, msbAux (fun _ => 0) step L x i = unpairRight (x 0 / 4 ^ (L - i)) := by
    intro i hi
    induction i with
    | zero =>
      have hlt : x 0 < 4 ^ L :=
        (Nat.lt_size_self (x 0)).trans_le (Nat.pow_le_pow_left (by omega) L)
      have hdiv : x 0 / 4 ^ L = 0 := Nat.div_eq_of_lt hlt
      simp [msbAux, hdiv]
    | succ i ih =>
      rw [msbAux, ih (by omega)]
      have hmask := size_div_two_pow_size_two_pow (L := L) (i := i) (by omega)
      have hsub_i : L - i = (L - 1 - i) + 1 := by omega
      have hsub' : L - (i + 1) = L - 1 - i := by omega
      have h4 : ∀ n, 4 ^ n = 2 ^ n * 2 ^ n := by
        intro n; rw [← Nat.mul_pow]
      set c' := x 0 / 4 ^ (L - 1 - i)
      have hc_eq : x 0 / 4 ^ (L - i) = c' / 4 := by
        rw [hsub_i, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have hsh_eq : (x 0 / 2 ^ (L - 1 - i)) / 2 ^ (L - 1 - i) = c' := by
        rw [Nat.div_div_eq_div_mul, ← h4]
      dsimp [step]
      simp only [Fin.cons_zero, fin_cons_one, fin_cons_two, hmask, hsub', hc_eq, hsh_eq]
      rw [← unpairRight_step]
      exact Nat.min_eq_left ((unpairRight_le c').trans (Nat.div_le_self _ _))
  simpa using hinv L le_rfl

/-- `unpairRight (f x)` stays in Cobham. -/
theorem Cobham.unpairRight' {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) :
    Cobham (fun x => unpairRight (f x)) :=
  (Cobham.comp1 Cobham.unpairRight_mem hf).of_eq fun _ => rfl

/-! ### Fixed-width sequence coding (`seqGet`, `seqEncode`) -/

/-- Extract entry `i` from a sequence coded as `interleave widthMask data`, where `widthMask`
has binary length `W = widthMask.size` and `data` stores entries in little-endian base `2 ^ W`.
When `widthMask = 0`, returns `0`. -/
def seqGet (seq i : ℕ) : ℕ :=
  let mask := unpairLeft seq
  let data := unpairRight seq
  if mask = 0 then 0
  else (data / 2 ^ (mask.size * i)) % 2 ^ mask.size

/-- Recursive top-down packing of entries `f 0, ..., f len` in base `2 ^ mask.size`. -/
def seqPackFold (mask : ℕ) (f : ℕ → ℕ) (len : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => seqPackFold mask f len i * 2 ^ mask.size + f (len - i) % 2 ^ mask.size

private theorem seqPackFold_lt (mask : ℕ) (f : ℕ → ℕ) (len i : ℕ) :
    seqPackFold mask f len i < 2 ^ (mask.size * i) := by
  induction i with
  | zero => simp [seqPackFold]
  | succ i ih =>
    rw [seqPackFold, show mask.size * (i + 1) = mask.size * i + mask.size by ring, Nat.pow_add]
    have hmod : f (len - i) % 2 ^ mask.size < 2 ^ mask.size := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hpos : 0 < 2 ^ mask.size := Nat.two_pow_pos _
    nlinarith

private theorem seqPackFold_div_mod (mask : ℕ) (f : ℕ → ℕ) (len i j : ℕ)
    (hj : j < i) (hi : i ≤ len + 1) :
    (seqPackFold mask f len i / 2 ^ (mask.size * j)) % 2 ^ mask.size =
      f (len + 1 - i + j) % 2 ^ mask.size := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    rw [seqPackFold]
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, show len + 1 - (i + 1) + 0 = len - i by
        omega]
      rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
    | succ j =>
      have hpow : 2 ^ (mask.size * (j + 1)) = 2 ^ mask.size * 2 ^ (mask.size * j) := by
        rw [show mask.size * (j + 1) = mask.size + mask.size * j by ring, Nat.pow_add]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hdiv1 : (seqPackFold mask f len i * 2 ^ mask.size + f (len - i) % 2 ^ mask.size) /
          2 ^ mask.size = seqPackFold mask f len i := by
        rw [Nat.mul_comm (seqPackFold mask f len i),
          Nat.mul_add_div (Nat.two_pow_pos _),
          Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), add_zero]
      rw [hdiv1, ih j (by omega) (by omega)]
      have hidx : len + 1 - i + j = len + 1 - (i + 1) + (j + 1) := by omega
      rw [hidx]

/-- Pack values `f 0, ..., f len` (each `< 2 ^ mask.size`, with `0 < mask`) into a sequence
code `interleave mask data`. -/
def seqEncode (mask : ℕ) (f : ℕ → ℕ) (len : ℕ) : ℕ :=
  interleave mask (seqPackFold mask f len (len + 1))

/-- Reading entry `j ≤ len` from `seqEncode mask f len` recovers `f j` whenever
`0 < mask` and `f j < 2 ^ mask.size`. -/
theorem seqGet_seqEncode {mask : ℕ} {f : ℕ → ℕ} {len j : ℕ}
    (hmask : 0 < mask) (hj : j ≤ len) (hbound : f j < 2 ^ mask.size) :
    seqGet (seqEncode mask f len) j = f j := by
  dsimp [seqGet, seqEncode]
  rw [unpairLeft_interleave, unpairRight_interleave]
  have hne : mask ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  rw [seqPackFold_div_mod mask f len (len + 1) j (by omega) le_rfl]
  have hidx : len + 1 - (len + 1) + j = j := by omega
  rw [hidx, Nat.mod_eq_of_lt hbound]

/-- Upper bound on `seqEncode mask f len` when `len ≤ b.size`. -/
theorem seqEncode_le_bound {mask b : ℕ} {f : ℕ → ℕ} {len : ℕ} (hlen : len ≤ b.size) :
    seqEncode mask f len ≤ interleaveBound mask (smash (2 * mask + 1) (2 * b + 1)) := by
  refine (interleave_le_bound _ _).trans (interleaveBound_mono le_rfl ?_)
  have hlt := seqPackFold_lt mask f len (len + 1)
  have hexp : mask.size * (len + 1) ≤ (2 * mask + 1).size * (2 * b + 1).size := by
    rw [size_two_mul_add_one, size_two_mul_add_one]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact hlt.le.trans (Nat.pow_le_pow_right (by omega) hexp)

/-- `seqGet` belongs to Cobham's algebra. -/
theorem Cobham.seqGet_mem : Cobham (fun x : Fin 2 → ℕ => seqGet (x 0) (x 1)) := by
  let step : (Fin 3 → ℕ) → ℕ := fun w =>
    let st := w 0
    let rem := unpairLeft st
    let cnt := unpairRight st
    let mask := unpairLeft (w 1)
    let i := w 2
    if cnt < i then interleave (rem / 2 ^ mask.size) (cnt + 1)
    else st
  have hstep : Cobham step := by
    have hrem : Cobham (fun w : Fin 3 → ℕ => unpairLeft (w 0)) := Cobham.unpairLeft' (Cobham.proj 0)
    have hcnt : Cobham (fun w : Fin 3 → ℕ => unpairRight (w 0)) :=
      Cobham.unpairRight' (Cobham.proj 0)
    have hmask : Cobham (fun w : Fin 3 → ℕ => unpairLeft (w 1)) :=
      Cobham.unpairLeft' (Cobham.proj 1)
    exact Cobham.iteLt hcnt (Cobham.proj 2)
      (Cobham.interleave' (Cobham.shiftRightLen' hrem hmask) (Cobham.succ' hcnt))
      (Cobham.proj 0)
  let init : (Fin 2 → ℕ) → ℕ := fun x => interleave (unpairRight (x 0)) 0
  have hinit : Cobham init := Cobham.interleave' (Cobham.unpairRight' (Cobham.proj 0)) Cobham.zero
  let B : (Fin 3 → ℕ) → ℕ := fun v => interleaveBound (v 1) (v 0)
  have hB : Cobham B :=
    Cobham.mul'
      (Cobham.smash' (Cobham.s1' (Cobham.proj 1)) (Cobham.s1' (Cobham.proj 0)))
      (Cobham.smash' (Cobham.s1' (Cobham.proj 1)) (Cobham.s1' (Cobham.proj 0)))
  have hiter_eq : ∀ n (x : Fin 2 → ℕ),
      (fun z => step (Fin.cons z x))^[n] (init x) =
        interleave (unpairRight (x 0) / 2 ^ ((unpairLeft (x 0)).size * min n (x 1)))
          (min n (x 1)) := by
    intro n x
    induction n with
    | zero => simp [init]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp [step]
      simp only [Fin.cons_zero, fin_cons_one, fin_cons_two, unpairLeft_interleave,
        unpairRight_interleave]
      by_cases hlt : min n (x 1) < x 1
      · have hn : n < x 1 := by omega
        have hmin1 : min n (x 1) = n := by omega
        have hmin2 : min (n + 1) (x 1) = n + 1 := by omega
        simp only [hmin1, hmin2, hn, ↓reduceIte]
        congr 1
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add,
          show (unpairLeft (x 0)).size * n + (unpairLeft (x 0)).size =
            (unpairLeft (x 0)).size * (n + 1) by ring]
      · have hmin : min (n + 1) (x 1) = min n (x 1) := by omega
        simp [hlt, hmin]
  have hiter := Cobham.iterLen (k := 2) (init := init) (step := step) (b := B)
    hinit hstep hB (fun y x => by
      rw [hiter_eq]
      dsimp [B]
      simp only [Fin.cons_zero, fin_cons_one]
      refine (interleave_le_bound _ _).trans (interleaveBound_mono ?_ ?_)
      · exact (Nat.div_le_self _ _).trans (unpairRight_le _)
      · exact (Nat.min_le_left _ _).trans (Nat.size_le_self y))
  let loopArgs : Fin 3 → (Fin 2 → ℕ) → ℕ :=
    Fin.cases (fun x => unpairRight (x 0)) (fun j' x => x j')
  have hloopArgs : ∀ j, Cobham (loopArgs j) := fun j =>
    Fin.cases (Cobham.unpairRight' (Cobham.proj 0)) (fun j' => Cobham.proj j') j
  have hloop : Cobham (fun x : Fin 2 → ℕ =>
      (fun z => step (Fin.cons z x))^[(unpairRight (x 0)).size] (init x)) := by
    refine (Cobham.comp hiter hloopArgs).of_eq fun x => ?_
    dsimp only
    have h0 : loopArgs 0 x = unpairRight (x 0) := rfl
    have htail : Fin.tail (fun j => loopArgs j x) = x := by funext j; rfl
    rw [h0, htail]
  have hfinal : Cobham (fun x : Fin 2 → ℕ =>
      if unpairLeft (x 0) = 0 then 0
      else unpairLeft ((fun z => step (Fin.cons z x))^[(unpairRight (x 0)).size] (init x)) %
        2 ^ (unpairLeft (x 0)).size) :=
    Cobham.cond' (Cobham.unpairLeft' (Cobham.proj 0)) Cobham.zero
      (Cobham.rem2powLen' (Cobham.unpairLeft' hloop) (Cobham.unpairLeft' (Cobham.proj 0)))
  refine hfinal.of_eq fun x => ?_
  dsimp [seqGet]
  by_cases hm : unpairLeft (x 0) = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, hiter_eq, unpairLeft_interleave]
    have hmsize : 1 ≤ (unpairLeft (x 0)).size := by
      have : 2 ^ 0 ≤ unpairLeft (x 0) := by omega
      exact Nat.lt_size.mpr this
    by_cases hle : x 1 ≤ (unpairRight (x 0)).size
    · rw [Nat.min_eq_right hle]
    · rw [Nat.min_eq_left (by omega)]
      have hbig1 : unpairRight (x 0) < 2 ^ ((unpairLeft (x 0)).size * (unpairRight (x 0)).size) :=
        (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega)
          (Nat.le_mul_of_pos_left _ hmsize))
      have hbig2 : unpairRight (x 0) < 2 ^ ((unpairLeft (x 0)).size * x 1) :=
        (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega)
          (by nlinarith))
      rw [Nat.div_eq_of_lt hbig1, Nat.div_eq_of_lt hbig2]

/-- `seqGet (s x) (i x)` stays in Cobham. -/
theorem Cobham.seqGet' {k : ℕ} {s i : (Fin k → ℕ) → ℕ} (hs : Cobham s) (hi : Cobham i) :
    Cobham (fun x => seqGet (s x) (i x)) :=
  (Cobham.comp2 Cobham.seqGet_mem hs hi).of_eq fun _ => rfl

/-- Given a Cobham family `f(i, x)` and length bound `b(x)`, packing `f(0, x), ..., f(|b(x)|, x)`
into `seqEncode (mask x) (fun i => f (Fin.cons i x)) (b x).size` belongs to Cobham's algebra. -/
theorem Cobham.seqEncode_mem {k : ℕ} {f : (Fin (k + 1) → ℕ) → ℕ}
    {mask b : (Fin k → ℕ) → ℕ}
    (hf : Cobham f) (hmask : Cobham mask) (hb : Cobham b) :
    Cobham (fun x => seqEncode (mask x) (fun i => f (Fin.cons i x)) (b x).size) := by
  let step : (Fin (k + 1) → ℕ) → ℕ := fun w =>
    let st := w 0
    let x := Fin.tail w
    let acc := unpairLeft st
    let idx := unpairRight st
    let m := mask x
    let len := (b x).size
    let acc' := acc * 2 ^ m.size + f (Fin.cons (len - idx) x) % 2 ^ m.size
    interleave acc' (idx + 1)
  have hstep : Cobham step := by
    have hacc : Cobham (fun w : Fin (k + 1) → ℕ => unpairLeft (w 0)) :=
      Cobham.unpairLeft' (Cobham.proj 0)
    have hidx : Cobham (fun w : Fin (k + 1) → ℕ => unpairRight (w 0)) :=
      Cobham.unpairRight' (Cobham.proj 0)
    have hm := Cobham.reindex hmask Fin.succ
    have hlen := Cobham.bitlen' (Cobham.reindex hb Fin.succ)
    let fArgs : Fin (k + 1) → (Fin (k + 1) → ℕ) → ℕ :=
      Fin.cases (fun w => (b (Fin.tail w)).size - unpairRight (w 0))
        (fun j' w => w j'.succ)
    have hfArgs : ∀ j, Cobham (fArgs j) := fun j =>
      Fin.cases (Cobham.sub' hlen hidx) (fun j' => Cobham.proj j'.succ) j
    have hfarg : Cobham (fun w : Fin (k + 1) → ℕ =>
        f (Fin.cons ((b (Fin.tail w)).size - unpairRight (w 0)) (Fin.tail w))) := by
      refine (Cobham.comp hf hfArgs).of_eq fun w => ?_
      congr 1; funext j; refine Fin.cases rfl (fun j' => rfl) j
    have hacc' := Cobham.add' (Cobham.shiftLeftLen' hacc hm) (Cobham.rem2powLen' hfarg hm)
    exact Cobham.interleave' hacc' (Cobham.succ' hidx)
  let B : (Fin (k + 1) → ℕ) → ℕ := fun v =>
    let y := v 0
    let x := Fin.tail v
    interleaveBound (smash (2 * mask x + 1) (2 * y + 1)) y
  have hB : Cobham B := by
    have hm := Cobham.reindex hmask Fin.succ
    have hsm := Cobham.smash' (Cobham.s1' hm) (Cobham.s1' (Cobham.proj 0))
    exact Cobham.mul'
      (Cobham.smash' (Cobham.s1' hsm) (Cobham.s1' (Cobham.proj 0)))
      (Cobham.smash' (Cobham.s1' hsm) (Cobham.s1' (Cobham.proj 0)))
  have hiter_eq : ∀ i x,
      (fun z => step (Fin.cons z x))^[i] 0 =
        interleave (seqPackFold (mask x) (fun j => f (Fin.cons j x)) (b x).size i) i := by
    intro i x
    induction i with
    | zero => simp [seqPackFold]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp [step]
      simp only [Fin.cons_zero, Fin.tail_cons, unpairLeft_interleave, unpairRight_interleave,
        seqPackFold]
  have hiter := Cobham.iterLen (k := k) (init := fun _ => 0) (step := step) (b := B)
    Cobham.zero hstep hB (fun y x => by
      rw [hiter_eq]
      dsimp [B]
      simp only [Fin.cons_zero, Fin.tail_cons]
      refine (interleave_le_bound _ _).trans (interleaveBound_mono ?_ (Nat.size_le_self y))
      have hlt := seqPackFold_lt (mask x) (fun j => f (Fin.cons j x)) (b x).size y.size
      have hexp : (mask x).size * y.size ≤ (2 * mask x + 1).size * (2 * y + 1).size := by
        rw [size_two_mul_add_one, size_two_mul_add_one]
        exact Nat.mul_le_mul (by omega) (by omega)
      exact hlt.le.trans (Nat.pow_le_pow_right (by omega) hexp))
  let compArgs : Fin (k + 1) → (Fin k → ℕ) → ℕ :=
    Fin.cases (fun x => 2 * b x + 1) (fun j' x => x j')
  have hcompArgs : ∀ j, Cobham (compArgs j) := fun j =>
    Fin.cases (Cobham.s1' hb) (fun j' => Cobham.proj j') j
  have hdata : Cobham (fun x : Fin k → ℕ =>
      unpairLeft ((fun z => step (Fin.cons z x))^[(2 * b x + 1).size] 0)) := by
    have hcomp : Cobham (fun x : Fin k → ℕ =>
        (fun z => step (Fin.cons z x))^[(2 * b x + 1).size] 0) := by
      refine (Cobham.comp hiter hcompArgs).of_eq fun x => ?_
      dsimp only
      have h0 : compArgs 0 x = 2 * b x + 1 := rfl
      have htail : Fin.tail (fun j => compArgs j x) = x := by funext j; rfl
      rw [h0, htail]
    exact Cobham.unpairLeft' hcomp
  refine (Cobham.interleave' hmask hdata).of_eq fun x => ?_
  rw [hiter_eq, unpairLeft_interleave, size_two_mul_add_one]
  rfl

end Cslib.Logic.BoundedArithmetic
