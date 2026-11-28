/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Complexity.LinearWordOps
import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact Circuit Encodings and Multi-Tape Evaluation Time

This module defines a fixed-width bitstring encoding of De Morgan Boolean circuits of size at most
`s` on `n` inputs using exactly `5 * s * Nat.log 2 s` bits (for `8 ≤ s` and `n ≤ s`), proves exact
evaluation agreement with `Cslib.Circuits.Circuit.eval`, and establishes an explicit multi-tape
Turing machine time bound `O(s² log s)` for evaluating compactly encoded circuits, all under
standard Lean axioms.

## Main definitions

* `CslibFrontier.Circuit.compactLen`: the compact code length `5 * s * Nat.log 2 s`.
* `CslibFrontier.Circuit.wireBitWidth`, `CslibFrontier.Circuit.rowBitWidth`: bit width `Nat.log 2 s
  + 2` for wire indices and `3 + 2 * wireBitWidth s` for each gate row.
* `CslibFrontier.Circuit.fixedBits`, `CslibFrontier.Circuit.natOfFixedBits`: fixed-width
  little-endian binary encoding and decoding of natural numbers.
* `CslibFrontier.Circuit.encodeCompactCircuit`: compact `compactLen s`-bit encoding of a
  single-output De Morgan circuit of size at most `s`.
* `CslibFrontier.Circuit.evalCompactCircuit`: direct gate-by-gate evaluator on compact circuit
  encodings.

## Main results

* `CslibFrontier.Circuit.length_encodeCompactCircuit`: `encodeCompactCircuit n s c` has exact bit
  length `compactLen s`.
* `CslibFrontier.Circuit.evalCompactCircuit_encodeCompactCircuit`: for `8 ≤ s`, `n ≤ s`, and
  `c.size ≤ s`, `evalCompactCircuit s (encodeCompactCircuit n s c) (List.ofFn x)` equals
  `c.eval Boolean.interpretation x 0`.
* `CslibFrontier.Circuit.computableInO_evalCompactCircuit`: evaluating `evalCompactCircuit` runs on
  a multi-tape Turing machine in time `O((s + 1) * (|w| + (|x| + s + 1) * (Nat.log 2 s + 1) + 1))`,
  which is `O(s² log s)` on compact codes of length `5 * s * Nat.log 2 s` with `|x| ≤ s`.
-/

namespace CslibFrontier.Circuit

open Cslib.Circuits Cslib.Circuits.Boolean CslibFrontier.Complexity Turing.MultiTapeTM

public section

/-! ### Bit-width parameters and fixed-width binary codecs -/

/-- Bit width allocated to each wire index in a compact encoding of size-`s` circuits. -/
@[expose] def wireBitWidth (s : ℕ) : ℕ :=
  Nat.log 2 s + 2

/-- Bit width of a single gate row: 3 operation bits plus two wire indices. -/
@[expose] def rowBitWidth (s : ℕ) : ℕ :=
  3 + 2 * wireBitWidth s

/-- Total bit length `5 * s * Nat.log 2 s` of a compact encoding of an `s`-gate circuit. -/
@[expose] def compactLen (s : ℕ) : ℕ :=
  5 * s * Nat.log 2 s

/-- Fixed-width little-endian binary representation of `m` in exactly `b` bits. -/
@[expose] def fixedBits (b m : ℕ) : List Bool :=
  (m.bits ++ List.replicate b false).take b

/-- Decode a little-endian bit list into a natural number. -/
@[expose] def natOfFixedBits (bits : List Bool) : ℕ :=
  bits.foldr Nat.bit 0

/-- Decoding the empty bit list yields `0`. -/
@[simp] theorem natOfFixedBits_nil : natOfFixedBits [] = 0 := rfl

/-- Decoding `b :: l` shifts `natOfFixedBits l` and inserts `b` as the least significant bit. -/
@[simp] theorem natOfFixedBits_cons (b : Bool) (l : List Bool) :
    natOfFixedBits (b :: l) = Nat.bit b (natOfFixedBits l) := rfl

/-- Decoding `k.bits` recovers `k`. -/
@[simp] theorem natOfFixedBits_bits (k : ℕ) : natOfFixedBits k.bits = k :=
  Nat.foldr_bit_bits k

/-- `fixedBits b m` always has length `b`. -/
@[simp] theorem length_fixedBits (b m : ℕ) : (fixedBits b m).length = b := by
  simp only [fixedBits, List.length_take, List.length_append, List.length_replicate]
  omega

/-- Every bit list of length `b` decodes to a natural number strictly smaller than `2 ^ b`. -/
theorem natOfFixedBits_lt_two_pow (bits : List Bool) : natOfFixedBits bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [natOfFixedBits]
  | cons a l ih =>
    simp only [natOfFixedBits, List.foldr_cons, List.length_cons, pow_succ'] at ih ⊢
    cases a <;> simp <;> omega

private lemma foldr_bit_append_replicate_false (u : List Bool) (r : ℕ) :
    (u ++ List.replicate r false).foldr Nat.bit 0 = u.foldr Nat.bit 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ', ← List.append_assoc, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil, Nat.bit_false, mul_zero]
    exact ih

/-- Trailing `false` padding does not change `natOfFixedBits`. -/
@[simp] theorem natOfFixedBits_append_replicate_false (u : List Bool) (r : ℕ) :
    natOfFixedBits (u ++ List.replicate r false) = natOfFixedBits u :=
  foldr_bit_append_replicate_false u r

/-- Stripping trailing `false` bits from `l` yields `(natOfFixedBits l).bits`. -/
theorem stripTrailingFalse_eq_bits_natOfFixedBits (l : List Bool) :
    stripTrailingFalse l = (natOfFixedBits l).bits :=
  stripTrailingFalse_eq_bits_foldr l

/-- `natOfFixedBits` is injective on bit lists of the same length. -/
theorem natOfFixedBits_inj : ∀ {w₁ w₂ : List Bool},
    w₁.length = w₂.length → natOfFixedBits w₁ = natOfFixedBits w₂ → w₁ = w₂
  | [], [], _, _ => rfl
  | b₁ :: r₁, b₂ :: r₂, hlen, hval => by
    simp only [natOfFixedBits_cons] at hval
    have hb : b₁ = b₂ := by
      have := congrArg (· % 2) hval
      cases b₁ <;> cases b₂ <;> simp at this ⊢
    have hr : natOfFixedBits r₁ = natOfFixedBits r₂ := by
      have := congrArg (· / 2) hval
      cases b₁ <;> cases b₂ <;> simp at this ⊢ <;> omega
    exact congrArg₂ List.cons hb (natOfFixedBits_inj (by simpa using hlen) hr)

private lemma getElem_bits_eq_testBit (k i : ℕ) (hi : i < k.bits.length) :
    k.bits[i]'hi = Nat.testBit k i := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hi
    · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hm : 0 < m := by omega
        have hbits : (2 * m).bits = false :: m.bits := Nat.bit0_bits m hm.ne'
        cases i with
        | zero =>
          simp only [hbits, List.getElem_cons_zero]
          have : Nat.testBit (2 * m) 0 = false := by simp [Nat.testBit_zero]
          exact this.symm
        | succ i =>
          have hi' : i < m.bits.length := by simp [hbits] at hi; omega
          have hget : (2 * m).bits[i + 1]'hi = m.bits[i]'hi' := by simp [hbits]
          rw [hget, ih m (by omega) i hi', Nat.testBit_succ,
            Nat.mul_div_right _ (by decide : 0 < 2)]
      · have hbits : (2 * m + 1).bits = true :: m.bits := Nat.bit1_bits m
        cases i with
        | zero =>
          simp only [hbits, List.getElem_cons_zero]
          have : Nat.testBit (2 * m + 1) 0 = true := by simp [Nat.testBit_zero]
          exact this.symm
        | succ i =>
          have hi' : i < m.bits.length := by simp at hi; omega
          have hget : (2 * m + 1).bits[i + 1]'hi = m.bits[i]'hi' := by simp
          rw [hget, ih m (by omega) i hi', Nat.testBit_succ, show (2 * m + 1) / 2 = m by omega]

/-- `fixedBits n k` agrees entrywise with `Nat.testBit k`. -/
theorem ofFn_testBit_eq_fixedBits (n k : ℕ) :
    List.ofFn (fun i : Fin n => Nat.testBit k i.val) = fixedBits n k := by
  refine List.ext_getElem (by simp [length_fixedBits]) fun i hi1 hi2 => ?_
  simp only [List.getElem_ofFn, fixedBits, List.getElem_take]
  by_cases hlt : i < k.bits.length
  · rw [List.getElem_append_left hlt, getElem_bits_eq_testBit k i hlt]
  · rw [List.getElem_append_right (not_lt.mp hlt), List.getElem_replicate]
    have hpow : k < 2 ^ i := by
      have h1 : k < 2 ^ k.bits.length := by
        have := natOfFixedBits_lt_two_pow k.bits
        rwa [natOfFixedBits_bits] at this
      exact h1.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hlt))
    exact Nat.testBit_lt_two_pow hpow

private lemma length_bits_eq_log_add_one : ∀ m : ℕ, 0 < m → m.bits.length = Nat.log 2 m + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk : 0 < k := by omega
      have hlog : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
        rw [mul_comm]; exact Nat.log_mul_base (by decide) hk.ne'
      rw [Nat.bit0_bits k hk.ne', List.length_cons, ih k (by omega) hk, hlog]
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hlog : Nat.log 2 (2 * k + 1) = Nat.log 2 k + 1 := by
          rw [Nat.log_eq_iff (by norm_num)]
          have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk.ne'
          have h2 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
          rw [pow_succ', pow_succ']; omega
        rw [Nat.bit1_bits k, List.length_cons, ih k (by omega) hk, hlog]

/-- `natOfFixedBits` recovers every `m < 2 ^ b` from its `b`-bit representation. -/
theorem natOfFixedBits_fixedBits {b m : ℕ} (hm : m < 2 ^ b) :
    natOfFixedBits (fixedBits b m) = m := by
  have hlen : m.bits.length ≤ b := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp
    · rw [length_bits_eq_log_add_one m hpos]
      have := Nat.log_lt_of_lt_pow hpos.ne' hm
      omega
  have htake : fixedBits b m = m.bits ++ List.replicate (b - m.bits.length) false := by
    simp only [fixedBits, List.take_append, List.take_of_length_le hlen, List.take_replicate]
    congr 2; omega
  rw [htake, natOfFixedBits, foldr_bit_append_replicate_false, Nat.foldr_bit_bits]

/-- Encoding the decoded value of a bit list in the same width recovers the original list. -/
@[simp] theorem fixedBits_natOfFixedBits (w : List Bool) :
    fixedBits w.length (natOfFixedBits w) = w :=
  natOfFixedBits_inj (length_fixedBits _ _)
    (natOfFixedBits_fixedBits (natOfFixedBits_lt_two_pow w))

/-- Upper bound `2 ^ wireBitWidth s ≤ 4 * s` for positive `s`. -/
theorem two_pow_wireBitWidth_le {s : ℕ} (hs : 0 < s) : 2 ^ wireBitWidth s ≤ 4 * s := by
  simp only [wireBitWidth]
  rw [pow_add, show 2 ^ 2 = 4 by decide, mul_comm]
  exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hs.ne')

/-- Unconditional upper bound `2 ^ wireBitWidth s ≤ 4 * s + 4`. -/
theorem two_pow_wireBitWidth_le_add (s : ℕ) : 2 ^ wireBitWidth s ≤ 4 * s + 4 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · decide
  · exact (two_pow_wireBitWidth_le hs).trans (Nat.le_add_right _ _)

/-- Lower bound `5 * s ≤ compactLen s` for `s ≥ 2`. -/
theorem mul_five_le_compactLen {s : ℕ} (hs : 2 ≤ s) : 5 * s ≤ compactLen s := by
  have hlog1 : 1 ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ s)
  simp only [compactLen]
  nlinarith

/-- Quadratic upper bound `compactLen s ≤ 5 * s * s`. -/
theorem compactLen_le_five_sq (s : ℕ) : compactLen s ≤ 5 * s * s := by
  simp only [compactLen]
  exact Nat.mul_le_mul_left _ (Nat.log_le_self 2 s)

/-- Commuted factorization `Nat.log 2 s * (5 * s) = compactLen s`. -/
theorem mul_log_five_eq_compactLen (s : ℕ) : Nat.log 2 s * (5 * s) = compactLen s := by
  simp only [compactLen]; ring

/-- Every wire index below `n + s` fits in `wireBitWidth s` bits whenever `n ≤ s`. -/
theorem wire_lt_two_pow_wireBitWidth {n s i : ℕ} (hns : n ≤ s) (hi : i < n + s) :
    i < 2 ^ wireBitWidth s := by
  have hlt : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by decide) s
  have hpow : 2 ^ wireBitWidth s = 2 * 2 ^ (Nat.log 2 s + 1) := by
    simp only [wireBitWidth, pow_succ']
  omega

/-- For all `s ≥ 8`, `s` gate rows plus one output wire index fit within `compactLen s` bits. -/
theorem rows_add_output_le_compactLen {s : ℕ} (hs : 8 ≤ s) :
    s * rowBitWidth s + wireBitWidth s ≤ compactLen s := by
  have hlog3 : 3 ≤ Nat.log 2 s :=
    (Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 3 ≤ s))
  have hlog_add2 : Nat.log 2 s + 2 ≤ s := by
    have hpow : 2 ^ Nat.log 2 s ≤ s := Nat.pow_log_le_self 2 (by omega)
    have haux : ∀ k : ℕ, 3 ≤ k → k + 2 ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (show 3 ≤ k + 1 from hk) with h3 | hgt
        · have hk2 : k = 2 := by omega
          subst hk2; decide
        · have := ih (by omega); rw [pow_succ']; omega
    exact (haux _ hlog3).trans hpow
  simp only [rowBitWidth, wireBitWidth, compactLen]
  nlinarith

/-! ### Operation coding, compact circuit encoding, and direct evaluation -/

/-- Three-bit encoding of a De Morgan operation symbol. -/
@[expose] def encodeOpBits : Boolean.Op → List Bool
  | .const false => [false, false, false]
  | .const true  => [true, false, false]
  | .not         => [false, true, false]
  | .and         => [true, true, false]
  | .or          => [false, false, true]

/-- Bit code of constant `false`. -/
@[simp] theorem encodeOpBits_const_false : encodeOpBits (.const false) = [false, false, false] :=
  rfl

/-- Bit code of constant `true`. -/
@[simp] theorem encodeOpBits_const_true : encodeOpBits (.const true) = [true, false, false] :=
  rfl

/-- Bit code of unary negation. -/
@[simp] theorem encodeOpBits_not : encodeOpBits .not = [false, true, false] := rfl

/-- Bit code of binary conjunction. -/
@[simp] theorem encodeOpBits_and : encodeOpBits .and = [true, true, false] := rfl

/-- Bit code of binary disjunction. -/
@[simp] theorem encodeOpBits_or : encodeOpBits .or = [false, false, true] := rfl

/-- `encodeOpBits op` always has length `3`. -/
@[simp] theorem length_encodeOpBits (op : Boolean.Op) : (encodeOpBits op).length = 3 := by
  cases op with
  | const b => cases b <;> rfl
  | not => rfl
  | and => rfl
  | or => rfl

/-- Evaluate a three-bit operation code on two candidate input values. -/
@[expose] def evalOpBits (b0 b1 b2 a0 a1 : Bool) : Bool :=
  match b0, b1, b2 with
  | false, false, false => false
  | true,  false, false => true
  | false, true,  false => !a0
  | true,  true,  false => a0 && a1
  | false, false, true  => a0 || a1
  | _,     _,     _     => false

/-- Fixed-width encoding of a single gate row `(op, wires)` with `b`-bit wire indices. -/
@[expose] def encodeGateRow (b : ℕ) (g : Boolean.Op × List ℕ) : List Bool :=
  encodeOpBits g.1 ++ fixedBits b (g.2.getD 0 0) ++ fixedBits b (g.2.getD 1 0)

/-- `encodeGateRow b g` always has length `3 + 2 * b`. -/
@[simp] theorem length_encodeGateRow (b : ℕ) (g : Boolean.Op × List ℕ) :
    (encodeGateRow b g).length = 3 + 2 * b := by
  simp only [encodeGateRow, List.length_append, length_encodeOpBits, length_fixedBits]
  omega

/-- **Compact circuit encoding**: encode a single-output De Morgan circuit `c` of size at most `s`
into a fixed-length bitstring of `compactLen s = 5 * s * Nat.log 2 s` bits. -/
def encodeCompactCircuit (n s : ℕ) (c : Circuit Boolean.signature n 1) : List Bool :=
  let b := wireBitWidth s
  let paddedGates :=
    c.program.code.take s ++ List.replicate (s - c.program.code.length) (.const false, [])
  let body :=
    (paddedGates.flatMap (encodeGateRow b)) ++ fixedBits b (c.outputs 0).toNat
  (body ++ List.replicate (compactLen s) false).take (compactLen s)

/-- `encodeCompactCircuit n s c` always has exact bit length `compactLen s`. -/
@[simp] theorem length_encodeCompactCircuit (n s : ℕ) (c : Circuit Boolean.signature n 1) :
    (encodeCompactCircuit n s c).length = compactLen s := by
  simp only [encodeCompactCircuit, List.length_take, List.length_append, List.length_replicate]
  omega

/-- One step of the compact circuit evaluator: consume the leading `3 + 2 * b` bits of `rem`,
evaluate the encoded gate on `vals`, and append the result bit to `vals`. -/
@[expose] def evalCompactStep (st : (List Bool × List Bool) × ℕ) :
    (List Bool × List Bool) × ℕ :=
  ((st.1.1.drop (3 + 2 * st.2),
    st.1.2 ++ [evalOpBits
      (st.1.1.headD false) (st.1.1.tail.headD false) (st.1.1.tail.tail.headD false)
      (st.1.2.getD (natOfFixedBits ((st.1.1.drop 3).take st.2)) false)
      (st.1.2.getD (natOfFixedBits ((st.1.1.drop (3 + st.2)).take st.2)) false)]),
   st.2)

/-- **Direct compact circuit evaluator**: evaluate a compactly encoded size-`s` circuit `w` on input
bits `x`. -/
@[expose] def evalCompactCircuit (s : ℕ) (w x : List Bool) : Bool :=
  let finalSt := evalCompactStep^[s] ((w, x), wireBitWidth s)
  finalSt.1.2.getD (natOfFixedBits (finalSt.1.1.take (wireBitWidth s))) false

/-- `evalCompactStep` preserves the wire bit width. -/
@[simp] theorem evalCompactStep_snd (st : (List Bool × List Bool) × ℕ) :
    (evalCompactStep st).2 = st.2 := rfl

/-- `evalCompactStep` advances the remaining bitstring by `3 + 2 * b` bits. -/
theorem evalCompactStep_rem (st : (List Bool × List Bool) × ℕ) :
    (evalCompactStep st).1.1 = st.1.1.drop (3 + 2 * st.2) := rfl

/-- `evalCompactStep` appends one evaluated gate bit to the value trace. -/
theorem evalCompactStep_vals (st : (List Bool × List Bool) × ℕ) :
    (evalCompactStep st).1.2 = st.1.2 ++ [evalOpBits
      (st.1.1.headD false) (st.1.1.tail.headD false) (st.1.1.tail.tail.headD false)
      (st.1.2.getD (natOfFixedBits ((st.1.1.drop 3).take st.2)) false)
      (st.1.2.getD (natOfFixedBits ((st.1.1.drop (3 + st.2)).take st.2)) false)] := rfl

/-- Iterating `evalCompactStep` preserves the wire bit width. -/
@[simp] theorem iterate_evalCompactStep_snd (k : ℕ) (st : (List Bool × List Bool) × ℕ) :
    (evalCompactStep^[k] st).2 = st.2 := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih]; rfl

/-- Iterating `evalCompactStep` drops `k * (3 + 2 * b)` bits from the remaining encoding. -/
theorem iterate_evalCompactStep_rem (k : ℕ) (st : (List Bool × List Bool) × ℕ) :
    (evalCompactStep^[k] st).1.1 = st.1.1.drop (k * (3 + 2 * st.2)) := by
  induction k generalizing st with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, evalCompactStep_snd]
    simp only [evalCompactStep, List.drop_drop]
    congr 1; ring

/-- `evalCompactCircuit` reads the final trace entry indexed by the trailing output wire bits. -/
theorem evalCompactCircuit_eq_getD (s : ℕ) (w x : List Bool) :
    evalCompactCircuit s w x =
      (evalCompactStep^[s] ((w, x), wireBitWidth s)).1.2.getD
        (natOfFixedBits ((w.drop (s * (3 + 2 * wireBitWidth s))).take (wireBitWidth s))) false := by
  dsimp only [evalCompactCircuit]
  rw [iterate_evalCompactStep_rem]

private lemma iterate_evalCompactStep_vals_length (k : ℕ) (st : (List Bool × List Bool) × ℕ) :
    (evalCompactStep^[k] st).1.2.length = st.1.2.length + k := by
  induction k generalizing st with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [evalCompactStep, List.length_append, List.length_singleton]
    omega

private lemma list_getD_append_left {α : Type*} (l l' : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : (l ++ l').getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma iterate_evalCompactStep_vals_prefix (k : ℕ) (st : (List Bool × List Bool) × ℕ)
    {i : ℕ} (hi : i < st.1.2.length) :
    (evalCompactStep^[k] st).1.2.getD i false = st.1.2.getD i false := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hlt : i < (evalCompactStep st).1.2.length := by
      simp only [evalCompactStep, List.length_append, List.length_singleton]; omega
    rw [ih _ hlt]
    exact list_getD_append_left _ _ _ hi

private lemma length_flatMap_encodeGateRow (b : ℕ) (gs : List (Boolean.Op × List ℕ)) :
    (gs.flatMap (encodeGateRow b)).length = gs.length * (3 + 2 * b) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons, List.length_append, length_encodeGateRow, ih, List.length_cons]
    ring

private lemma evalCompactStep_encodeGateRow (b : ℕ) (g : Boolean.Op × List ℕ)
    (rest vals : List Bool) (h0 : g.2.getD 0 0 < 2 ^ b) (h1 : g.2.getD 1 0 < 2 ^ b) :
    evalCompactStep ((encodeGateRow b g ++ rest, vals), b) =
      ((rest, vals ++ [evalOpBits
        ((encodeOpBits g.1).headD false)
        ((encodeOpBits g.1).tail.headD false)
        ((encodeOpBits g.1).tail.tail.headD false)
        (vals.getD (g.2.getD 0 0) false)
        (vals.getD (g.2.getD 1 0) false)]), b) := by
  have hrowLen : (encodeGateRow b g).length = 3 + 2 * b := length_encodeGateRow b g
  have hdropAll : (encodeGateRow b g ++ rest).drop (3 + 2 * b) = rest := by
    rw [List.drop_append, hrowLen, List.drop_of_length_le (by omega),
      Nat.sub_self, List.nil_append, List.drop_zero]
  have hrew : encodeGateRow b g ++ rest =
      encodeOpBits g.1 ++ (fixedBits b (g.2.getD 0 0) ++ (fixedBits b (g.2.getD 1 0) ++ rest)) := by
    simp only [encodeGateRow, List.append_assoc]
  have hhead : (encodeGateRow b g ++ rest).headD false = (encodeOpBits g.1).headD false := by
    rw [hrew]; cases h : g.1 with
    | const c => cases c <;> rfl
    | not => rfl
    | and => rfl
    | or => rfl
  have htail1 : (encodeGateRow b g ++ rest).tail.headD false =
      (encodeOpBits g.1).tail.headD false := by
    rw [hrew]; cases h : g.1 with
    | const c => cases c <;> rfl
    | not => rfl
    | and => rfl
    | or => rfl
  have htail2 : (encodeGateRow b g ++ rest).tail.tail.headD false =
      (encodeOpBits g.1).tail.tail.headD false := by
    rw [hrew]; cases h : g.1 with
    | const c => cases c <;> rfl
    | not => rfl
    | and => rfl
    | or => rfl
  have hbits0 : ((encodeGateRow b g ++ rest).drop 3).take b = fixedBits b (g.2.getD 0 0) := by
    rw [hrew, List.drop_append, length_encodeOpBits, List.drop_of_length_le (by simp),
      Nat.sub_self, List.nil_append, List.drop_zero, List.take_append,
      length_fixedBits, List.take_of_length_le (by simp), Nat.sub_self, List.take_zero,
      List.append_nil]
  have hbits1 : ((encodeGateRow b g ++ rest).drop (3 + b)).take b =
      fixedBits b (g.2.getD 1 0) := by
    rw [hrew, ← List.append_assoc (encodeOpBits g.1), List.drop_append]
    have hl : (encodeOpBits g.1 ++ fixedBits b (g.2.getD 0 0)).length = 3 + b := by
      simp [length_encodeOpBits, length_fixedBits]
    rw [hl, List.drop_of_length_le (by omega), Nat.sub_self, List.nil_append, List.drop_zero,
      List.take_append, length_fixedBits, List.take_of_length_le (by simp),
      Nat.sub_self, List.take_zero, List.append_nil]
  simp only [evalCompactStep, hdropAll, hhead, htail1, htail2, hbits0, hbits1,
    natOfFixedBits_fixedBits h0, natOfFixedBits_fixedBits h1]

private lemma evalOpBits_encodeOpBits (op : Boolean.Op) (vals : List Bool) (ws : List ℕ)
    (hws : ws.length = Boolean.signature.Arity op) :
    evalOpBits ((encodeOpBits op).headD false) ((encodeOpBits op).tail.headD false)
      ((encodeOpBits op).tail.tail.headD false)
      (vals.getD (ws.getD 0 0) false) (vals.getD (ws.getD 1 0) false) =
      Boolean.interpretation op fun a => ws[a.val]?.elim false (vals.getD · false) := by
  cases op with
  | const c => cases c <;> rfl
  | not =>
    rcases ws with _ | ⟨i0, ws'⟩
    · simp at hws
    · rcases ws' with _ | _
      · rfl
      · simp at hws
  | and =>
    rcases ws with _ | ⟨i0, _ | ⟨i1, ws'⟩⟩
    · simp at hws
    · simp at hws
    · rcases ws' with _ | _
      · rfl
      · simp at hws
  | or =>
    rcases ws with _ | ⟨i0, _ | ⟨i1, ws'⟩⟩
    · simp at hws
    · simp at hws
    · rcases ws' with _ | _
      · rfl
      · simp at hws

private lemma iterate_evalCompactStep_flatMap (b : ℕ)
    (gs : List (Boolean.Op × List ℕ)) (rest vals : List Bool)
    (hvalid : ∀ g ∈ gs, g.2.length = Boolean.signature.Arity g.1 ∧
      g.2.getD 0 0 < 2 ^ b ∧ g.2.getD 1 0 < 2 ^ b) :
    evalCompactStep^[gs.length] ((gs.flatMap (encodeGateRow b) ++ rest, vals), b) =
      ((rest, evalCode Boolean.interpretation false vals gs), b) := by
  induction gs generalizing vals with
  | nil => simp [evalCode]
  | cons g gs ih =>
    have hg := hvalid g (List.mem_cons_self ..)
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
      evalCompactStep_encodeGateRow b g _ vals hg.2.1 hg.2.2,
      evalOpBits_encodeOpBits g.1 vals g.2 hg.1]
    have hstep : evalCode Boolean.interpretation false vals (g :: gs) =
        evalCode Boolean.interpretation false
          (vals ++ [Boolean.interpretation g.1 fun a => g.2[a.val]?.elim false (vals.getD · false)])
          gs := rfl
    rw [hstep]
    exact ih _ fun g' hg' => hvalid g' (List.mem_cons_of_mem _ hg')

/-- **Correctness of compact circuit encoding**: for every `s ≥ 8`, `n ≤ s`, and single-output
De Morgan circuit `c` of size `≤ s`, evaluating `encodeCompactCircuit n s c` on `List.ofFn x`
recovers `c.eval Boolean.interpretation x 0`. -/
theorem evalCompactCircuit_encodeCompactCircuit {n s : ℕ} (hs : 8 ≤ s) (hns : n ≤ s)
    (c : Circuit Boolean.signature n 1) (hsize : c.size ≤ s) (x : Fin n → Bool) :
    evalCompactCircuit s (encodeCompactCircuit n s c) (List.ofFn x) =
      c.eval Boolean.interpretation x 0 := by
  set b := wireBitWidth s
  let paddedGates :=
    c.program.code.take s ++ List.replicate (s - c.program.code.length) (.const false, [])
  let body := (paddedGates.flatMap (encodeGateRow b)) ++ fixedBits b (c.outputs 0).toNat
  have hcode_len : c.program.code.length = c.size := Program.length_code c.program
  have htake_code : c.program.code.take s = c.program.code :=
    List.take_of_length_le (by omega)
  have hpad_len : paddedGates.length = s := by
    simp only [paddedGates, List.length_append, htake_code, hcode_len, List.length_replicate]
    omega
  have hbody_len : body.length = s * rowBitWidth s + b := by
    simp only [body, List.length_append, length_flatMap_encodeGateRow, hpad_len, length_fixedBits,
      rowBitWidth, b]
  have hfit : body.length ≤ compactLen s := by
    rw [hbody_len]; exact rows_add_output_le_compactLen hs
  have henc_eq : encodeCompactCircuit n s c =
      body ++ List.replicate (compactLen s - body.length) false := by
    simp only [encodeCompactCircuit, body, paddedGates, b, List.take_append,
      List.take_of_length_le hfit, List.take_replicate]
    congr 2; omega
  have hrest_eq : encodeCompactCircuit n s c =
      paddedGates.flatMap (encodeGateRow b) ++
        (fixedBits b (c.outputs 0).toNat ++ List.replicate (compactLen s - body.length) false) := by
    rw [henc_eq]; simp only [body, List.append_assoc]
  have hvalid : ∀ g ∈ paddedGates, g.2.length = Boolean.signature.Arity g.1 ∧
      g.2.getD 0 0 < 2 ^ b ∧ g.2.getD 1 0 < 2 ^ b := by
    intro g hg
    have hisCode : Program.IsCodeFrom Boolean.signature n 0 c.program.code :=
      Program.isSome_ofCode_iff.mp (by rw [Program.ofCode_code]; rfl)
    simp only [paddedGates, htake_code, List.mem_append, List.mem_replicate] at hg
    rcases hg with hg | ⟨_, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
      obtain ⟨hlen, hwires⟩ := hisCode.getElem j hj
      refine ⟨hlen, ?_, ?_⟩
      · cases h0 : c.program.code[j].2[0]? with
        | none =>
          rw [List.getD_eq_getElem?_getD, h0]; exact Nat.two_pow_pos b
        | some w0 =>
          rw [List.getD_eq_getElem?_getD, h0, Option.getD_some]
          have hw := hwires w0 (List.mem_of_getElem? h0)
          exact wire_lt_two_pow_wireBitWidth hns (by omega)
      · cases h1 : c.program.code[j].2[1]? with
        | none =>
          rw [List.getD_eq_getElem?_getD, h1]; exact Nat.two_pow_pos b
        | some w1 =>
          rw [List.getD_eq_getElem?_getD, h1, Option.getD_some]
          have hw := hwires w1 (List.mem_of_getElem? h1)
          exact wire_lt_two_pow_wireBitWidth hns (by omega)
    · exact ⟨rfl, Nat.two_pow_pos b, Nat.two_pow_pos b⟩
  have hiter : evalCompactStep^[s] ((encodeCompactCircuit n s c, List.ofFn x), b) =
      ((fixedBits b (c.outputs 0).toNat ++ List.replicate (compactLen s - body.length) false,
        evalCode Boolean.interpretation false (List.ofFn x) paddedGates), b) := by
    rw [hrest_eq, ← hpad_len]
    exact iterate_evalCompactStep_flatMap b paddedGates _ (List.ofFn x) hvalid
  have htakeOut : (fixedBits b (c.outputs 0).toNat ++
      List.replicate (compactLen s - body.length) false).take b =
      fixedBits b (c.outputs 0).toNat := by
    rw [List.take_append, length_fixedBits, List.take_of_length_le (by simp),
      Nat.sub_self, List.take_zero, List.append_nil]
  have hout_lt : (c.outputs 0).toNat < 2 ^ b :=
    wire_lt_two_pow_wireBitWidth hns ((Wire.toNat_lt (c.outputs 0)).trans_le (by omega))
  have heval_app : evalCode Boolean.interpretation false (List.ofFn x) paddedGates =
      evalCode Boolean.interpretation false (List.ofFn x) c.program.code ++
        List.replicate (s - c.size) false := by
    simp only [paddedGates, htake_code, hcode_len, evalCode, List.foldl_append]
    generalize hacc : List.foldl (fun l g => evalCodeStep Boolean.interpretation false (l, g))
      (List.ofFn x) c.program.code = acc
    clear hacc
    induction (s - c.size) generalizing acc with
    | zero => simp
    | succ r ih =>
      rw [List.replicate_succ, List.foldl_cons, ih]
      change acc ++ [false] ++ List.replicate r false = acc ++ (false :: List.replicate r false)
      simp [List.append_assoc]
  have htrace_len : (evalCode Boolean.interpretation false (List.ofFn x) c.program.code).length =
      n + c.size := by
    have hgen : ∀ (l : List Bool) (gs : List (Boolean.Op × List ℕ)),
        (evalCode Boolean.interpretation false l gs).length = l.length + gs.length := by
      intro l gs
      induction gs generalizing l with
      | nil => simp [evalCode]
      | cons g gs ih =>
        change (evalCode Boolean.interpretation false (l ++ [_]) gs).length = _
        rw [ih, List.length_append, List.length_singleton, List.length_cons]
        omega
    rw [hgen, List.length_ofFn, hcode_len]
  simp only [evalCompactCircuit, b, hiter, htakeOut, natOfFixedBits_fixedBits hout_lt, heval_app]
  rw [list_getD_append_left _ _ _ (by rw [htrace_len]; exact Wire.toNat_lt (c.outputs 0))]
  exact (Circuit.eval_eq_evalOutput c x 0).symm

/-! ### Multi-tape Turing machine time bound for `evalCompactCircuit` -/

private def getDStep (p : (ℕ × Bool) × Bool) : ℕ × Bool :=
  if decide (p.1.1 = 0) then (0, p.1.2)
  else if decide (p.1.1 = 1) then (0, p.2)
  else (p.1.1 - 1, p.1.2)

private lemma getDStep_foldl (l : List Bool) (idx : ℕ) (acc : Bool) :
    (l.foldl (fun s a => getDStep (s, a)) (idx + 1, acc)).2 = l.getD idx acc := by
  induction l generalizing idx with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    rcases idx with _ | idx
    · have hst : getDStep ((1, acc), a) = (0, a) := rfl
      rw [hst]
      have hstay : ∀ (u : List Bool) (b : Bool),
          (u.foldl (fun s x => getDStep (s, x)) (0, b)).2 = b := by
        intro u
        induction u with
        | nil => intro b; rfl
        | cons x u ihu => intro b; exact ihu b
      rw [hstay]; rfl
    · have hst : getDStep ((idx + 1 + 1, acc), a) = (idx + 1, acc) := by
        simp [getDStep]
      rw [hst, ih idx]; rfl

/-- Lookup of a binary-indexed bit in a framed Boolean list in time `O(|l| * (|encNat i| + 1))`. -/
theorem computableInO_listBool_getD :
    ComputableInO (fun p : List Bool × ℕ => p.1.getD p.2 false)
      (encPair (encList encBool) encNat) encBool
      (fun p => (encList encBool p.1).length + (encNat p.2).length +
        (p.1.length + 1) * ((encNat p.2).length + 1))
      (fun p => (encList encBool p.1).length + (encNat p.2).length + 1) := by
  have hstepO : ComputableInO getDStep (encPair (encPair encNat encBool) encBool)
      (encPair encNat encBool)
      (fun p => (encNat p.1.1).length + 1) (fun p => (encNat p.1.1).length + 1) := by
    have hst := ComputableInO.fst (encPair encNat encBool) encBool
    have ha := ComputableInO.snd (encPair encNat encBool) encBool
    have hi := (ComputableInO.fst encNat encBool).comp_linear hst
    have hacc := (ComputableInO.snd encNat encBool).comp_linear hst
    have his0 := ComputableInO.natIsZero' hi
    have his1 := (computableInO_eq_linear encNat).comp
      (hi.prod (ComputableInO.constZero (encMid := encNat) 1))
    have hsub1 := computableInO_natSub_linear.comp
      (hi.prod (ComputableInO.constZero (encMid := encNat) 1))
    have hbr0 := hst
    have hbr1 := (ComputableInO.constZero (encMid := encNat) 0).prod ha
    have hbr2 := hsub1.prod hacc
    have hinner := his1.ite hbr1 hbr2
    refine ((his0.ite hbr0 hinner).of_enc_eq (g := getDStep)
      (encC := encPair encNat encBool) fun p => by
        simp only [getDStep, Function.comp_apply]
        split_ifs with h0 h1
        · simp only [decide_eq_true_eq] at h0
          exact congrArg (encPair encNat encBool) (Prod.ext h0.symm rfl)
        · rfl
        · rfl).mono 64 (fun p => ?_) (fun p => ?_) <;>
      · have h1len : (Nat.bits 1).length = 1 := rfl
        simp only [Function.comp_apply, length_encPair, encBool_apply, List.length_singleton,
          encNat_apply]
        split_ifs <;> omega
  obtain ⟨cN, ⟨kN, SN, _, tmN, htmN⟩, -⟩ := Internal.NormalForm.inO hstepO
  obtain ⟨cE, ⟨kE, SE, _, tmE, htmE⟩, -⟩ := Internal.NormalForm.inO
    (ComputableInO.constZero (encIn := encPair (encPair encNat encBool) encBool)
      (encMid := encUnit) ())
  obtain ⟨cF, ⟨kF, SF, _, tmF, htmF⟩, -⟩ := Internal.NormalForm.inO
    (ComputableInO.snd encNat encBool)
  have hst_len : ∀ (q : (ℕ × Bool) × List Bool) (j : ℕ),
      (encNat (streamState q.1 getDStep q.2 j).1).length ≤ (encNat q.1.1).length := by
    intro q j
    have haux : ∀ (l : List Bool) (s : ℕ × Bool),
        (l.foldl (fun a b => getDStep (a, b)) s).1 ≤ s.1 := by
      intro l
      induction l with
      | nil => intro s; exact le_rfl
      | cons b l ihl =>
        intro s
        have hs : (getDStep (s, b)).1 ≤ s.1 := by
          unfold getDStep; split_ifs <;> dsimp only <;> omega
        exact (ihl _).trans hs
    exact length_encNat_mono (haux (q.2.take j) q.1)
  let g : (ℕ × Bool) × List Bool → Bool :=
    fun q => (q.2.foldl (fun s a => getDStep (s, a)) q.1).2
  let D := cN + cE + cF + 4
  obtain ⟨c, ⟨kC, SC, hfinC, tmC, htmC⟩⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := g) (encIn := encPair (encPair encNat encBool) (encList encBool)) (encOut := encBool)
    (encA := encBool) (encS := encPair encNat encBool) (encE := encUnit) (encF := encBool)
    Internal.NativeCompiler.frameValueReader
    (fun a => frame (encBool a)) (fun a => frame_ne_nil _)
    (fun a rest => Internal.NativeCompiler.read_frameValueReader (encBool a) rest)
    Prod.fst Prod.snd (fun _ => rfl)
    ⟨kN, SN, inferInstance, tmN, htmN⟩
    ⟨kE, SE, inferInstance, tmE, htmE⟩
    ⟨kF, SF, inferInstance, tmF, htmF⟩
    (fun q => by
      have hemit : ∀ (s : ℕ × Bool) (l : List Bool),
          streamEmit getDStep (fun _ => encUnit ()) s l = [] := by
        intro s l
        induction l generalizing s with
        | nil => rfl
        | cons a l ihl => exact ihl _
      rw [hemit, List.nil_append]
      simp only [g, streamState, List.take_length])
    (roundCost := fun q _ => 4 * D * ((encNat q.1.1).length + 4))
    (sMax := fun q => 4 * D * ((encNat q.1.1).length + 4))
    (lMax := fun q => 2 * (encNat q.1.1).length + 4)
    (fun q j _ => by
      have h0 := hst_len q j
      have h1 := hst_len q (j + 1)
      have hpair : (encPair (encPair encNat encBool) encBool
          (streamState q.1 getDStep q.2 j, q.2[j]!)).length =
          2 * (2 * (encNat (streamState q.1 getDStep q.2 j).1).length + 2) + 2 := by
        simp [encBool_apply]
      simp only [length_encPair, encBool_apply, List.length_singleton, D]
      nlinarith)
    (fun q j _ => by
      have h0 := hst_len q j
      simp only [D]
      nlinarith)
    (fun q j _ => by
      have h0 := hst_len q j
      simp only [length_encPair, encBool_apply, List.length_singleton]; omega)
    (fun _ _ _ => by simp [encBool_apply])
  have hfoldO : ComputableInO g (encPair (encPair encNat encBool) (encList encBool)) encBool
      (fun q => (encList encBool q.2).length + (encNat q.1.1).length +
        (q.2.length + 1) * ((encNat q.1.1).length + 1))
      (fun q => (encList encBool q.2).length + (encNat q.1.1).length + 1) := by
    refine ComputableInO.of_bounds
      ⟨kC, SC, hfinC, tmC, fun q => (htmC q).computesInTimeAndSpace⟩
      (c * (24 * D + 16) + 1) (fun q => ?_) (fun q => ?_) (fun q => ?_)
    · have hstF := hst_len q q.2.length
      have hsum : ∑ _ ∈ Finset.range q.2.length, 4 * D * ((encNat q.1.1).length + 4) =
          q.2.length * (4 * D * ((encNat q.1.1).length + 4)) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [hsum]
      have hcf : cF * ((encPair encNat encBool
          (streamState q.1 getDStep q.2 q.2.length)).length + 1) ≤
          D * (2 * (encNat q.1.1).length + 3) := by
        simp only [length_encPair, encBool_apply, List.length_singleton]
        exact Nat.mul_le_mul (by dsimp [D]; omega) (by omega)
      have hE : (encPair (encPair encNat encBool) (encList encBool) q).length =
          4 * (encNat q.1.1).length + 5 + (encList encBool q.2).length := by
        simp [encBool_apply]; omega
      rw [hE]
      have hq4 : q.2.length * (4 * D * ((encNat q.1.1).length + 4)) ≤
          16 * D * ((q.2.length + 1) * ((encNat q.1.1).length + 1)) := by
        have h1 : 4 * D * ((encNat q.1.1).length + 4) ≤
            16 * D * ((encNat q.1.1).length + 1) := by nlinarith
        calc _ ≤ q.2.length * (16 * D * ((encNat q.1.1).length + 1)) :=
              Nat.mul_le_mul_left _ h1
          _ = 16 * D * (q.2.length * ((encNat q.1.1).length + 1)) := by ring
          _ ≤ 16 * D * ((q.2.length + 1) * ((encNat q.1.1).length + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
      have hinner : cF * ((encPair encNat encBool (streamState q.1 getDStep q.2
          q.2.length)).length + 1) +
          (4 * (encNat q.1.1).length + 5 + (encList encBool q.2).length) +
          q.2.length * (4 * D * ((encNat q.1.1).length + 4)) +
          (2 * (encNat q.1.1).length + 4) + 1 ≤
          (24 * D + 16) * ((encList encBool q.2).length + (encNat q.1.1).length +
            (q.2.length + 1) * ((encNat q.1.1).length + 1) + 1) := by nlinarith
      calc _ ≤ c * ((24 * D + 16) * ((encList encBool q.2).length + (encNat q.1.1).length +
              (q.2.length + 1) * ((encNat q.1.1).length + 1) + 1)) :=
            Nat.mul_le_mul_left c hinner
        _ = (c * (24 * D + 16)) * _ := (Nat.mul_assoc ..).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
    · have hstF := hst_len q q.2.length
      have hcf : cF * ((encPair encNat encBool
          (streamState q.1 getDStep q.2 q.2.length)).length + 1) ≤
          D * (2 * (encNat q.1.1).length + 3) := by
        simp only [length_encPair, encBool_apply, List.length_singleton]
        exact Nat.mul_le_mul (by dsimp [D]; omega) (by omega)
      have hinner : cF * ((encPair encNat encBool (streamState q.1 getDStep q.2
          q.2.length)).length + 1) + 4 * D * ((encNat q.1.1).length + 4) +
          (2 * (encNat q.1.1).length + 4) + 1 ≤
          (24 * D + 16) * ((encList encBool q.2).length + (encNat q.1.1).length + 1 + 1) := by
        nlinarith
      calc _ ≤ c * ((24 * D + 16) *
              ((encList encBool q.2).length + (encNat q.1.1).length + 1 + 1)) :=
            Nat.mul_le_mul_left c hinner
        _ = (c * (24 * D + 16)) * _ := (Nat.mul_assoc ..).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
    · simp only [encBool_apply, List.length_singleton]
      exact (by omega : 1 ≤ (encList encBool q.2).length + (encNat q.1.1).length + 1 + 1).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hlenSucc : ∀ m : ℕ, (encNat (m + 1)).length ≤ (encNat m).length + 1 := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · decide
    · rw [encNat_apply, encNat_apply, length_bits_eq_log_add_one (m + 1) (Nat.succ_pos m),
        length_bits_eq_log_add_one m hpos]
      have hle : m + 1 ≤ 2 * m := by omega
      have hlog := Nat.log_mono_right (b := 2) hle
      rw [mul_comm, Nat.log_mul_base (by decide) hpos.ne'] at hlog
      omega
  have hsucc_lin : ComputableInO (fun n : ℕ => n + 1) encNat encNat
      (fun n => (encNat n).length + 1) (fun n => (encNat n).length + 1) := by
    let hT : Transducer Bool Bool :=
      { q₀ := true
        step carry b := match carry, b with
          | false, b => (false, [b])
          | true, false => (false, [true])
          | true, true => (true, [false])
        final carry := if carry then [true] else []
        length_step_le carry b := by cases carry <;> cases b <;> simp
        length_final_le carry := by cases carry <;> simp }
    have hrun : ∀ n : ℕ, hT.run true (encNat n) = encNat (n + 1) ∧
        hT.run false (encNat n) = encNat n := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exact ⟨rfl, rfl⟩
        · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
          · have hk : 0 < k := by omega
            have h0 : encNat (2 * k) = false :: encNat k := Nat.bit0_bits k hk.ne'
            have h1 : encNat (2 * k + 1) = true :: encNat k := Nat.bit1_bits k
            obtain ⟨_, ihF⟩ := ih k (by omega)
            constructor
            · rw [h0, Transducer.run_cons]; change true :: hT.run false (encNat k) = _
              rw [ihF, h1]
            · rw [h0, Transducer.run_cons]; change false :: hT.run false (encNat k) = _
              rw [ihF]
          · have h1 : encNat (2 * k + 1) = true :: encNat k := Nat.bit1_bits k
            have h2 : encNat (2 * k + 1 + 1) = false :: encNat (k + 1) := by
              rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
              exact Nat.bit0_bits (k + 1) (Nat.succ_ne_zero k)
            obtain ⟨ihT, ihF⟩ := ih k (by omega)
            constructor
            · rw [h1, Transducer.run_cons]; change false :: hT.run true (encNat k) = _
              rw [ihT, h2]
            · rw [h1, Transducer.run_cons]; change true :: hT.run false (encNat k) = _
              rw [ihF]
    refine ComputableInO.of_bounds
      (hT.computableInTimeAndSpace fun n => (hrun n).1.symm) 8
      (fun n => by simp; omega) (fun _ => Nat.zero_le _)
      (fun n => by have := hlenSucc n; omega)
  have hinit : ComputableInO (fun p : List Bool × ℕ => ((p.2 + 1, false), p.1))
      (encPair (encList encBool) encNat) (encPair (encPair encNat encBool) (encList encBool))
      (fun p => (encList encBool p.1).length + (encNat p.2).length + 1)
      (fun p => (encList encBool p.1).length + (encNat p.2).length + 1) := by
    have hp1 := ComputableInO.fst (encList encBool) encNat
    have hp2 := ComputableInO.snd (encList encBool) encNat
    have hs := hsucc_lin.comp hp2
    have hf := ComputableInO.constZero (encIn := encPair (encList encBool) encNat)
      (encMid := encBool) false
    refine ((hs.prod hf).prod hp1).mono 8 (fun p => ?_) (fun p => ?_) <;>
      · simp only [length_encPair]; omega
  refine ((hfoldO.comp hinit).of_enc_eq (g := fun p : List Bool × ℕ => p.1.getD p.2 false)
    (encC := encBool) fun p => by simp [g, getDStep_foldl]).mono 8 (fun p => ?_) (fun p => ?_)
  · have hs := hlenSucc p.2
    dsimp only; nlinarith
  · have hs := hlenSucc p.2
    dsimp only; omega

/-- Decoding a fixed-width little-endian bit list to `encNat` runs in linear time. -/
theorem computableInO_natOfFixedBits :
    ComputableInO natOfFixedBits (encList encBool) encNat
      (fun l => (encList encBool l).length) (fun l => (encList encBool l).length) := by
  have h1 := computableInO_stripTrailingFalse.comp ComputableInDegree.listToBits.inO_one
  refine (h1.of_enc_eq (g := natOfFixedBits) (encC := encNat) fun l => by
    simp only [Function.comp_apply, encBits_apply, encNat_apply, natOfFixedBits,
      stripTrailingFalse_eq_bits_foldr]).mono 4 (fun l => ?_) (fun l => ?_) <;>
    · have hlen : l.length ≤ (encList encBool l).length := by
        induction l with
        | nil => simp [encList_nil]
        | cons a l ih =>
          rw [encList_cons, List.length_append, length_frame, encBool_apply, List.length_singleton,
            List.length_cons]
          omega
      omega

private theorem computableInO_wireBitWidth_unary :
    ComputableInO wireBitWidth encNat encUnary
      (fun s => (encNat s).length + 1) (fun s => (encNat s).length + 1) := by
  let hT : Transducer Bool Unit :=
    { q₀ := ()
      step _ _ := ((), [true])
      final _ := [true]
      length_step_le _ _ := by simp
      length_final_le _ := by simp }
  have hrun : ∀ u : List Bool, hT.run () u = encUnary (u.length + 1) := by
    intro u
    induction u with
    | nil => rw [Transducer.run_nil]; rfl
    | cons a u ih =>
      rw [Transducer.run_cons]
      change [true] ++ hT.run () u = _
      rw [ih]
      simp [encUnary_apply, List.replicate_succ]
  have hplus1 : ComputableInO (fun s : ℕ => (encNat s).length + 1) encNat encUnary
      (fun s => (encNat s).length + 1) (fun s => (encNat s).length + 1) :=
    ComputableInO.of_bounds
      (hT.computableInTimeAndSpace fun s => (hrun (encNat s)).symm) 4
      (fun _ => by simp; omega) (fun _ => Nat.zero_le _)
      (fun s => by simp [encUnary_apply]; omega)
  have hite := (ComputableInO.natIsZero' (ComputableInO.id' (encMid := encNat))).ite
    (ComputableInO.constZero (encIn := encNat) (encMid := encUnary) 2) hplus1
  refine (hite.of_enc_eq (g := wireBitWidth) (encC := encUnary) fun s => ?_).mono 4
    (fun s => by split_ifs <;> omega) (fun s => by split_ifs <;> omega)
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · rfl
  · simp [wireBitWidth, hpos.ne', encNat_apply, length_bits_eq_log_add_one s hpos]

private lemma length_encList_bool (l : List Bool) : (encList encBool l).length = 3 * l.length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a l ih =>
    rw [encList_cons, List.length_append, length_frame, encBool_apply, List.length_singleton, ih,
      List.length_cons]
    omega

/-- **Multi-tape Turing machine evaluation of compact circuits**: `evalCompactCircuit` runs in time
`O((s + 1) * (|w| + (|x| + s + 1) * (Nat.log 2 s + 1) + 1))`. On compact encodings of length
`compactLen s = 5 * s * Nat.log 2 s` with `|x| ≤ s` and `s ≥ 8`, this is `O(s² log s)`. -/
theorem computableInO_evalCompactCircuit :
    ComputableInO (fun p : ℕ × List Bool × List Bool => evalCompactCircuit p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encBits encBits)) encBool
      (fun p => (p.1 + 1) *
        (p.2.1.length + (p.2.2.length + p.1 + 1) * (Nat.log 2 p.1 + 1) +
          (Nat.log 2 p.1 + 1) ^ 2 + 1))
      (fun p => p.2.1.length + p.2.2.length + p.1 + Nat.log 2 p.1 + 1) := by
  let encSt : (List Bool × List Bool) × ℕ ↪ List Bool :=
    encPair (encPair (encList encBool) (encList encBool)) encUnary
  have hstepO : ComputableInO evalCompactStep encSt encSt
      (fun st => st.1.1.length + (st.1.2.length + 1) * (st.2 + 1) + st.2 + 1)
      (fun st => st.1.1.length + st.1.2.length + st.2 + 1) := by
    have hremVals := ComputableInO.fst (encPair (encList encBool) (encList encBool)) encUnary
    have hb := ComputableInO.snd (encPair (encList encBool) (encList encBool)) encUnary
    have hrem := (ComputableInO.fst (encList encBool) (encList encBool)).comp_linear hremVals
    have hvals := (ComputableInO.snd (encList encBool) (encList encBool)).comp_linear hremVals
    have hc3 := ComputableInO.constZero (encIn := encSt) (encMid := encUnary) 3
    have h3b : ComputableInO (fun st : (List Bool × List Bool) × ℕ => 3 + st.2) encSt encUnary
        (fun st => (encSt st).length) (fun st => (encSt st).length) :=
      ((hc3.of_enc_eq (g := fun _ => encUnary 3) (encC := encBits) fun _ => rfl).bitsAppend'
        (hb.of_enc_eq (g := fun st => encUnary st.2) (encC := encBits) fun _ => rfl)).of_enc_eq
        (g := fun st => 3 + st.2) (encC := encUnary)
        (fun st => by simp [encUnary_apply, List.replicate_add]) |>.mono 4
        (fun _ => by simp only [encSt]; omega) (fun _ => by simp only [encSt]; omega)
    have h32b : ComputableInO (fun st : (List Bool × List Bool) × ℕ => 3 + 2 * st.2) encSt encUnary
        (fun st => (encSt st).length) (fun st => (encSt st).length) :=
      ((h3b.of_enc_eq (g := fun st => encUnary (3 + st.2)) (encC := encBits)
          fun _ => rfl).bitsAppend'
        (hb.of_enc_eq (g := fun st => encUnary st.2) (encC := encBits) fun _ => rfl)).of_enc_eq
        (g := fun st => 3 + 2 * st.2) (encC := encUnary)
        (fun st => by
          simp only [encUnary_apply, ← List.replicate_add]
          congr 1; omega) |>.mono 4
        (fun _ => by simp only [encSt]; omega) (fun _ => by simp only [encSt]; omega)
    have hb0 := (ComputableInO.headD' (enc := encBool) false).comp_linear hrem
    have hb1 := (ComputableInO.headD' (enc := encBool) false).comp_linear
      ((ComputableInO.tail' (enc := encBool)).comp_linear hrem)
    have hb2 := (ComputableInO.headD' (enc := encBool) false).comp_linear
      ((ComputableInO.tail' (enc := encBool)).comp_linear
        ((ComputableInO.tail' (enc := encBool)).comp_linear hrem))
    have hbits0 := (hrem.drop' hc3).take' hb
    have hbits1 := (hrem.drop' h3b).take' hb
    have hi0 := computableInO_natOfFixedBits.comp_linear hbits0
    have hi1 := computableInO_natOfFixedBits.comp_linear hbits1
    have hv0 := computableInO_listBool_getD.comp (hvals.prod hi0)
    have hv1 := computableInO_listBool_getD.comp (hvals.prod hi1)
    have hevalOp : ComputableInO
        (fun q : ((Bool × Bool) × Bool) × (Bool × Bool) =>
          evalOpBits q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
        (encPair (encPair (encPair encBool encBool) encBool) (encPair encBool encBool)) encBool
        (fun q => (encPair (encPair (encPair encBool encBool) encBool)
          (encPair encBool encBool) q).length)
        (fun q => (encPair (encPair (encPair encBool encBool) encBool)
          (encPair encBool encBool) q).length) :=
      (ComputableInDegree.of_finite _).inO_one
    have hval := hevalOp.comp_linear (((hb0.prod hb1).prod hb2).prod (hv0.prod hv1))
    have hrem' := hrem.drop' h32b
    have hvals' := (ComputableInO.snoc' (enc := encBool)).comp_linear (hvals.prod hval)
    refine ((hrem'.prod hvals').prod hb).mono 256 (fun st => ?_) (fun st => ?_)
    · have hlenB0 : ((st.1.1.drop 3).take st.2).length ≤ st.2 := List.length_take_le _ _
      have hlenB1 : ((st.1.1.drop (3 + st.2)).take st.2).length ≤ st.2 := List.length_take_le _ _
      have hi0_len : (encNat (natOfFixedBits ((st.1.1.drop 3).take st.2))).length ≤ st.2 := by
        rcases Nat.eq_zero_or_pos (natOfFixedBits ((st.1.1.drop 3).take st.2)) with h0 | hpos
        · simp [h0, encNat_apply]
        · rw [encNat_apply, length_bits_eq_log_add_one _ hpos]
          have hlt := (natOfFixedBits_lt_two_pow _).trans_le
            (Nat.pow_le_pow_right (by decide) hlenB0)
          have := Nat.log_lt_of_lt_pow hpos.ne' hlt; omega
      have hi1_len : (encNat (natOfFixedBits ((st.1.1.drop (3 + st.2)).take st.2))).length ≤
          st.2 := by
        rcases Nat.eq_zero_or_pos (natOfFixedBits ((st.1.1.drop (3 + st.2)).take st.2))
          with h0 | hpos
        · simp [h0, encNat_apply]
        · rw [encNat_apply, length_bits_eq_log_add_one _ hpos]
          have hlt := (natOfFixedBits_lt_two_pow _).trans_le
            (Nat.pow_le_pow_right (by decide) hlenB1)
          have := Nat.log_lt_of_lt_pow hpos.ne' hlt; omega
      have hmul0 : (st.1.2.length + 1) *
          ((encNat (natOfFixedBits ((st.1.1.drop 3).take st.2))).length + 1) ≤
          (st.1.2.length + 1) * (st.2 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul1 : (st.1.2.length + 1) *
          ((encNat (natOfFixedBits ((st.1.1.drop (3 + st.2)).take st.2))).length + 1) ≤
          (st.1.2.length + 1) * (st.2 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [Function.comp_apply, encSt, length_encPair, length_encList_bool, encUnary_apply,
        List.length_replicate, List.length_drop]
      have hst2 : st.1.2.length ≤ (st.1.2.length + 1) * (st.2 + 1) := by nlinarith
      omega
    · have hlenB0 : ((st.1.1.drop 3).take st.2).length ≤ st.2 := List.length_take_le _ _
      have hlenB1 : ((st.1.1.drop (3 + st.2)).take st.2).length ≤ st.2 := List.length_take_le _ _
      have hi0_len : (encNat (natOfFixedBits ((st.1.1.drop 3).take st.2))).length ≤ st.2 := by
        rcases Nat.eq_zero_or_pos (natOfFixedBits ((st.1.1.drop 3).take st.2)) with h0 | hpos
        · simp [h0, encNat_apply]
        · rw [encNat_apply, length_bits_eq_log_add_one _ hpos]
          have hlt := (natOfFixedBits_lt_two_pow _).trans_le
            (Nat.pow_le_pow_right (by decide) hlenB0)
          have := Nat.log_lt_of_lt_pow hpos.ne' hlt; omega
      have hi1_len : (encNat (natOfFixedBits ((st.1.1.drop (3 + st.2)).take st.2))).length ≤
          st.2 := by
        rcases Nat.eq_zero_or_pos (natOfFixedBits ((st.1.1.drop (3 + st.2)).take st.2))
          with h0 | hpos
        · simp [h0, encNat_apply]
        · rw [encNat_apply, length_bits_eq_log_add_one _ hpos]
          have hlt := (natOfFixedBits_lt_two_pow _).trans_le
            (Nat.pow_le_pow_right (by decide) hlenB1)
          have := Nat.log_lt_of_lt_pow hpos.ne' hlt; omega
      simp only [Function.comp_apply, encSt, length_encPair, length_encList_bool, encUnary_apply,
        List.length_replicate, List.length_drop]
      omega
  have hs := ComputableInO.fst encNat (encPair encBits encBits)
  have hwx := ComputableInO.snd encNat (encPair encBits encBits)
  have hw := ComputableInDegree.bitsToList.inO_one.comp_linear
    ((ComputableInO.fst encBits encBits).comp_linear hwx)
  have hx := ComputableInDegree.bitsToList.inO_one.comp_linear
    ((ComputableInO.snd encBits encBits).comp_linear hwx)
  have hbInit := computableInO_wireBitWidth_unary.comp hs
  have hinit := (hw.prod hx).prod hbInit
  have hiter := ComputableInO.iterate
    (encB := encSt) hs hinit hstepO
    (R := fun p => p.2.1.length + (p.2.2.length + p.1 + 1) * (wireBitWidth p.1 + 1) +
      wireBitWidth p.1 + 1)
    (Q := fun p => p.2.1.length + p.2.2.length + p.1 + wireBitWidth p.1 + 1)
    (B := fun p => 12 * (p.2.1.length + p.2.2.length + p.1) + wireBitWidth p.1 + 10)
    (fun p k hk => by
      simp only [Function.comp_apply]
      rw [iterate_evalCompactStep_rem, iterate_evalCompactStep_vals_length,
        iterate_evalCompactStep_snd]
      dsimp only
      have hd : (p.2.1.drop (k * (3 + 2 * wireBitWidth p.1))).length ≤ p.2.1.length := by
        simp only [List.length_drop]; omega
      have hmul : (p.2.2.length + k + 1) * (wireBitWidth p.1 + 1) ≤
          (p.2.2.length + p.1 + 1) * (wireBitWidth p.1 + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega)
    (fun p k hk => by
      simp only [Function.comp_apply]
      rw [iterate_evalCompactStep_rem, iterate_evalCompactStep_vals_length,
        iterate_evalCompactStep_snd]
      dsimp only
      have hd : (p.2.1.drop (k * (3 + 2 * wireBitWidth p.1))).length ≤ p.2.1.length := by
        simp only [List.length_drop]; omega
      omega)
    (fun p k hk => by
      simp only [Function.comp_apply, encSt, length_encPair, length_encList_bool, encUnary_apply,
        List.length_replicate, iterate_evalCompactStep_rem, iterate_evalCompactStep_vals_length,
        iterate_evalCompactStep_snd]
      have hd : (p.2.1.drop (k * (3 + 2 * wireBitWidth p.1))).length ≤ p.2.1.length := by
        simp only [List.length_drop]; omega
      omega)
  have hfin : ComputableInO
      (fun st : (List Bool × List Bool) × ℕ =>
        st.1.2.getD (natOfFixedBits (st.1.1.take st.2)) false)
      encSt encBool
      (fun st => st.1.1.length + (st.1.2.length + 1) * (st.2 + 1) + st.2 + 1)
      (fun st => st.1.1.length + st.1.2.length + st.2 + 1) := by
    have hremVals := ComputableInO.fst (encPair (encList encBool) (encList encBool)) encUnary
    have hb := ComputableInO.snd (encPair (encList encBool) (encList encBool)) encUnary
    have hrem := (ComputableInO.fst (encList encBool) (encList encBool)).comp_linear hremVals
    have hvals := (ComputableInO.snd (encList encBool) (encList encBool)).comp_linear hremVals
    have hout := computableInO_natOfFixedBits.comp_linear (hrem.take' hb)
    refine (computableInO_listBool_getD.comp (hvals.prod hout)).mono 64 (fun st => ?_)
      (fun st => ?_)
    · have hlenO : (st.1.1.take st.2).length ≤ st.2 := List.length_take_le _ _
      have ho_len : (encNat (natOfFixedBits (st.1.1.take st.2))).length ≤ st.2 := by
        rcases Nat.eq_zero_or_pos (natOfFixedBits (st.1.1.take st.2)) with h0 | hpos
        · simp [h0, encNat_apply]
        · rw [encNat_apply, length_bits_eq_log_add_one _ hpos]
          have hlt := (natOfFixedBits_lt_two_pow _).trans_le
            (Nat.pow_le_pow_right (by decide) hlenO)
          have := Nat.log_lt_of_lt_pow hpos.ne' hlt; omega
      have hmul : (st.1.2.length + 1) * ((encNat (natOfFixedBits (st.1.1.take st.2))).length + 1) ≤
          (st.1.2.length + 1) * (st.2 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [Function.comp_apply, length_encPair, length_encList_bool, encUnary_apply,
        List.length_replicate]
      have hst2 : st.1.2.length ≤ (st.1.2.length + 1) * (st.2 + 1) := by nlinarith
      omega
    · have hlenO : (st.1.1.take st.2).length ≤ st.2 := List.length_take_le _ _
      have ho_len : (encNat (natOfFixedBits (st.1.1.take st.2))).length ≤ st.2 := by
        rcases Nat.eq_zero_or_pos (natOfFixedBits (st.1.1.take st.2)) with h0 | hpos
        · simp [h0, encNat_apply]
        · rw [encNat_apply, length_bits_eq_log_add_one _ hpos]
          have hlt := (natOfFixedBits_lt_two_pow _).trans_le
            (Nat.pow_le_pow_right (by decide) hlenO)
          have := Nat.log_lt_of_lt_pow hpos.ne' hlt; omega
      simp only [Function.comp_apply, length_encPair, length_encList_bool, encUnary_apply,
        List.length_replicate]
      omega
  refine ((hfin.comp hiter).of_enc_eq
    (g := fun p : ℕ × List Bool × List Bool => evalCompactCircuit p.1 p.2.1 p.2.2)
    (encC := encBool) fun p => by
      simp only [Function.comp_apply, evalCompactCircuit, iterate_evalCompactStep_snd]).mono 128
    (fun p => ?_) (fun p => ?_)
  · simp only [Function.comp_apply]
    have hencS : (encNat p.1).length ≤ Nat.log 2 p.1 + 1 := by
      rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
      · simp [h0, encNat_apply]
      · rw [encNat_apply, length_bits_eq_log_add_one p.1 hpos]
    have hremF : (evalCompactStep^[p.1] ((p.2.1, p.2.2), wireBitWidth p.1)).1.1.length ≤
        p.2.1.length := by
      rw [iterate_evalCompactStep_rem]; simp only [List.length_drop]; omega
    have hvalsF : (evalCompactStep^[p.1] ((p.2.1, p.2.2), wireBitWidth p.1)).1.2.length =
        p.2.2.length + p.1 := iterate_evalCompactStep_vals_length _ _
    have hbF : (evalCompactStep^[p.1] ((p.2.1, p.2.2), wireBitWidth p.1)).2 = wireBitWidth p.1 :=
      iterate_evalCompactStep_snd _ _
    rw [hvalsF, hbF]
    simp only [length_encPair, encBits_apply, wireBitWidth] at hremF ⊢
    have hsq : ((encNat p.1).length + 1) ^ 2 ≤ 4 * (Nat.log 2 p.1 + 1) ^ 2 := by nlinarith
    have hw_le : (p.2.2.length + p.1 + 1) * (Nat.log 2 p.1 + 2 + 1) ≤
        3 * ((p.2.2.length + p.1 + 1) * (Nat.log 2 p.1 + 1)) := by nlinarith
    have hmul_le : (p.1 + 1) * (p.2.1.length + (p.2.2.length + p.1 + 1) * (Nat.log 2 p.1 + 2 + 1) +
        (Nat.log 2 p.1 + 2) + 1 + (12 * (p.2.1.length + p.2.2.length + p.1) +
        (Nat.log 2 p.1 + 2) + 10) + ((encNat p.1).length + 1) ^ 2) ≤
        28 * ((p.1 + 1) * (p.2.1.length + (p.2.2.length + p.1 + 1) * (Nat.log 2 p.1 + 1) +
          (Nat.log 2 p.1 + 1) ^ 2 + 1)) := by
      have h1 : p.2.1.length + (p.2.2.length + p.1 + 1) * (Nat.log 2 p.1 + 2 + 1) +
          (Nat.log 2 p.1 + 2) + 1 + (12 * (p.2.1.length + p.2.2.length + p.1) +
          (Nat.log 2 p.1 + 2) + 10) + ((encNat p.1).length + 1) ^ 2 ≤
          28 * (p.2.1.length + (p.2.2.length + p.1 + 1) * (Nat.log 2 p.1 + 1) +
            (Nat.log 2 p.1 + 1) ^ 2 + 1) := by nlinarith
      calc _ ≤ (p.1 + 1) * (28 * (p.2.1.length + (p.2.2.length + p.1 + 1) * (Nat.log 2 p.1 + 1) +
            (Nat.log 2 p.1 + 1) ^ 2 + 1)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    nlinarith
  · simp only [Function.comp_apply]
    have hencS : (encNat p.1).length ≤ Nat.log 2 p.1 + 1 := by
      rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
      · simp [h0, encNat_apply]
      · rw [encNat_apply, length_bits_eq_log_add_one p.1 hpos]
    have hremF : (evalCompactStep^[p.1] ((p.2.1, p.2.2), wireBitWidth p.1)).1.1.length ≤
        p.2.1.length := by
      rw [iterate_evalCompactStep_rem]; simp only [List.length_drop]; omega
    have hvalsF : (evalCompactStep^[p.1] ((p.2.1, p.2.2), wireBitWidth p.1)).1.2.length =
        p.2.2.length + p.1 := iterate_evalCompactStep_vals_length _ _
    have hbF : (evalCompactStep^[p.1] ((p.2.1, p.2.2), wireBitWidth p.1)).2 = wireBitWidth p.1 :=
      iterate_evalCompactStep_snd _ _
    rw [hvalsF, hbF]
    simp only [length_encPair, encBits_apply, wireBitWidth] at hremF ⊢
    omega

end

end CslibFrontier.Circuit
