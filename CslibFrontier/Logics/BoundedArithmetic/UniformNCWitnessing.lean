/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.UniformCircuits
public import CslibFrontier.Logics.BoundedArithmetic.SpaceSimulation
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
public import CslibFrontier.Computability.Circuit.Formula
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Bounded arithmetic theories (`V⁰`, `VNC¹`, `D¹₂`) and uniform `NC` witnessing

This module develops a two-sorted bounded arithmetic syntax, Gentzen-style sequent calculus, and
constructive `Σ^B_1` witnessing framework connecting weak bounded-induction theories directly to
uniform Boolean circuit families (`NC¹`, `NC^k`, `NC`, `FNC^k`, `FNC`):

* **Two-sorted bounded syntax and `Σ^B_0` circuit compilation**:
  * Number terms `NumTerm r` built from constants, the primary input length `len`, bounded number
    variables, addition, multiplication, truncated subtraction, halving, and binary bit-length
    (`Nat.size`), all evaluated in polynomial time (`NumTerm.computableInPolyTime_eval`) with
    polynomially bounded values (`NumTerm.polynomiallyBounded_evalClosed`) and `O(log n)`
    bit-lengths (`NumTerm.bitLen_evalClosed_le`).
  * Bounded first-order formulas `SigmaB0 L r` over a context `L : List (NumTerm 0)` of length-
    bounded binary strings, compiled explicitly to polynomial-time uniform `O(log n)`-depth De
    Morgan circuits (`SigmaB0.toCircuit`) via balanced fan-in-2 trees (`heapTreeCircuit`), showing
    that every single-string `Σ^B_0`-definable language lies in `PUniformNC 1`.
* **Balanced binary tree evaluation (`MFV`)**:
  * A universal 2-control-bit four-gate operation (`mfvOp`: `AND`, `OR`, `NAND`, `XOR`) compiled
    to a depth-5 De Morgan circuit block (`mfvGateCircuit`) and assembled over a heap-indexed
    balanced binary tree (`mfvCircuit m`), evaluating all `2 * m` tree nodes in depth
    `O(log m)` with polynomial-time uniform circuit codes (`computableInPolyTime_code_mfvCircuit`).
* **Gentzen sequent calculus and `Σ^B_1` witnessing (`V⁰`, `VNC¹`, `D¹₂`)**:
  * `Derivation allowLogInd k Γ Δ`: structural rules, `Σ^B_1`-Cut, `Σ^B_0` validity and case
    splitting, `Σ^B_0`-Comprehension (`comp`), balanced tree evaluation (`mfv`), and—when
    `allowLogInd = true`—logarithmic `Σ^B_1`-Induction (`logInd`) over `|b|` steps.
  * Semantic soundness (`Derivation.sound`) and constructive `Σ^B_1` witnessing
    (`Derivation.witnessing`): every derivation at depth level `k` extracts a polynomial-time
    uniform `FNC^k` circuit family witnessing the sequent.
  * Specializing to closed `Σ^B_1` theorems yields `VNC1_witnessing` (`InPUniformFNC 1`),
    `D12_witnessing` (`InPUniformFNC k`), `D12_witnessing_FNC` (`InPUniformFNCUnion`), and
    `Δ^B_1` language characterizations (`VNC1_deltaB1_mem_PUniformNC_one`,
    `D12_deltaB1_mem_PUniformNCUnion`, `D12_deltaB1_mem_P`).
* **Concrete non-vacuity derivations**:
  * Bitwise complement via `Σ^B_0`-Comprehension (`bitwiseNot_VNC1_witness`).
  * Parity via `MFV` in `VNC¹` (`parity_VNC1_derivation`, `parity_VNC1_witness`), extracting a
    uniform `FNC¹` witness for `parity` (provably outside `AC⁰`).
  * Logarithmic-window reachability via `Σ^B_1`-`LIND` in `D¹₂` (`logWindowOr_D12_derivation`,
    `logWindowOr_D12_witness`), extracting a uniform `FNC² ⊆ FNC` witness.
-/

@[expose] public section

namespace Cslib.Logic.BoundedArithmetic

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM

/-! ### Two-sorted bounded arithmetic terms and string contexts -/

section Syntax

/-- First-order bounded arithmetic number terms with `r` bound number variables and a distinguished
primary string-length parameter `len`. -/
inductive NumTerm : ℕ → Type
  | const {r : ℕ} (c : ℕ) : NumTerm r
  | len {r : ℕ} : NumTerm r
  | var {r : ℕ} (i : Fin r) : NumTerm r
  | add {r : ℕ} (s t : NumTerm r) : NumTerm r
  | mul {r : ℕ} (s t : NumTerm r) : NumTerm r
  | sub {r : ℕ} (s t : NumTerm r) : NumTerm r
  | div2 {r : ℕ} (t : NumTerm r) : NumTerm r
  | bitLen {r : ℕ} (t : NumTerm r) : NumTerm r
  deriving DecidableEq

/-- Evaluate a number term at primary length `n` and bound-variable assignment `ρ`. -/
def NumTerm.eval {r : ℕ} : NumTerm r → ℕ → (Fin r → ℕ) → ℕ
  | .const c, _, _ => c
  | .len, n, _ => n
  | .var i, _, ρ => ρ i
  | .add s t, n, ρ => s.eval n ρ + t.eval n ρ
  | .mul s t, n, ρ => s.eval n ρ * t.eval n ρ
  | .sub s t, n, ρ => s.eval n ρ - t.eval n ρ
  | .div2 t, n, ρ => t.eval n ρ / 2
  | .bitLen t, n, ρ => Nat.size (t.eval n ρ)

/-- Evaluate a closed number term at primary length `n`. -/
def NumTerm.evalClosed (t : NumTerm 0) (n : ℕ) : ℕ :=
  t.eval n Fin.elim0

/-- Shift every bound variable index up by `1` to enter the scope of a new binder. -/
def NumTerm.lift {r : ℕ} : NumTerm r → NumTerm (r + 1)
  | .const c => .const c
  | .len => .len
  | .var i => .var i.succ
  | .add s t => .add s.lift t.lift
  | .mul s t => .mul s.lift t.lift
  | .sub s t => .sub s.lift t.lift
  | .div2 t => .div2 t.lift
  | .bitLen t => .bitLen t.lift

/-- Evaluating a lifted term ignores the newly bound variable `0`. -/
@[simp] theorem NumTerm.eval_lift {r : ℕ} (t : NumTerm r) (n v : ℕ) (ρ : Fin r → ℕ) :
    t.lift.eval n (Fin.cons v ρ) = t.eval n ρ := by
  induction t with
  | const _ | len => rfl
  | var i => simp [NumTerm.lift, NumTerm.eval]
  | add s t ihs iht => simp [NumTerm.lift, NumTerm.eval, ihs, iht]
  | mul s t ihs iht => simp [NumTerm.lift, NumTerm.eval, ihs, iht]
  | sub s t ihs iht => simp [NumTerm.lift, NumTerm.eval, ihs, iht]
  | div2 t iht => simp [NumTerm.lift, NumTerm.eval, iht]
  | bitLen t iht => simp [NumTerm.lift, NumTerm.eval, iht]

/-- Embed a closed number term into any number-variable scope `r`. -/
def NumTerm.ofClosed : ∀ {r : ℕ}, NumTerm 0 → NumTerm r
  | 0, t => t
  | _ + 1, t => (NumTerm.ofClosed t).lift

@[simp] theorem NumTerm.eval_ofClosed {r : ℕ} (t : NumTerm 0) (n : ℕ) (ρ : Fin r → ℕ) :
    (NumTerm.ofClosed t).eval n ρ = t.evalClosed n := by
  induction r with
  | zero =>
    have hρ : ρ = Fin.elim0 := funext fun i => i.elim0
    subst hρ
    rfl
  | succ r ih =>
    have hcons : Fin.cons (ρ 0) (fun i => ρ i.succ) = ρ := Fin.cons_self_tail ρ
    rw [NumTerm.ofClosed, ← hcons, NumTerm.eval_lift, ih]

/-- Evaluating any `NumTerm` is computable in polynomial time in unary. -/
theorem NumTerm.computableInPolyTime_eval {α : Type} {enc : α ↪ List Bool} {r : ℕ}
    (t : NumTerm r) {n : α → ℕ} {ρ : Fin r → α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hρ : ∀ i, ComputableInPolyTime (ρ i) enc encUnary) :
    ComputableInPolyTime (fun a => t.eval (n a) (fun i => ρ i a)) enc encUnary := by
  induction t with
  | const c => exact ComputableInPolyTime.const c
  | len => exact hn
  | var i => exact hρ i
  | add s t ihs iht => exact ComputableInPolyTime.unary_add' ihs iht
  | mul s t ihs iht => exact ComputableInPolyTime.unary_mul' ihs iht
  | sub s t ihs iht => exact ComputableInPolyTime.unary_sub' ihs iht
  | div2 t iht => exact (ComputableInPolyTime.unary_div_const 2).comp iht
  | bitLen t iht =>
    have hbin := ComputableInPolyTime.unary_to_binary.comp iht
    have hlen := (ComputableInPolyTime.encoding_length encNat).comp hbin
    exact computableInPolyTime_congr_fun hlen fun a => by
      simp only [Function.comp_apply, encNat_apply, Nat.size_eq_bits_len, NumTerm.eval]

/-- Evaluating a closed `NumTerm` is polynomial-time in unary. -/
theorem NumTerm.computableInPolyTime_evalClosed (t : NumTerm 0) :
    ComputableInPolyTime t.evalClosed encUnary encUnary :=
  t.computableInPolyTime_eval ComputableInPolyTime.id' fun i => i.elim0

/-- Every closed `NumTerm` is polynomially bounded in `n`. -/
theorem NumTerm.polynomiallyBounded_evalClosed (t : NumTerm 0) :
    PolynomiallyBounded t.evalClosed :=
  t.computableInPolyTime_evalClosed.polynomiallyBounded

/-- Every `NumTerm` has a polynomial upper bound on its value when all bound variables are bounded
by a polynomial in `n`. -/
theorem NumTerm.exists_poly_bound {r : ℕ} (t : NumTerm r) :
    ∀ {B : ℕ → ℕ}, PolynomiallyBounded B →
      ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧
        ∀ (n : ℕ) (ρ : Fin r → ℕ), (∀ i, ρ i ≤ B n) → t.eval n ρ ≤ P n := by
  induction t with
  | const c =>
    intro B _
    exact ⟨fun _ => c, PolynomiallyBounded.const c, fun _ _ _ => le_rfl⟩
  | len =>
    intro B _
    exact ⟨id, PolynomiallyBounded.id, fun _ _ _ => le_rfl⟩
  | var i =>
    intro B hB
    exact ⟨B, hB, fun n ρ hρ => hρ i⟩
  | add s t ihs iht =>
    intro B hB
    obtain ⟨Ps, hPs, hs⟩ := ihs hB
    obtain ⟨Pt, hPt, ht⟩ := iht hB
    exact ⟨fun n => Ps n + Pt n, hPs.add hPt, fun n ρ hρ => Nat.add_le_add (hs n ρ hρ) (ht n ρ hρ)⟩
  | mul s t ihs iht =>
    intro B hB
    obtain ⟨Ps, hPs, hs⟩ := ihs hB
    obtain ⟨Pt, hPt, ht⟩ := iht hB
    exact ⟨fun n => Ps n * Pt n, hPs.mul hPt, fun n ρ hρ => Nat.mul_le_mul (hs n ρ hρ) (ht n ρ hρ)⟩
  | sub s t ihs _ =>
    intro B hB
    obtain ⟨Ps, hPs, hs⟩ := ihs hB
    exact ⟨Ps, hPs, fun n ρ hρ => (Nat.sub_le _ _).trans (hs n ρ hρ)⟩
  | div2 t iht =>
    intro B hB
    obtain ⟨Pt, hPt, ht⟩ := iht hB
    exact ⟨Pt, hPt, fun n ρ hρ => (Nat.div_le_self _ _).trans (ht n ρ hρ)⟩
  | bitLen t iht =>
    intro B hB
    obtain ⟨Pt, hPt, ht⟩ := iht hB
    refine ⟨Pt, hPt, fun n ρ hρ => (Nat.size_le_self _).trans (ht n ρ hρ)⟩

/-- The binary bit-length `|t|` of any closed `NumTerm` grows at most logarithmically in `n`. -/
theorem NumTerm.bitLen_evalClosed_le (t : NumTerm 0) :
    ∃ C, ∀ n, (NumTerm.bitLen t).evalClosed n ≤ C * (Nat.log 2 n + 1) := by
  obtain ⟨A, D, hAD⟩ := polynomiallyBounded_iff_le.mp t.polynomiallyBounded_evalClosed
  refine ⟨Nat.size A + 2 * D + 1, fun n => ?_⟩
  have h1 := length_encNat_le_of_le_mul_pow (hAD n)
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.log2_eq_log_two] at h1
  exact h1

/-- Total bit length of a string context `L : List (NumTerm 0)` at primary length `n`. -/
@[reducible] def totalLen : List (NumTerm 0) → ℕ → ℕ
  | [], _ => 0
  | t :: ts, n => t.evalClosed n + totalLen ts n

@[simp] theorem totalLen_nil (n : ℕ) : totalLen [] n = 0 := rfl

@[simp] theorem totalLen_cons (t : NumTerm 0) (L : List (NumTerm 0)) (n : ℕ) :
    totalLen (t :: L) n = t.evalClosed n + totalLen L n := rfl

theorem totalLen_append (L₁ L₂ : List (NumTerm 0)) (n : ℕ) :
    totalLen (L₁ ++ L₂) n = totalLen L₁ n + totalLen L₂ n := by
  induction L₁ with
  | nil => simp
  | cons t ts ih => simp [ih, Nat.add_assoc]

/-- Starting bit offset of string `i` inside the flattened context `L` at primary length `n`. -/
def strOffset (L : List (NumTerm 0)) (i : Fin L.length) (n : ℕ) : ℕ :=
  totalLen (L.take i.val) n

theorem strOffset_add_le (L : List (NumTerm 0)) (i : Fin L.length) (n : ℕ) :
    strOffset L i n + L[i.val].evalClosed n ≤ totalLen L n := by
  unfold strOffset
  have hsplit : L = L.take i.val ++ L[i.val] :: L.drop (i.val + 1) := by
    rw [← List.drop_eq_getElem_cons i.isLt, List.take_append_drop]
  conv_rhs => rw [hsplit]
  rw [totalLen_append, totalLen_cons]
  omega

@[simp] theorem strOffset_zero (t : NumTerm 0) (L : List (NumTerm 0)) (n : ℕ) :
    strOffset (t :: L) ⟨0, Nat.succ_pos _⟩ n = 0 := rfl

@[simp] theorem strOffset_succ (t : NumTerm 0) (L : List (NumTerm 0)) (i : Fin L.length) (n : ℕ) :
    strOffset (t :: L) i.succ n = t.evalClosed n + strOffset L i n := rfl

/-- `totalLen L` is polynomial-time in unary. -/
theorem computableInPolyTime_totalLen (L : List (NumTerm 0)) :
    ComputableInPolyTime (totalLen L) encUnary encUnary := by
  induction L with
  | nil => exact ComputableInPolyTime.const 0
  | cons t ts ih =>
    exact ComputableInPolyTime.unary_add' t.computableInPolyTime_evalClosed ih

/-- `totalLen L` is polynomially bounded in `n`. -/
theorem polynomiallyBounded_totalLen (L : List (NumTerm 0)) :
    PolynomiallyBounded (totalLen L) :=
  (computableInPolyTime_totalLen L).polynomiallyBounded

/-- `strOffset L i` is polynomial-time in unary. -/
theorem computableInPolyTime_strOffset (L : List (NumTerm 0)) (i : Fin L.length) :
    ComputableInPolyTime (strOffset L i) encUnary encUnary :=
  computableInPolyTime_totalLen (L.take i.val)

/-- Read bit `k` of string `i` in a flattened string environment `X`, returning `false` past the
string's length bound. -/
def strBit (L : List (NumTerm 0)) {n : ℕ} (X : BitString (totalLen L n))
    (i : Fin L.length) (k : ℕ) : Bool :=
  if h : k < L[i.val].evalClosed n then
    X ⟨strOffset L i n + k, Nat.lt_of_lt_of_le (Nat.add_lt_add_left h _) (strOffset_add_le L i n)⟩
  else false

/-- Extract string `i` as a `BitString` from a flattened environment `X`. -/
def strSlice (L : List (NumTerm 0)) {n : ℕ} (X : BitString (totalLen L n)) (i : Fin L.length) :
    BitString (L[i.val].evalClosed n) :=
  fun k => X ⟨strOffset L i n + k.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) (strOffset_add_le L i n)⟩

@[simp] theorem strBit_cons_zero (t : NumTerm 0) (L : List (NumTerm 0)) {n : ℕ}
    (w : BitString (t.evalClosed n)) (X : BitString (totalLen L n))
    (h0 : 0 < (t :: L).length) (k : ℕ) :
    strBit (t :: L) (Fin.append w X) ⟨0, h0⟩ k =
      if h : k < t.evalClosed n then w ⟨k, h⟩ else false := by
  simp only [strBit, List.getElem_cons_zero]
  by_cases h : k < t.evalClosed n
  · rw [dite_eq_left h, dite_eq_left h]
    have hfin : (⟨strOffset (t :: L) ⟨0, h0⟩ n + k,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left h _) (strOffset_add_le (t :: L) ⟨0, h0⟩ n)⟩ :
          Fin (t.evalClosed n + totalLen L n)) = Fin.castAdd (totalLen L n) ⟨k, h⟩ := by
      apply Fin.ext; simp [strOffset]
    change (Fin.append w X) ⟨strOffset (t :: L) ⟨0, h0⟩ n + k, _⟩ = w ⟨k, h⟩
    rw [hfin, Fin.append_left]
  · rw [dite_eq_right h, dite_eq_right h]

@[simp] theorem strBit_cons_succ (t : NumTerm 0) (L : List (NumTerm 0)) {n : ℕ}
    (w : BitString (t.evalClosed n)) (X : BitString (totalLen L n))
    (i : Fin L.length) (k : ℕ) :
    strBit (t :: L) (Fin.append w X) i.succ k = strBit L X i k := by
  simp only [strBit, Fin.val_succ, List.getElem_cons_succ]
  by_cases h : k < L[i.val].evalClosed n
  · rw [dite_eq_left h, dite_eq_left h]
    have hfin : (⟨strOffset (t :: L) i.succ n + k,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left h _) (strOffset_add_le (t :: L) i.succ n)⟩ :
          Fin (t.evalClosed n + totalLen L n)) =
        Fin.natAdd (t.evalClosed n)
          ⟨strOffset L i n + k,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left h _) (strOffset_add_le L i n)⟩ := by
      apply Fin.ext; simp [strOffset_succ, Nat.add_assoc]
    change (Fin.append w X) ⟨strOffset (t :: L) i.succ n + k, _⟩ = _
    rw [hfin, Fin.append_right]
  · rw [dite_eq_right h, dite_eq_right h]

/-! ### Bounded first-order (`Σ^B_0`) formulas and uniform `NC¹` compilation -/

/-- Bounded first-order formulas (`Σ^B_0`) over string context `L` with `r` bound number variables.
Every quantifier is bounded by a `NumTerm`. -/
inductive SigmaB0 (L : List (NumTerm 0)) : ℕ → Type
  | tt {r : ℕ} : SigmaB0 L r
  | ff {r : ℕ} : SigmaB0 L r
  | eqNum {r : ℕ} (s t : NumTerm r) : SigmaB0 L r
  | ltNum {r : ℕ} (s t : NumTerm r) : SigmaB0 L r
  | bit {r : ℕ} (idx : Fin L.length) (pos : NumTerm r) : SigmaB0 L r
  | not {r : ℕ} (φ : SigmaB0 L r) : SigmaB0 L r
  | and {r : ℕ} (φ ψ : SigmaB0 L r) : SigmaB0 L r
  | or {r : ℕ} (φ ψ : SigmaB0 L r) : SigmaB0 L r
  | bAll {r : ℕ} (bound : NumTerm r) (body : SigmaB0 L (r + 1)) : SigmaB0 L r
  | bEx {r : ℕ} (bound : NumTerm r) (body : SigmaB0 L (r + 1)) : SigmaB0 L r

/-- Derived implication in `Σ^B_0`. -/
def SigmaB0.imp {L : List (NumTerm 0)} {r : ℕ} (φ ψ : SigmaB0 L r) : SigmaB0 L r :=
  .or (.not φ) ψ

/-- Derived biconditional in `Σ^B_0`. -/
def SigmaB0.iff {L : List (NumTerm 0)} {r : ℕ} (φ ψ : SigmaB0 L r) : SigmaB0 L r :=
  .and (φ.imp ψ) (ψ.imp φ)

/-- Derived XOR in `Σ^B_0`. -/
def SigmaB0.xor {L : List (NumTerm 0)} {r : ℕ} (φ ψ : SigmaB0 L r) : SigmaB0 L r :=
  .and (.or φ ψ) (.not (.and φ ψ))

/-- Boolean semantics of a `Σ^B_0` formula. -/
def SigmaB0.eval {L : List (NumTerm 0)} :
    ∀ {r : ℕ}, SigmaB0 L r → (n : ℕ) → (Fin r → ℕ) → BitString (totalLen L n) → Bool
  | _, .tt, _, _, _ => true
  | _, .ff, _, _, _ => false
  | _, .eqNum s t, n, ρ, _ => decide (s.eval n ρ = t.eval n ρ)
  | _, .ltNum s t, n, ρ, _ => decide (s.eval n ρ < t.eval n ρ)
  | _, .bit idx pos, n, ρ, X => strBit L X idx (pos.eval n ρ)
  | _, .not φ, n, ρ, X => !(φ.eval n ρ X)
  | _, .and φ ψ, n, ρ, X => φ.eval n ρ X && ψ.eval n ρ X
  | _, .or φ ψ, n, ρ, X => φ.eval n ρ X || ψ.eval n ρ X
  | _, .bAll b ψ, n, ρ, X => decide (∀ y : Fin (b.eval n ρ), ψ.eval n (Fin.cons y.val ρ) X = true)
  | _, .bEx b ψ, n, ρ, X => decide (∃ y : Fin (b.eval n ρ), ψ.eval n (Fin.cons y.val ρ) X = true)

@[simp] theorem SigmaB0.eval_imp {L : List (NumTerm 0)} {r n : ℕ} (φ ψ : SigmaB0 L r)
    (ρ : Fin r → ℕ) (X : BitString (totalLen L n)) :
    (φ.imp ψ).eval n ρ X = (!(φ.eval n ρ X) || ψ.eval n ρ X) := rfl

@[simp] theorem SigmaB0.eval_iff {L : List (NumTerm 0)} {r n : ℕ} (φ ψ : SigmaB0 L r)
    (ρ : Fin r → ℕ) (X : BitString (totalLen L n)) :
    (φ.iff ψ).eval n ρ X = (φ.eval n ρ X == ψ.eval n ρ X) := by
  simp only [SigmaB0.iff, SigmaB0.imp, SigmaB0.eval]
  cases φ.eval n ρ X <;> cases ψ.eval n ρ X <;> rfl

@[simp] theorem SigmaB0.eval_xor {L : List (NumTerm 0)} {r n : ℕ} (φ ψ : SigmaB0 L r)
    (ρ : Fin r → ℕ) (X : BitString (totalLen L n)) :
    (φ.xor ψ).eval n ρ X = (φ.eval n ρ X ^^ ψ.eval n ρ X) := by
  simp only [SigmaB0.xor, SigmaB0.eval]
  cases φ.eval n ρ X <;> cases ψ.eval n ρ X <;> rfl

/-- Shift string references in a `Σ^B_0` formula past a newly prepended string of length `b`. -/
def SigmaB0.weakenHead {L : List (NumTerm 0)} (b : NumTerm 0) :
    ∀ {r : ℕ}, SigmaB0 L r → SigmaB0 (b :: L) r
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .eqNum s t => .eqNum s t
  | _, .ltNum s t => .ltNum s t
  | _, .bit idx pos => .bit idx.succ pos
  | _, .not φ => .not (φ.weakenHead b)
  | _, .and φ ψ => .and (φ.weakenHead b) (ψ.weakenHead b)
  | _, .or φ ψ => .or (φ.weakenHead b) (ψ.weakenHead b)
  | _, .bAll bound body => .bAll bound (body.weakenHead b)
  | _, .bEx bound body => .bEx bound (body.weakenHead b)

/-- Evaluating a head-weakened `Σ^B_0` formula ignores the prepended string. -/
@[simp] theorem SigmaB0.eval_weakenHead {L : List (NumTerm 0)} (b : NumTerm 0) {r n : ℕ}
    (φ : SigmaB0 L r) (ρ : Fin r → ℕ) (w : BitString (b.evalClosed n))
    (X : BitString (totalLen L n)) :
    (φ.weakenHead b).eval n ρ (Fin.append w X) = φ.eval n ρ X := by
  induction φ with
  | tt | ff | eqNum _ _ | ltNum _ _ => rfl
  | bit idx pos => exact strBit_cons_succ b L w X idx (pos.eval n ρ)
  | not φ ih => simp [SigmaB0.weakenHead, SigmaB0.eval, ih]
  | and φ ψ ih₁ ih₂ => simp [SigmaB0.weakenHead, SigmaB0.eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [SigmaB0.weakenHead, SigmaB0.eval, ih₁, ih₂]
  | bAll bound body ih =>
    simp only [SigmaB0.weakenHead, SigmaB0.eval]
    congr 1
    exact propext (forall_congr' fun y => by rw [ih (Fin.cons y.val ρ)])
  | bEx bound body ih =>
    simp only [SigmaB0.weakenHead, SigmaB0.eval]
    congr 1
    exact propext (exists_congr fun y => by rw [ih (Fin.cons y.val ρ)])

/-- Lift all bound number variables of a `Σ^B_0` formula by `1`. -/
def SigmaB0.liftNum {L : List (NumTerm 0)} : ∀ {r : ℕ}, SigmaB0 L r → SigmaB0 L (r + 1)
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .eqNum s t => .eqNum s.lift t.lift
  | _, .ltNum s t => .ltNum s.lift t.lift
  | _, .bit idx pos => .bit idx pos.lift
  | _, .not φ => .not φ.liftNum
  | _, .and φ ψ => .and φ.liftNum ψ.liftNum
  | _, .or φ ψ => .or φ.liftNum ψ.liftNum
  | _, .bAll _ _ => .tt -- unused for quantifier-free lifts; use general `substNum` when needed
  | _, .bEx _ _ => .ff

/-- Compile a `Σ^B_0` formula at primary length `n` and number assignment `ρ` to a single-output
De Morgan Boolean circuit on `totalLen L n` input wires. Bounded quantifiers are compiled to
balanced fan-in-2 trees (`heapTreeCircuit`) of depth `O(log n)`. -/
def SigmaB0.toCircuit {L : List (NumTerm 0)} :
    ∀ {r : ℕ}, SigmaB0 L r → (n : ℕ) → (Fin r → ℕ) →
      Circuit Boolean.signature (totalLen L n) 1
  | _, .tt, _, _ => Circuit.oneGate (σ := Boolean.signature) (Boolean.Op.const true) Fin.elim0
  | _, .ff, _, _ => Circuit.oneGate (σ := Boolean.signature) (Boolean.Op.const false) Fin.elim0
  | _, .eqNum s t, n, ρ =>
    Circuit.oneGate (σ := Boolean.signature)
      (Boolean.Op.const (decide (s.eval n ρ = t.eval n ρ))) Fin.elim0
  | _, .ltNum s t, n, ρ =>
    Circuit.oneGate (σ := Boolean.signature)
      (Boolean.Op.const (decide (s.eval n ρ < t.eval n ρ))) Fin.elim0
  | _, .bit idx pos, n, ρ =>
    if h : pos.eval n ρ < L[idx.val].evalClosed n then
      Circuit.wiring Boolean.signature fun _ =>
        ⟨strOffset L idx n + pos.eval n ρ,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left h _) (strOffset_add_le L idx n)⟩
    else
      Circuit.oneGate (σ := Boolean.signature) (Boolean.Op.const false) Fin.elim0
  | _, .not φ, n, ρ =>
    (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not _root_.id).comp (φ.toCircuit n ρ)
  | _, .and φ ψ, n, ρ =>
    (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.and _root_.id).comp
      ((φ.toCircuit n ρ).append (ψ.toCircuit n ρ))
  | _, .or φ ψ, n, ρ =>
    (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.or _root_.id).comp
      ((φ.toCircuit n ρ).append (ψ.toCircuit n ρ))
  | _, .bAll b ψ, n, ρ =>
    (heapTreeCircuit false (b.eval n ρ)).comp
      (Circuit.pi fun y : Fin (b.eval n ρ) => ψ.toCircuit n (Fin.cons y.val ρ))
  | _, .bEx b ψ, n, ρ =>
    (heapTreeCircuit true (b.eval n ρ)).comp
      (Circuit.pi fun y : Fin (b.eval n ρ) => ψ.toCircuit n (Fin.cons y.val ρ))

/-- Exact correctness of `SigmaB0.toCircuit`: evaluating the compiled circuit matches `eval`. -/
theorem SigmaB0.eval_toCircuit {L : List (NumTerm 0)} {r : ℕ} (φ : SigmaB0 L r)
    (n : ℕ) (ρ : Fin r → ℕ) (X : BitString (totalLen L n)) :
    (φ.toCircuit n ρ).eval Boolean.interpretation X 0 = φ.eval n ρ X := by
  induction φ with
  | tt | ff | eqNum _ _ | ltNum _ _ =>
    simp [SigmaB0.toCircuit, SigmaB0.eval, Circuit.eval_oneGate, Boolean.interpretation]
  | bit idx pos =>
    simp only [SigmaB0.toCircuit, SigmaB0.eval, strBit]
    split_ifs with h
    · rfl
    · simp [Circuit.eval_oneGate, Boolean.interpretation]
  | not φ ih =>
    rw [SigmaB0.toCircuit, Circuit.eval_comp, Circuit.eval_oneGate]
    simpa [Boolean.interpretation, SigmaB0.eval] using congrArg (!·) (ih ρ)
  | and φ ψ ih₁ ih₂ =>
    rw [SigmaB0.toCircuit, Circuit.eval_comp, Circuit.eval_oneGate]
    have h0 : ((φ.toCircuit n ρ).append (ψ.toCircuit n ρ)).eval Boolean.interpretation X 0 =
        φ.eval n ρ X := by
      have : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := rfl
      rw [this, Circuit.eval_append, Fin.append_left, ih₁ ρ]
    have h1 : ((φ.toCircuit n ρ).append (ψ.toCircuit n ρ)).eval Boolean.interpretation X 1 =
        ψ.eval n ρ X := by
      have : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := rfl
      rw [this, Circuit.eval_append, Fin.append_right, ih₂ ρ]
    simp only [Boolean.interpretation, _root_.id, h0, h1, SigmaB0.eval]
  | or φ ψ ih₁ ih₂ =>
    rw [SigmaB0.toCircuit, Circuit.eval_comp, Circuit.eval_oneGate]
    have h0 : ((φ.toCircuit n ρ).append (ψ.toCircuit n ρ)).eval Boolean.interpretation X 0 =
        φ.eval n ρ X := by
      have : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := rfl
      rw [this, Circuit.eval_append, Fin.append_left, ih₁ ρ]
    have h1 : ((φ.toCircuit n ρ).append (ψ.toCircuit n ρ)).eval Boolean.interpretation X 1 =
        ψ.eval n ρ X := by
      have : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := rfl
      rw [this, Circuit.eval_append, Fin.append_right, ih₂ ρ]
    simp only [Boolean.interpretation, _root_.id, h0, h1, SigmaB0.eval]
  | bAll b ψ ih =>
    rw [SigmaB0.toCircuit, Circuit.eval_comp]
    have htree := congrFun (computes_heapTreeCircuit false (b.eval n ρ)
      ((Circuit.pi fun y : Fin (b.eval n ρ) => ψ.toCircuit n (Fin.cons y.val ρ)).eval
        Boolean.interpretation X)) 0
    rw [htree]
    simp only [single, Bool.false_eq_true, ↓reduceIte, Circuit.eval_pi, SigmaB0.eval]
    congr 1
    exact propext (forall_congr' fun y => by rw [ih (Fin.cons y.val ρ)])
  | bEx b ψ ih =>
    rw [SigmaB0.toCircuit, Circuit.eval_comp]
    have htree := congrFun (computes_heapTreeCircuit true (b.eval n ρ)
      ((Circuit.pi fun y : Fin (b.eval n ρ) => ψ.toCircuit n (Fin.cons y.val ρ)).eval
        Boolean.interpretation X)) 0
    rw [htree]
    simp only [single, ↓reduceIte, Circuit.eval_pi, SigmaB0.eval]
    congr 1
    exact propext (exists_congr fun y => by rw [ih (Fin.cons y.val ρ)])

/-- Logarithmic depth bound for `SigmaB0.toCircuit` whenever bound variables are polynomially
bounded in `n`. -/
theorem SigmaB0.depth_toCircuit_le {L : List (NumTerm 0)} {r : ℕ} (φ : SigmaB0 L r) :
    ∀ {B : ℕ → ℕ}, PolynomiallyBounded B →
      ∃ c : ℕ, ∀ (n : ℕ) (ρ : Fin r → ℕ), (∀ i, ρ i ≤ B n) →
        (φ.toCircuit n ρ).depth ≤ c * (Nat.log 2 n + 1) := by
  induction φ with
  | tt | ff | eqNum _ _ | ltNum _ _ =>
    intro B _
    refine ⟨1, fun n ρ _ => ?_⟩
    simp only [SigmaB0.toCircuit, Circuit.depth_oneGate, one_mul]
    omega
  | bit idx pos =>
    intro B _
    refine ⟨1, fun n ρ _ => ?_⟩
    simp only [SigmaB0.toCircuit, one_mul]
    split_ifs <;> simp
  | not φ ih =>
    intro B hB
    obtain ⟨c, hc⟩ := ih hB
    refine ⟨c + 1, fun n ρ hρ => ?_⟩
    calc (Circuit.comp (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not _root_.id)
            (φ.toCircuit n ρ)).depth
        ≤ (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not _root_.id).depth +
            (φ.toCircuit n ρ).depth := Circuit.depth_comp_le _ _
      _ ≤ 1 + c * (Nat.log 2 n + 1) := by
            have := hc n ρ hρ; simp only [Circuit.depth_oneGate]; omega
      _ ≤ (c + 1) * (Nat.log 2 n + 1) := by nlinarith
  | and φ ψ ih₁ ih₂ =>
    intro B hB
    obtain ⟨c₁, hc₁⟩ := ih₁ hB
    obtain ⟨c₂, hc₂⟩ := ih₂ hB
    refine ⟨max c₁ c₂ + 1, fun n ρ hρ => ?_⟩
    have ha : ((φ.toCircuit n ρ).append (ψ.toCircuit n ρ)).depth ≤
        max c₁ c₂ * (Nat.log 2 n + 1) :=
      (Circuit.depth_append_le _ _).trans (max_le
        ((hc₁ n ρ hρ).trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
        ((hc₂ n ρ hρ).trans (Nat.mul_le_mul_right _ (le_max_right _ _))))
    calc ((Circuit.oneGate (σ := Boolean.signature) Boolean.Op.and _root_.id).comp
            ((φ.toCircuit n ρ).append (ψ.toCircuit n ρ))).depth
        ≤ 1 + ((φ.toCircuit n ρ).append (ψ.toCircuit n ρ)).depth := by
            simpa [Circuit.depth_oneGate] using Circuit.depth_comp_le
              (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.and _root_.id)
              ((φ.toCircuit n ρ).append (ψ.toCircuit n ρ))
      _ ≤ (max c₁ c₂ + 1) * (Nat.log 2 n + 1) := by nlinarith
  | or φ ψ ih₁ ih₂ =>
    intro B hB
    obtain ⟨c₁, hc₁⟩ := ih₁ hB
    obtain ⟨c₂, hc₂⟩ := ih₂ hB
    refine ⟨max c₁ c₂ + 1, fun n ρ hρ => ?_⟩
    have ha : ((φ.toCircuit n ρ).append (ψ.toCircuit n ρ)).depth ≤
        max c₁ c₂ * (Nat.log 2 n + 1) :=
      (Circuit.depth_append_le _ _).trans (max_le
        ((hc₁ n ρ hρ).trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
        ((hc₂ n ρ hρ).trans (Nat.mul_le_mul_right _ (le_max_right _ _))))
    calc ((Circuit.oneGate (σ := Boolean.signature) Boolean.Op.or _root_.id).comp
            ((φ.toCircuit n ρ).append (ψ.toCircuit n ρ))).depth
        ≤ 1 + ((φ.toCircuit n ρ).append (ψ.toCircuit n ρ)).depth := by
            simpa [Circuit.depth_oneGate] using Circuit.depth_comp_le
              (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.or _root_.id)
              ((φ.toCircuit n ρ).append (ψ.toCircuit n ρ))
      _ ≤ (max c₁ c₂ + 1) * (Nat.log 2 n + 1) := by nlinarith
  | bAll b ψ ih =>
    intro B hB
    obtain ⟨Pb, hPb, hble⟩ := b.exists_poly_bound hB
    let B' (n : ℕ) := B n + Pb n
    have hB' : PolynomiallyBounded B' := hB.add hPb
    obtain ⟨cψ, hcψ⟩ := ih hB'
    obtain ⟨E, hE⟩ := log_add_one_le_mul_of_polynomiallyBounded hPb
    refine ⟨E + 1 + cψ, fun n ρ hρ => ?_⟩
    have htree : (heapTreeCircuit false (b.eval n ρ)).depth ≤ (E + 1) * (Nat.log 2 n + 1) := by
      have hd := depth_heapTreeCircuit_le false (b.eval n ρ)
      have hmax : max 1 (Nat.clog 2 (b.eval n ρ)) ≤ Nat.clog 2 (b.eval n ρ) + 1 := by omega
      have hclog : Nat.clog 2 (b.eval n ρ) ≤ Nat.log 2 (Pb n) + 1 := by
        have hle := hble n ρ hρ
        rcases Nat.eq_zero_or_pos (b.eval n ρ) with h0 | hpos
        · simp [h0]
        · exact (Nat.clog_mono_right 2 hle).trans
            (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two (Pb n)).le)
      have hEn := hE n
      nlinarith
    have hpi : (Circuit.pi fun y : Fin (b.eval n ρ) =>
        ψ.toCircuit n (Fin.cons y.val ρ)).depth ≤ cψ * (Nat.log 2 n + 1) := by
      refine Circuit.depth_pi_le _ fun y => hcψ n (Fin.cons y.val ρ) fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        have h1 := hble n ρ hρ
        have hy := y.isLt
        dsimp only [B']
        omega
      · simp only [Fin.cons_succ]
        have h1 := hρ j
        dsimp only [B']
        omega
    calc ((heapTreeCircuit false (b.eval n ρ)).comp
            (Circuit.pi fun y : Fin (b.eval n ρ) => ψ.toCircuit n (Fin.cons y.val ρ))).depth
        ≤ (heapTreeCircuit false (b.eval n ρ)).depth +
            (Circuit.pi fun y : Fin (b.eval n ρ) => ψ.toCircuit n (Fin.cons y.val ρ)).depth :=
          Circuit.depth_comp_le _ _
      _ ≤ (E + 1 + cψ) * (Nat.log 2 n + 1) := by nlinarith
  | bEx b ψ ih =>
    intro B hB
    obtain ⟨Pb, hPb, hble⟩ := b.exists_poly_bound hB
    let B' (n : ℕ) := B n + Pb n
    have hB' : PolynomiallyBounded B' := hB.add hPb
    obtain ⟨cψ, hcψ⟩ := ih hB'
    obtain ⟨E, hE⟩ := log_add_one_le_mul_of_polynomiallyBounded hPb
    refine ⟨E + 1 + cψ, fun n ρ hρ => ?_⟩
    have htree : (heapTreeCircuit true (b.eval n ρ)).depth ≤ (E + 1) * (Nat.log 2 n + 1) := by
      have hd := depth_heapTreeCircuit_le true (b.eval n ρ)
      have hmax : max 1 (Nat.clog 2 (b.eval n ρ)) ≤ Nat.clog 2 (b.eval n ρ) + 1 := by omega
      have hclog : Nat.clog 2 (b.eval n ρ) ≤ Nat.log 2 (Pb n) + 1 := by
        have hle := hble n ρ hρ
        rcases Nat.eq_zero_or_pos (b.eval n ρ) with h0 | hpos
        · simp [h0]
        · exact (Nat.clog_mono_right 2 hle).trans
            (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two (Pb n)).le)
      have hEn := hE n
      nlinarith
    have hpi : (Circuit.pi fun y : Fin (b.eval n ρ) =>
        ψ.toCircuit n (Fin.cons y.val ρ)).depth ≤ cψ * (Nat.log 2 n + 1) := by
      refine Circuit.depth_pi_le _ fun y => hcψ n (Fin.cons y.val ρ) fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        have h1 := hble n ρ hρ
        have hy := y.isLt
        dsimp only [B']
        omega
      · simp only [Fin.cons_succ]
        have h1 := hρ j
        dsimp only [B']
        omega
    calc ((heapTreeCircuit true (b.eval n ρ)).comp
            (Circuit.pi fun y : Fin (b.eval n ρ) => ψ.toCircuit n (Fin.cons y.val ρ))).depth
        ≤ (heapTreeCircuit true (b.eval n ρ)).depth +
            (Circuit.pi fun y : Fin (b.eval n ρ) => ψ.toCircuit n (Fin.cons y.val ρ)).depth :=
          Circuit.depth_comp_le _ _
      _ ≤ (E + 1 + cψ) * (Nat.log 2 n + 1) := by nlinarith

/-- Polynomial-time uniformity of `SigmaB0.toCircuit` over any polynomial-time unary parameter
family `(n, ρ)`. -/
theorem SigmaB0.computableInPolyTime_code_toCircuit {L : List (NumTerm 0)} {r : ℕ}
    (φ : SigmaB0 L r) :
    ∀ {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {ρ : Fin r → α → ℕ},
      ComputableInPolyTime n enc encUnary →
      (∀ i, ComputableInPolyTime (ρ i) enc encUnary) →
      ComputableInPolyTime (fun a => (φ.toCircuit (n a) (fun i => ρ i a)).code)
        enc Boolean.encCode := by
  induction φ with
  | tt =>
    intro α enc n ρ hn _
    have hin : ComputableInPolyTime (fun a => totalLen L (n a)) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((computableInPolyTime_totalLen L).comp hn)
    exact Circuit.computableInPolyTime_code_oneGate (σ := Boolean.signature)
      (encOp := Boolean.encOp) (Boolean.Op.const true) hin (fun j => j.elim0)
  | ff =>
    intro α enc n ρ hn _
    have hin : ComputableInPolyTime (fun a => totalLen L (n a)) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((computableInPolyTime_totalLen L).comp hn)
    exact Circuit.computableInPolyTime_code_oneGate (σ := Boolean.signature)
      (encOp := Boolean.encOp) (Boolean.Op.const false) hin (fun j => j.elim0)
  | eqNum s t =>
    intro α enc n ρ hn hρ
    have hin : ComputableInPolyTime (fun a => totalLen L (n a)) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((computableInPolyTime_totalLen L).comp hn)
    have hs := s.computableInPolyTime_eval hn hρ
    have ht := t.computableInPolyTime_eval hn hρ
    have hcmp : ComputableInPolyTime (fun a => decide (s.eval (n a) (fun i => ρ i a) =
        t.eval (n a) (fun i => ρ i a))) enc encBool :=
      computableInPolyTime_congr_fun (ComputableInPolyTime.unary_beq hs ht) fun a => by
        by_cases h : s.eval (n a) (fun i => ρ i a) = t.eval (n a) (fun i => ρ i a) <;> simp [h]
    have htrue := Circuit.computableInPolyTime_code_oneGate (σ := Boolean.signature)
      (encOp := Boolean.encOp) (Boolean.Op.const true)
      (args := fun _ => Fin.elim0) hin (fun j => j.elim0)
    have hfalse := Circuit.computableInPolyTime_code_oneGate (σ := Boolean.signature)
      (encOp := Boolean.encOp) (Boolean.Op.const false)
      (args := fun _ => Fin.elim0) hin (fun j => j.elim0)
    refine computableInPolyTime_congr_fun (hcmp.ite htrue hfalse) fun a => ?_
    dsimp only [SigmaB0.toCircuit]
    cases decide (s.eval (n a) (fun i => ρ i a) = t.eval (n a) (fun i => ρ i a)) <;> rfl
  | ltNum s t =>
    intro α enc n ρ hn hρ
    have hin : ComputableInPolyTime (fun a => totalLen L (n a)) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((computableInPolyTime_totalLen L).comp hn)
    have hs := s.computableInPolyTime_eval hn hρ
    have ht := t.computableInPolyTime_eval hn hρ
    have hcmp : ComputableInPolyTime (fun a => decide (s.eval (n a) (fun i => ρ i a) <
        t.eval (n a) (fun i => ρ i a))) enc encBool :=
      ComputableInPolyTime.unary_lt' hs ht
    have htrue := Circuit.computableInPolyTime_code_oneGate (σ := Boolean.signature)
      (encOp := Boolean.encOp) (Boolean.Op.const true)
      (args := fun _ => Fin.elim0) hin (fun j => j.elim0)
    have hfalse := Circuit.computableInPolyTime_code_oneGate (σ := Boolean.signature)
      (encOp := Boolean.encOp) (Boolean.Op.const false)
      (args := fun _ => Fin.elim0) hin (fun j => j.elim0)
    refine computableInPolyTime_congr_fun (hcmp.ite htrue hfalse) fun a => ?_
    dsimp only [SigmaB0.toCircuit]
    cases decide (s.eval (n a) (fun i => ρ i a) < t.eval (n a) (fun i => ρ i a)) <;> rfl
  | bit idx pos =>
    intro α enc n ρ hn hρ
    have hin : ComputableInPolyTime (fun a => totalLen L (n a)) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((computableInPolyTime_totalLen L).comp hn)
    have hpos := pos.computableInPolyTime_eval hn hρ
    have hlen : ComputableInPolyTime (fun a => L[idx.val].evalClosed (n a)) enc encUnary :=
      L[idx.val].computableInPolyTime_evalClosed.comp hn
    have hlt : ComputableInPolyTime
        (fun a => decide (pos.eval (n a) (fun i => ρ i a) < L[idx.val].evalClosed (n a)))
        enc encBool :=
      ComputableInPolyTime.unary_lt' hpos hlen
    have hoff : ComputableInPolyTime (fun a => strOffset L idx (n a)) enc encUnary :=
      (computableInPolyTime_strOffset L idx).comp hn
    have hwire : ComputableInPolyTime
        (fun a => strOffset L idx (n a) + pos.eval (n a) (fun i => ρ i a)) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hoff hpos)
    have htrueCode : ComputableInPolyTime
        (fun a => (([] : List (Boolean.Op × List ℕ)),
          [strOffset L idx (n a) + pos.eval (n a) (fun i => ρ i a)])) enc Boolean.encCode :=
      (ComputableInPolyTime.const (encOut := encList Boolean.encGate) []).prod
        (hwire.cons' (ComputableInPolyTime.const []))
    have hfalseCode := Circuit.computableInPolyTime_code_oneGate (σ := Boolean.signature)
      (encOp := Boolean.encOp) (Boolean.Op.const false)
      (args := fun _ => Fin.elim0) hin (fun j => j.elim0)
    refine computableInPolyTime_congr_fun (hlt.ite htrueCode hfalseCode) fun a => ?_
    simp only [SigmaB0.toCircuit, decide_eq_true_eq]
    split_ifs with h
    · simp [Circuit.code, Circuit.wiring]
    · rfl
  | not φ ih =>
    intro α enc n ρ hn hρ
    have hin : ComputableInPolyTime (fun a => totalLen L (n a)) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((computableInPolyTime_totalLen L).comp hn)
    exact Circuit.computableInPolyTime_code_comp hin
      (ComputableInPolyTime.const
        (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not _root_.id).code)
      (ih hn hρ)
  | and φ ψ ih₁ ih₂ =>
    intro α enc n ρ hn hρ
    have hin : ComputableInPolyTime (fun a => totalLen L (n a)) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((computableInPolyTime_totalLen L).comp hn)
    exact Circuit.computableInPolyTime_code_comp hin
      (ComputableInPolyTime.const
        (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.and _root_.id).code)
      (Circuit.computableInPolyTime_code_append hin (ih₁ hn hρ) (ih₂ hn hρ))
  | or φ ψ ih₁ ih₂ =>
    intro α enc n ρ hn hρ
    have hin : ComputableInPolyTime (fun a => totalLen L (n a)) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((computableInPolyTime_totalLen L).comp hn)
    exact Circuit.computableInPolyTime_code_comp hin
      (ComputableInPolyTime.const
        (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.or _root_.id).code)
      (Circuit.computableInPolyTime_code_append hin (ih₁ hn hρ) (ih₂ hn hρ))
  | @bAll r' b ψ ih =>
    intro α enc n ρ hn hρ
    have hin : ComputableInPolyTime (fun a => totalLen L (n a)) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((computableInPolyTime_totalLen L).comp hn)
    have hb : ComputableInPolyTime (fun a => b.eval (n a) (fun i => ρ i a)) enc encUnary :=
      b.computableInPolyTime_eval hn hρ
    have htree : ComputableInPolyTime
        (fun a => (heapTreeCircuit false (b.eval (n a) (fun i => ρ i a))).code)
        enc Boolean.encCode :=
      (isLogSpaceUniform_heapTreeCircuit false).isPolyTimeUniform.comp hb
    let kFn (a : α) := b.eval (n a) (fun i => ρ i a)
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary enc kFn))
    have hval := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary enc kFn))
    have hρ' : ∀ i : Fin (r' + 1), ComputableInPolyTime
        (fun q : Σ a, Fin (kFn a) => (Fin.cons q.2.val (fun j => ρ j q.1) : Fin (r' + 1) → ℕ) i)
        (Circuit.encWithFinUnary enc kFn) encUnary := by
      intro i
      by_cases hi : i = 0
      · subst hi
        exact computableInPolyTime_congr_fun hval fun _ => rfl
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
        exact computableInPolyTime_congr_fun ((hρ j).comp hfst) fun _ => rfl
    have hbody : ComputableInPolyTime
        (fun q : Σ a, Fin (kFn a) =>
          (ψ.toCircuit (n q.1) (Fin.cons q.2.val fun j => ρ j q.1)).code)
        (Circuit.encWithFinUnary enc kFn) Boolean.encCode :=
      ih (hn.comp hfst) hρ'
    exact Circuit.computableInPolyTime_code_comp hin htree
      (Circuit.computableInPolyTime_code_pi hin hb hbody)
  | @bEx r' b ψ ih =>
    intro α enc n ρ hn hρ
    have hin : ComputableInPolyTime (fun a => totalLen L (n a)) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((computableInPolyTime_totalLen L).comp hn)
    have hb : ComputableInPolyTime (fun a => b.eval (n a) (fun i => ρ i a)) enc encUnary :=
      b.computableInPolyTime_eval hn hρ
    have htree : ComputableInPolyTime
        (fun a => (heapTreeCircuit true (b.eval (n a) (fun i => ρ i a))).code)
        enc Boolean.encCode :=
      (isLogSpaceUniform_heapTreeCircuit true).isPolyTimeUniform.comp hb
    let kFn (a : α) := b.eval (n a) (fun i => ρ i a)
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary enc kFn))
    have hval := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary enc kFn))
    have hρ' : ∀ i : Fin (r' + 1), ComputableInPolyTime
        (fun q : Σ a, Fin (kFn a) => (Fin.cons q.2.val (fun j => ρ j q.1) : Fin (r' + 1) → ℕ) i)
        (Circuit.encWithFinUnary enc kFn) encUnary := by
      intro i
      by_cases hi : i = 0
      · subst hi
        exact computableInPolyTime_congr_fun hval fun _ => rfl
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
        exact computableInPolyTime_congr_fun ((hρ j).comp hfst) fun _ => rfl
    have hbody : ComputableInPolyTime
        (fun q : Σ a, Fin (kFn a) =>
          (ψ.toCircuit (n q.1) (Fin.cons q.2.val fun j => ρ j q.1)).code)
        (Circuit.encWithFinUnary enc kFn) Boolean.encCode :=
      ih (hn.comp hfst) hρ'
    exact Circuit.computableInPolyTime_code_comp hin htree
      (Circuit.computableInPolyTime_code_pi hin hb hbody)

/-- Every single-string `Σ^B_0`-definable language belongs to polynomial-time uniform `NC¹`. -/
theorem SigmaB0.lang_mem_PUniformNC_one (φ : SigmaB0 [NumTerm.len] 0) :
    ({x : List Bool | φ.eval x.length Fin.elim0
        (fun i => x[i.val]'(by simpa [totalLen, NumTerm.evalClosed, NumTerm.eval] using i.isLt)) =
        true} : Language Bool) ∈ PUniformNC 1 := by
  let C (n : ℕ) : Circuit Boolean.signature n 1 :=
    (φ.toCircuit n Fin.elim0).comp
      (Circuit.wiring Boolean.signature fun i : Fin (totalLen [NumTerm.len] n) =>
        ⟨i.val, by simpa [totalLen, NumTerm.evalClosed, NumTerm.eval] using i.isLt⟩)
  have hU : IsPolyTimeUniform Boolean.encOp C := by
    have hφ : ComputableInPolyTime (fun n => (φ.toCircuit n Fin.elim0).code)
        encUnary Boolean.encCode :=
      computableInPolyTime_congr_fun
        (φ.computableInPolyTime_code_toCircuit (α := ℕ) (enc := encUnary)
          (n := id) (ρ := Fin.elim0) ComputableInPolyTime.id' (fun i => i.elim0))
        fun n => by congr 2; funext i; exact i.elim0
    have htot : ComputableInPolyTime (totalLen [NumTerm.len]) encUnary encUnary :=
      computableInPolyTime_totalLen [NumTerm.len]
    have hw : ComputableInPolyTime
        (fun n => (Circuit.wiring Boolean.signature fun i : Fin (totalLen [NumTerm.len] n) =>
          (⟨i.val, by simpa [totalLen, NumTerm.evalClosed, NumTerm.eval] using i.isLt⟩ :
            Fin n)).code) encUnary Boolean.encCode :=
      Circuit.computableInPolyTime_code_wiring htot
        (Circuit.computableInPolyTime_withFinUnary_val_binary
          (ComputableInPolyTime.id' (encIn :=
            Circuit.encWithFinUnary encUnary (totalLen [NumTerm.len]))))
    exact Circuit.computableInPolyTime_code_comp computableInPolyTime_unaryToNat hφ hw
  obtain ⟨c, hc⟩ := φ.depth_toCircuit_le (B := fun _ => 0) (PolynomiallyBounded.const 0)
  refine ⟨c, C, hU, fun n => ⟨?_, ?_⟩⟩
  · intro x
    funext o
    rw [Subsingleton.elim o 0]
    dsimp only [C]
    rw [Circuit.eval_comp, SigmaB0.eval_toCircuit]
    apply Bool.eq_iff_iff.mpr
    simp only [single, Language.slice, decide_eq_true_eq]
    have hmem : ∀ (l : List Bool) (hl : l.length = n),
        (l ∈ ({x : List Bool | φ.eval x.length Fin.elim0
            (fun i => x[i.val]'(by
              simpa [totalLen, NumTerm.evalClosed, NumTerm.eval] using i.isLt)) = true} :
          Language Bool)) ↔
        φ.eval n Fin.elim0
          (fun i => l[i.val]'(by
            have := i.isLt; simp [totalLen, NumTerm.evalClosed, NumTerm.eval] at this; omega)) =
          true := by
      intro l hl
      subst hl
      rfl
    change φ.eval n Fin.elim0 _ = true ↔
      List.ofFn x ∈ ({x : List Bool | φ.eval x.length Fin.elim0
        (fun i => x[i.val]'(by
          simpa [totalLen, NumTerm.evalClosed, NumTerm.eval] using i.isLt)) = true} :
        Language Bool)
    rw [hmem (List.ofFn x) List.length_ofFn]
    have hx : (Circuit.wiring Boolean.signature fun i : Fin (totalLen [NumTerm.len] n) =>
        (⟨i.val, by simpa [totalLen, NumTerm.evalClosed, NumTerm.eval] using i.isLt⟩ :
          Fin n)).eval Boolean.interpretation x =
        fun i : Fin (totalLen [NumTerm.len] n) =>
          (List.ofFn x)[i.val]'(by
            have h1 := i.isLt
            simp only [totalLen, NumTerm.evalClosed, NumTerm.eval, Nat.add_zero] at h1
            simp only [List.length_ofFn]
            exact h1) := by
      funext i
      simp [Circuit.eval_wiring]
    rw [hx]
  · have hd := Circuit.depth_comp_le (φ.toCircuit n Fin.elim0)
      (Circuit.wiring Boolean.signature fun i : Fin (totalLen [NumTerm.len] n) =>
        ⟨i.val, by simpa [totalLen, NumTerm.evalClosed, NumTerm.eval] using i.isLt⟩)
    simp only [Circuit.depth_wiring, Nat.add_zero] at hd
    have h1 := hc n Fin.elim0 (fun i => i.elim0)
    simp only [pow_one]
    exact hd.trans h1

/-- A `Σ^B_1` formula over string context `L`: `∃ Y (|Y| = bound), matrix(Y, X₁, …, Xₚ)`. -/
structure SigmaB1 (L : List (NumTerm 0)) where
  bound : NumTerm 0
  matrix : SigmaB0 (bound :: L) 0

/-- Semantic truth of a `Σ^B_1` formula in environment `X`. -/
def SigmaB1.Realize {L : List (NumTerm 0)} (φ : SigmaB1 L) (n : ℕ)
    (X : BitString (totalLen L n)) : Prop :=
  ∃ Y : BitString (φ.bound.evalClosed n), φ.matrix.eval n Fin.elim0 (Fin.append Y X) = true

/-- Embed a `Σ^B_0` formula as a `Σ^B_1` formula with empty witness string (`bound = 0`). -/
def SigmaB1.ofSigmaB0 {L : List (NumTerm 0)} (ψ : SigmaB0 L 0) : SigmaB1 L :=
  ⟨NumTerm.const 0, ψ.weakenHead (NumTerm.const 0)⟩

@[simp] theorem SigmaB1.realize_ofSigmaB0 {L : List (NumTerm 0)} (ψ : SigmaB0 L 0) (n : ℕ)
    (X : BitString (totalLen L n)) :
    (SigmaB1.ofSigmaB0 ψ).Realize n X ↔ ψ.eval n Fin.elim0 X = true := by
  constructor
  · rintro ⟨Y, hY⟩
    exact (SigmaB0.eval_weakenHead (NumTerm.const 0) ψ (n := n) Fin.elim0 Y X).symm.trans hY
  · intro h
    refine ⟨Fin.elim0, ?_⟩
    exact (SigmaB0.eval_weakenHead (NumTerm.const 0) ψ (n := n) Fin.elim0 Fin.elim0 X).trans h

/-- Shift a `Σ^B_1` formula's context past a newly prepended string of length `b`.
The existential witness remains at string index `0`, while `b` occupies index `1` and all older
strings shift from `j + 1` to `j + 2`. -/
def SigmaB0.weakenSecond {L : List (NumTerm 0)} (a b : NumTerm 0) :
    ∀ {r : ℕ}, SigmaB0 (a :: L) r → SigmaB0 (a :: b :: L) r
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .eqNum s t => .eqNum s t
  | _, .ltNum s t => .ltNum s t
  | _, .bit idx pos =>
    .bit (if h : idx.val = 0 then ⟨0, Nat.succ_pos _⟩
      else ⟨idx.val + 1, by have := idx.isLt; simp only [List.length_cons] at this ⊢; omega⟩) pos
  | _, .not φ => .not (φ.weakenSecond a b)
  | _, .and φ ψ => .and (φ.weakenSecond a b) (ψ.weakenSecond a b)
  | _, .or φ ψ => .or (φ.weakenSecond a b) (ψ.weakenSecond a b)
  | _, .bAll bound body => .bAll bound (body.weakenSecond a b)
  | _, .bEx bound body => .bEx bound (body.weakenSecond a b)

@[simp] theorem SigmaB0.eval_weakenSecond {L : List (NumTerm 0)} (a b : NumTerm 0) {r n : ℕ}
    (φ : SigmaB0 (a :: L) r) (ρ : Fin r → ℕ)
    (w : BitString (a.evalClosed n)) (u : BitString (b.evalClosed n))
    (X : BitString (totalLen L n)) :
    (φ.weakenSecond a b).eval n ρ (Fin.append w (Fin.append u X)) =
      φ.eval n ρ (Fin.append w X) := by
  induction φ with
  | tt | ff | eqNum _ _ | ltNum _ _ => rfl
  | bit idx pos =>
    simp only [SigmaB0.weakenSecond]
    split_ifs with h0
    · have hidx : idx = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
      subst hidx
      simp only [SigmaB0.eval, strBit_cons_zero]
    · obtain ⟨j, hj⟩ : ∃ j : Fin L.length, idx = j.succ :=
        ⟨⟨idx.val - 1, by have := idx.isLt; simp only [List.length_cons] at this; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      subst hj
      have hidx' : (⟨j.succ.val + 1, by simp⟩ : Fin (a :: b :: L).length) =
          j.succ.succ := Fin.ext (by simp)
      simp only [SigmaB0.eval]
      rw [hidx', strBit_cons_succ, strBit_cons_succ, strBit_cons_succ]
  | not φ ih => exact congrArg (!·) (ih ρ)
  | and φ ψ ih₁ ih₂ => exact congrArg₂ (· && ·) (ih₁ ρ) (ih₂ ρ)
  | or φ ψ ih₁ ih₂ => exact congrArg₂ (· || ·) (ih₁ ρ) (ih₂ ρ)
  | bAll bound body ih =>
    simp only [SigmaB0.weakenSecond, SigmaB0.eval]
    congr 1
    exact propext (forall_congr' fun y => by rw [ih (Fin.cons y.val ρ)])
  | bEx bound body ih =>
    simp only [SigmaB0.weakenSecond, SigmaB0.eval]
    congr 1
    exact propext (exists_congr fun y => by rw [ih (Fin.cons y.val ρ)])

/-- Weaken a `Σ^B_1` formula to a context with an extra head string `b`. -/
def SigmaB1.weakenHead {L : List (NumTerm 0)} (b : NumTerm 0) (φ : SigmaB1 L) :
    SigmaB1 (b :: L) :=
  ⟨φ.bound, φ.matrix.weakenSecond φ.bound b⟩

end Syntax

/-! ### Balanced binary tree evaluation (`MFV`) in uniform `FNC¹` -/

section MFV

/-- Universal two-control-bit binary Boolean gate covering `AND`, `OR`, `NAND`, and `XOR`. -/
def mfvOp (g₀ g₁ l r : Bool) : Bool :=
  match g₀, g₁ with
  | false, false => l && r
  | false, true => l || r
  | true, false => !(l && r)
  | true, true => l ^^ r

/-- Explicit 12-gate, depth-5 De Morgan program computing `mfvOp` on inputs `![g₀, g₁, l, r]`:
gates compute `a = l ∧ r`, `o = l ∨ r`, `¬a`, `¬g₀`, `¬g₁`, `a ∨ g₁`, `(a ∨ g₁) ∧ o`,
`¬g₁ ∨ o`, `¬a ∧ (¬g₁ ∨ o)`, `¬g₀ ∧ ((a ∨ g₁) ∧ o)`, `g₀ ∧ (¬a ∧ (¬g₁ ∨ o))`, and their `∨`. -/
def mfvGateProgram : Program Boolean.signature 4 12 :=
  let p0 : Program Boolean.signature 4 0 := .empty
  let p1 := p0.gate ⟨.and, ![Wire.input 2, Wire.input 3]⟩                       -- 0: a = l ∧ r
  let p2 := p1.gate ⟨.or, ![Wire.input 2, Wire.input 3]⟩                        -- 1: o = l ∨ r
  let p3 := p2.gate ⟨.not, ![Wire.gate ⟨0, by decide⟩]⟩                         -- 2: ¬a
  let p4 := p3.gate ⟨.not, ![Wire.input 0]⟩                                     -- 3: ¬g₀
  let p5 := p4.gate ⟨.not, ![Wire.input 1]⟩                                     -- 4: ¬g₁
  let p6 := p5.gate ⟨.or, ![Wire.gate ⟨0, by decide⟩, Wire.input 1]⟩            -- 5: a ∨ g₁
  let p7 := p6.gate ⟨.and, ![Wire.gate ⟨5, by decide⟩, Wire.gate ⟨1, by decide⟩]⟩ -- 6: b₀
  let p8 := p7.gate ⟨.or, ![Wire.gate ⟨4, by decide⟩, Wire.gate ⟨1, by decide⟩]⟩  -- 7: ¬g₁ ∨ o
  let p9 := p8.gate ⟨.and, ![Wire.gate ⟨2, by decide⟩, Wire.gate ⟨7, by decide⟩]⟩ -- 8: b₁
  let p10 := p9.gate ⟨.and, ![Wire.gate ⟨3, by decide⟩, Wire.gate ⟨6, by decide⟩]⟩ -- 9: c₀
  let p11 := p10.gate ⟨.and, ![Wire.input 0, Wire.gate ⟨8, by decide⟩]⟩         -- 10: c₁
  p11.gate ⟨.or, ![Wire.gate ⟨9, by decide⟩, Wire.gate ⟨10, by decide⟩]⟩        -- 11: c₀ ∨ c₁

/-- Constant-size (12-gate), depth-5 De Morgan circuit for one internal `MFV` node. -/
def mfvGateCircuit : Circuit Boolean.signature 4 1 :=
  ⟨mfvGateProgram, fun _ => Wire.gate ⟨11, by decide⟩⟩

theorem eval_mfvGateCircuit (x : BitString 4) :
    mfvGateCircuit.eval Boolean.interpretation x 0 = mfvOp (x 0) (x 1) (x 2) (x 3) := by
  have h : ∀ g₀ g₁ l r : Bool,
      mfvGateCircuit.eval Boolean.interpretation ![g₀, g₁, l, r] 0 = mfvOp g₀ g₁ l r := by
    decide
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext i; fin_cases i <;> rfl
  conv_lhs => rw [hx]
  exact h (x 0) (x 1) (x 2) (x 3)

theorem depth_mfvGateCircuit_le : mfvGateCircuit.depth ≤ 5 := by decide

theorem size_mfvGateCircuit : mfvGateCircuit.size = 12 := rfl

theorem outputs_mfvGateCircuit :
    mfvGateCircuit.outputs 0 = Wire.gate ⟨11, by decide⟩ := rfl

/-- Wire carrying the value of heap node `c` (`1 ≤ c < 2 * m`) after `k` internal `MFV` blocks
have been appended (when either `c ≥ m` is a leaf or `m - 1 - c < k` is already computed). -/
def mfvChildWire (m k c : ℕ) (hc : c < 2 * m) (hready : m ≤ c ∨ m - 1 - c < k) :
    Wire (m + m + m) (12 * k) :=
  if h : m ≤ c then
    Wire.input ⟨m + m + (c - m), by omega⟩
  else
    Wire.gate ⟨12 * (m - 1 - c) + 11, by
      have hlt : m - 1 - c < k := hready.resolve_left h
      omega⟩

/-- Four-wire feed into block `k` (`v = m - 1 - k`) of the heap-indexed `MFV` program. -/
def mfvBlockFeed (m k : ℕ) (hk : k < m - 1) :
    Fin 4 → Wire (m + m + m) (12 * k) :=
  let v := m - 1 - k
  ![Wire.input ⟨v, by omega⟩,
    Wire.input ⟨m + v, by omega⟩,
    mfvChildWire m k (2 * v) (by omega) (by omega),
    mfvChildWire m k (2 * v + 1) (by omega) (by omega)]

/-- Prefix of the first `k ≤ m - 1` internal `MFV` node blocks. Uses `12 * k` gates so appending
one 12-gate block matches `Nat.mul_succ` definitionally. -/
def mfvProgramAux (m : ℕ) :
    (k : ℕ) → k ≤ m - 1 → Program Boolean.signature (m + m + m) (12 * k)
  | 0, _ => Program.empty
  | k + 1, hk =>
    (mfvProgramAux m k (by omega)).append (mfvBlockFeed m k (by omega)) mfvGateProgram

/-- Full heap-indexed `MFV` evaluation circuit on inputs `(G₀, G₁, I)` of length `m + m + m`,
outputting the full `2 * m`-bit node-value trace `Y`. The final gate holds `false` for `Y[0]`. -/
def mfvCircuit (m : ℕ) : Circuit Boolean.signature (m + m + m) (2 * m) where
  program := (mfvProgramAux m (m - 1) le_rfl).gate ⟨.const false, Fin.elim0⟩
  outputs idx :=
    if h0 : idx.val = 0 then
      Wire.gate (Fin.last (12 * (m - 1)))
    else if h : m ≤ idx.val then
      Wire.input ⟨m + m + (idx.val - m), by omega⟩
    else
      Wire.gate ⟨12 * (m - 1 - idx.val) + 11, by omega⟩

/-- Canonical recursive semantic evaluation of heap node `v` (`0 ≤ v < 2 * m`). -/
def mfvEvalNode (m : ℕ) (x : BitString (m + m + m)) (v : ℕ) : Bool :=
  if h0 : v = 0 then false
  else if h : m ≤ v then
    if hv : v - m < m then x ⟨m + m + (v - m), by omega⟩ else false
  else
    let g₀ := x ⟨v, by omega⟩
    let g₁ := x ⟨m + v, by omega⟩
    mfvOp g₀ g₁ (mfvEvalNode m x (2 * v)) (mfvEvalNode m x (2 * v + 1))
termination_by 2 * m - v
decreasing_by all_goals omega

private theorem trace_mfvProgramAux_block (m : ℕ) (x : BitString (m + m + m)) :
    ∀ (k : ℕ) (hk : k ≤ m - 1) (j : ℕ) (hj : j < k),
      (mfvProgramAux m k hk).trace Boolean.interpretation x
        (Wire.gate ⟨12 * j + 11, by omega⟩) = mfvEvalNode m x (m - 1 - j) := by
  intro k
  induction k with
  | zero => intro _ _ hj; omega
  | succ k ih =>
    intro hk j hj
    by_cases hjk : j < k
    · have hcast : (Wire.gate ⟨12 * j + 11, by omega⟩ : Wire (m + m + m) (12 * (k + 1))) =
          (Wire.gate ⟨12 * j + 11, by omega⟩ : Wire (m + m + m) (12 * k)).castAdd 12 := rfl
      rw [mfvProgramAux, hcast, Program.trace_append_castAdd]
      exact ih (by omega) j hjk
    · have hj_eq : j = k := by omega
      subst hj_eq
      have happ : (Wire.gate ⟨12 * j + 11, by omega⟩ : Wire (m + m + m) (12 * (j + 1))) =
          Program.appendedWire (mfvBlockFeed m j (by omega)) (Wire.gate ⟨11, by decide⟩) := rfl
      rw [mfvProgramAux, happ, Program.trace_append_appendedWire]
      change mfvGateCircuit.eval Boolean.interpretation
        (fun i => (mfvProgramAux m j (by omega)).trace Boolean.interpretation x
          (mfvBlockFeed m j (by omega) i)) 0 = mfvEvalNode m x (m - 1 - j)
      rw [eval_mfvGateCircuit]
      set v := m - 1 - j
      have hv1 : 1 ≤ v := by omega
      have hvm : v < m := by omega
      have hchild : ∀ (c : ℕ) (hc : c < 2 * m) (hready : m ≤ c ∨ m - 1 - c < j),
          (mfvProgramAux m j (by omega)).trace Boolean.interpretation x
            (mfvChildWire m j c hc hready) = mfvEvalNode m x c := by
        intro c hc hready
        unfold mfvChildWire
        split_ifs with hmc
        · rw [Program.trace_input]
          unfold mfvEvalNode
          rw [dite_eq_right (by omega), dite_eq_left hmc, dite_eq_left (by omega)]
        · have hlt : m - 1 - c < j := hready.resolve_left hmc
          have hrec := ih (by omega) (m - 1 - c) hlt
          simpa only [show m - 1 - (m - 1 - c) = c by omega] using hrec
      have h2 := hchild (2 * v) (by omega) (by omega)
      have h3 := hchild (2 * v + 1) (by omega) (by omega)
      conv_rhs => unfold mfvEvalNode
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      simp only [mfvBlockFeed, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Program.trace_input]
      exact congrArg₂ (mfvOp (x ⟨v, by omega⟩) (x ⟨m + v, by omega⟩)) h2 h3

/-- Exact evaluation theorem for `mfvCircuit m`. -/
theorem eval_mfvCircuit (m : ℕ) (x : BitString (m + m + m)) (idx : Fin (2 * m)) :
    (mfvCircuit m).eval Boolean.interpretation x idx = mfvEvalNode m x idx.val := by
  change ((mfvProgramAux m (m - 1) le_rfl).gate ⟨.const false, Fin.elim0⟩).trace
    Boolean.interpretation x ((mfvCircuit m).outputs idx) = mfvEvalNode m x idx.val
  dsimp only [mfvCircuit]
  split_ifs with h0 hge
  · change ((mfvProgramAux m (m - 1) le_rfl).gate ⟨.const false, Fin.elim0⟩).eval
      Boolean.interpretation x (Fin.last (12 * (m - 1))) = mfvEvalNode m x idx.val
    rw [Program.eval_gate_last]
    unfold mfvEvalNode
    rw [dite_eq_left h0]
    rfl
  · rw [Program.trace_input]
    unfold mfvEvalNode
    rw [dite_eq_right h0, dite_eq_left hge, dite_eq_left (by omega)]
  · have hcs : (Wire.gate ⟨12 * (m - 1 - idx.val) + 11, by omega⟩ :
        Wire (m + m + m) (12 * (m - 1) + 1)) =
        (Wire.gate ⟨12 * (m - 1 - idx.val) + 11, by omega⟩ :
          Wire (m + m + m) (12 * (m - 1))).castSucc := rfl
    rw [hcs, Program.trace_gate_castSucc]
    have hblk := trace_mfvProgramAux_block m x (m - 1) le_rfl (m - 1 - idx.val) (by omega)
    simpa only [show m - 1 - (m - 1 - idx.val) = idx.val by omega] using hblk

/-- Wire-depth bound for each internal heap node in `mfvProgramAux`: if `m ≤ v * 2 ^ d`, the wire
computing node `v` has depth at most `5 * d`. -/
private theorem wireDepths_mfvProgramAux_block (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m - 1) (d : ℕ) (j : ℕ) (hj : j < k),
      m ≤ (m - 1 - j) * 2 ^ d →
      (mfvProgramAux m k hk).wireDepths
        (Wire.gate ⟨12 * j + 11, by omega⟩) ≤ 5 * d := by
  intro k
  induction k with
  | zero => intro _ _ _ hj; omega
  | succ k ih =>
    intro hk d j hj hpow
    by_cases hjk : j < k
    · have hcast : (Wire.gate ⟨12 * j + 11, by omega⟩ : Wire (m + m + m) (12 * (k + 1))) =
          (Wire.gate ⟨12 * j + 11, by omega⟩ : Wire (m + m + m) (12 * k)).castAdd 12 := rfl
      rw [mfvProgramAux, hcast, Program.wireDepths_append_castAdd]
      exact ih (by omega) d j hjk hpow
    · have hj_eq : j = k := by omega
      subst hj_eq
      set v := m - 1 - j
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0
        simp at hpow
        omega
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have happ : (Wire.gate ⟨12 * j + 11, by omega⟩ : Wire (m + m + m) (12 * (j + 1))) =
          Program.appendedWire (mfvBlockFeed m j (by omega)) (Wire.gate ⟨11, by decide⟩) := rfl
      rw [mfvProgramAux, happ]
      have hfeed : ∀ i : Fin 4,
          (mfvProgramAux m j (by omega)).wireDepths (mfvBlockFeed m j (by omega) i) ≤ 5 * d' := by
        intro i
        fin_cases i
        · simp [mfvBlockFeed]
        · simp [mfvBlockFeed]
        · change (mfvProgramAux m j (by omega)).wireDepths
            (mfvChildWire m j (2 * v) (by omega) (by omega)) ≤ 5 * d'
          unfold mfvChildWire
          split_ifs with hmc
          · simp
          · have hlt : m - 1 - 2 * v < j := by omega
            refine ih (by omega) d' (m - 1 - 2 * v) hlt ?_
            rw [show m - 1 - (m - 1 - 2 * v) = 2 * v by omega]
            calc m ≤ v * 2 ^ (d' + 1) := hpow
              _ = 2 * v * 2 ^ d' := by ring
        · change (mfvProgramAux m j (by omega)).wireDepths
            (mfvChildWire m j (2 * v + 1) (by omega) (by omega)) ≤ 5 * d'
          unfold mfvChildWire
          split_ifs with hmc
          · simp
          · have hlt : m - 1 - (2 * v + 1) < j := by omega
            refine ih (by omega) d' (m - 1 - (2 * v + 1)) hlt ?_
            rw [show m - 1 - (m - 1 - (2 * v + 1)) = 2 * v + 1 by omega]
            calc m ≤ v * 2 ^ (d' + 1) := hpow
              _ = 2 * v * 2 ^ d' := by ring
              _ ≤ (2 * v + 1) * 2 ^ d' := Nat.mul_le_mul_right _ (by omega)
      have hstep := Program.wireDepths_append_appendedWire_le
        (mfvProgramAux m j (by omega)) (mfvBlockFeed m j (by omega)) hfeed
        mfvGateProgram (Wire.gate ⟨11, by decide⟩)
      have hg : mfvGateProgram.wireDepths (Wire.gate ⟨11, by decide⟩) ≤ 5 := by decide
      omega

/-- Logarithmic depth bound for `mfvCircuit m`: depth is at most `5 * Nat.clog 2 m + 1`. -/
theorem depth_mfvCircuit_le (m : ℕ) : (mfvCircuit m).depth ≤ 5 * Nat.clog 2 m + 1 := by
  rw [Circuit.depth_le_iff]
  intro idx
  simp only [Circuit.outputDepths, Function.comp_apply]
  dsimp only [mfvCircuit]
  split_ifs with h0 hge
  · rw [Program.wireDepths_gateWire, Program.depths_gate_last]
    simp [Line.depth]
  · simp
  · have hcs : (Wire.gate ⟨12 * (m - 1 - idx.val) + 11, by omega⟩ :
        Wire (m + m + m) (12 * (m - 1) + 1)) =
        (Wire.gate ⟨12 * (m - 1 - idx.val) + 11, by omega⟩ :
          Wire (m + m + m) (12 * (m - 1))).castSucc := rfl
    rw [hcs, Program.wireDepths_gate_castSucc]
    refine (wireDepths_mfvProgramAux_block m (m - 1) le_rfl (Nat.clog 2 m)
      (m - 1 - idx.val) (by omega) ?_).trans (by omega)
    rw [show m - 1 - (m - 1 - idx.val) = idx.val by omega]
    calc m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog one_lt_two m
      _ = 1 * 2 ^ Nat.clog 2 m := (Nat.one_mul _).symm
      _ ≤ idx.val * 2 ^ Nat.clog 2 m := Nat.mul_le_mul_right _ (by omega)

/-- Raw wire-number map for block `k` of `mfvProgramAux m`. -/
private def mfvStepWireCode (m k i : ℕ) : ℕ :=
  let v := m - 1 - k
  if i = 0 then v
  else if i = 1 then m + v
  else if i = 2 then
    if m ≤ 2 * v then m + m + (2 * v - m)
    else m + m + m + (12 * (m - 1 - 2 * v) + 11)
  else if i = 3 then
    if m ≤ 2 * v + 1 then m + m + (2 * v + 1 - m)
    else m + m + m + (12 * (m - 1 - (2 * v + 1)) + 11)
  else m + m + m + (12 * k) + (i - 4)

private theorem mfvStepWireCode_eq (m k : ℕ) (hk : k < m - 1) (i : ℕ) :
    Program.appendWireCode (m + m + m) 4 (12 * k)
      (mfvBlockFeed m k hk) i = mfvStepWireCode m k i := by
  unfold Program.appendWireCode mfvStepWireCode
  by_cases h0 : i = 0
  · subst h0; simp [mfvBlockFeed, Wire.toNat]
  · by_cases h1 : i = 1
    · subst h1; simp [mfvBlockFeed, Wire.toNat]
    · by_cases h2 : i = 2
      · subst h2
        simp only [show (2 : ℕ) < 4 by decide, ↓reduceDIte, show (2 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, mfvBlockFeed, mfvChildWire]
        split_ifs <;> simp [Wire.toNat]
      · by_cases h3 : i = 3
        · subst h3
          simp only [show (3 : ℕ) < 4 by decide, ↓reduceDIte, show (3 : ℕ) ≠ 0 by decide,
            show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
            mfvBlockFeed, mfvChildWire]
          split_ifs <;> simp [Wire.toNat]
        · have hge : ¬ i < 4 := by omega
          simp [hge, h0, h1, h2, h3]

private theorem code_mfvProgramAux (m k : ℕ) (hk : k ≤ m - 1) :
    (mfvProgramAux m k hk).code =
      (List.range k).flatMap (fun j =>
        mfvGateProgram.code.map fun g => (g.1, g.2.map (mfvStepWireCode m j))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mfvProgramAux, Program.code_append, ih (by omega), List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    congr 1
    refine List.map_congr_left fun g _ => ?_
    congr 1
    refine List.map_congr_left fun w _ => mfvStepWireCode_eq m k (by omega) w

/-- Polynomial-time uniformity of `mfvCircuit m` in unary `m`. -/
theorem computableInPolyTime_code_mfvCircuit :
    ComputableInPolyTime (fun m => (mfvCircuit m).code) encUnary Boolean.encCode := by
  have hm_u : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have hk_u : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  have hstepWire : ∀ i : ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => mfvStepWireCode p.1 p.2 i)
        (encPair encUnary encUnary) encNat := by
    intro i
    have hv := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' hm_u (ComputableInPolyTime.const 1)) hk_u
    have h2v := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hv
    have h2v1 := ComputableInPolyTime.unary_add' h2v (ComputableInPolyTime.const 1)
    have h3m := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hm_u hm_u) hm_u
    have hwire_u : ComputableInPolyTime (fun p : ℕ × ℕ => mfvStepWireCode p.1 p.2 i)
        (encPair encUnary encUnary) encUnary := by
      unfold mfvStepWireCode
      by_cases h0 : i = 0
      · subst h0; simpa only [↓reduceIte] using hv
      · by_cases h1 : i = 1
        · subst h1
          simpa only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] using
            ComputableInPolyTime.unary_add' hm_u hv
        · by_cases h2 : i = 2
          · subst h2
            have hcond := ComputableInPolyTime.unary_le' hm_u h2v
            have ht := ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_add' hm_u hm_u)
              (ComputableInPolyTime.unary_sub' h2v hm_u)
            have he := ComputableInPolyTime.unary_add' h3m
              (ComputableInPolyTime.unary_add'
                (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 12)
                  (ComputableInPolyTime.unary_sub'
                    (ComputableInPolyTime.unary_sub' hm_u (ComputableInPolyTime.const 1)) h2v))
                (ComputableInPolyTime.const 11))
            exact computableInPolyTime_congr_fun (hcond.ite ht he) fun p => by
              simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
                decide_eq_true_eq]
          · by_cases h3 : i = 3
            · subst h3
              have hcond := ComputableInPolyTime.unary_le' hm_u h2v1
              have ht := ComputableInPolyTime.unary_add'
                (ComputableInPolyTime.unary_add' hm_u hm_u)
                (ComputableInPolyTime.unary_sub' h2v1 hm_u)
              have he := ComputableInPolyTime.unary_add' h3m
                (ComputableInPolyTime.unary_add'
                  (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 12)
                    (ComputableInPolyTime.unary_sub'
                      (ComputableInPolyTime.unary_sub' hm_u (ComputableInPolyTime.const 1))
                      h2v1))
                  (ComputableInPolyTime.const 11))
              exact computableInPolyTime_congr_fun (hcond.ite ht he) fun p => by
                simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
                  show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, decide_eq_true_eq]
            · simp only [h0, h1, h2, h3, ↓reduceIte]
              exact ComputableInPolyTime.unary_add'
                (ComputableInPolyTime.unary_add' h3m
                  (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 12) hk_u))
                (ComputableInPolyTime.const (i - 4))
    exact ComputableInPolyTime.unary_to_binary.comp hwire_u
  have hblock : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        mfvGateProgram.code.map fun g => (g.1, g.2.map (mfvStepWireCode p.1 p.2)))
      (encPair encUnary encUnary) (encList Boolean.encGate) :=
    ComputableInPolyTime.mapConst mfvGateProgram.code fun g _ =>
      (ComputableInPolyTime.const (encOut := Boolean.encOp) g.1).prod
        (ComputableInPolyTime.mapConst g.2 fun w _ => hstepWire w)
  have hgates : ComputableInPolyTime
      (fun m : ℕ =>
        ((List.range (m - 1)).flatMap fun k =>
          mfvGateProgram.code.map fun g => (g.1, g.2.map (mfvStepWireCode m k))) ++
        [(.const false, ([] : List ℕ))])
      encUnary (encList Boolean.encGate) :=
    (ComputableInPolyTime.listAppend Boolean.encGate).comp
      ((ComputableInPolyTime.flatMapWith hblock ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp
          (ComputableInPolyTime.unary_sub' ComputableInPolyTime.id'
            (ComputableInPolyTime.const 1)))).prod
        (ComputableInPolyTime.const (encOut := encList Boolean.encGate) [(.const false, [])]))
  have houtElem : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        if p.2 = 0 then p.1 + p.1 + p.1 + 12 * (p.1 - 1)
        else if p.1 ≤ p.2 then p.1 + p.1 + (p.2 - p.1)
        else p.1 + p.1 + p.1 + (12 * (p.1 - 1 - p.2) + 11))
      (encPair encUnary encUnary) encNat := by
    have h3m := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hm_u hm_u) hm_u
    have hcond0 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0))
        (encPair encUnary encUnary) encBool :=
      computableInPolyTime_congr_fun
        (ComputableInPolyTime.unary_beq hk_u (ComputableInPolyTime.const 0)) fun p => by
          by_cases h : p.2 = 0 <;> simp [h]
    have hcond1 := ComputableInPolyTime.unary_le' hm_u hk_u
    have hzero := ComputableInPolyTime.unary_add' h3m
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 12)
        (ComputableInPolyTime.unary_sub' hm_u (ComputableInPolyTime.const 1)))
    have hleaf := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hm_u hm_u)
      (ComputableInPolyTime.unary_sub' hk_u hm_u)
    have hint := ComputableInPolyTime.unary_add' h3m
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 12)
          (ComputableInPolyTime.unary_sub'
            (ComputableInPolyTime.unary_sub' hm_u (ComputableInPolyTime.const 1)) hk_u))
        (ComputableInPolyTime.const 11))
    exact ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_congr_fun (hcond0.ite hzero (hcond1.ite hleaf hint)) fun p => by
        by_cases h0 : p.2 = 0 <;> by_cases h1 : p.1 ≤ p.2 <;> simp [h0, h1])
  have houts : ComputableInPolyTime
      (fun m : ℕ => (List.range (2 * m)).map fun idx =>
        if idx = 0 then m + m + m + 12 * (m - 1)
        else if m ≤ idx then m + m + (idx - m)
        else m + m + m + (12 * (m - 1 - idx) + 11))
      encUnary (encList encNat) :=
    ComputableInPolyTime.mapWith houtElem ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          ComputableInPolyTime.id'))
  refine computableInPolyTime_congr_fun (hgates.prod houts) fun m => ?_
  apply Prod.ext
  · change ((mfvProgramAux m (m - 1) le_rfl).gate ⟨.const false, Fin.elim0⟩).code = _
    rw [Program.code_gate, code_mfvProgramAux m (m - 1) le_rfl]
    rfl
  · refine List.ext_getElem (by simp [Circuit.code]) fun i h₁ h₂ => ?_
    simp only [Circuit.code, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    dsimp only [mfvCircuit]
    split_ifs <;> simp [Wire.toNat]

/-- `Σ^B_0` encoding of the four-gate operation `mfvOp g₀ g₁ l r`. -/
def mfvOpSigmaB0 {L : List (NumTerm 0)} {r : ℕ}
    (g₀ g₁ l rF : SigmaB0 L r) : SigmaB0 L r :=
  .or
    (.and (.not g₀) (.and (.or (.and l rF) g₁) (.or l rF)))
    (.and g₀ (.and (.not (.and l rF)) (.or (.not g₁) (.or l rF))))

@[simp] theorem eval_mfvOpSigmaB0 {L : List (NumTerm 0)} {r n : ℕ}
    (g₀ g₁ l rF : SigmaB0 L r) (ρ : Fin r → ℕ) (X : BitString (totalLen L n)) :
    (mfvOpSigmaB0 g₀ g₁ l rF).eval n ρ X =
      mfvOp (g₀.eval n ρ X) (g₁.eval n ρ X) (l.eval n ρ X) (rF.eval n ρ X) := by
  simp only [mfvOpSigmaB0, SigmaB0.eval]
  cases g₀.eval n ρ X <;> cases g₁.eval n ρ X <;>
    cases l.eval n ρ X <;> cases rF.eval n ρ X <;> rfl

/-- The `MFV` axiom formula in `Σ^B_1`: asserts the existence of the `2 * m`-bit balanced tree
evaluation trace `Y` for `Σ^B_0`-defined gate selectors `g₀, g₁` and leaf inputs `inp`. -/
def mfvSigmaB1 {L : List (NumTerm 0)} (mTerm : NumTerm 0)
    (g₀ g₁ inp : SigmaB0 L 1) : SigmaB1 L where
  bound := NumTerm.mul (NumTerm.const 2) mTerm
  matrix :=
    let bY := NumTerm.mul (NumTerm.const 2) mTerm
    let mLift := NumTerm.ofClosed (r := 1) mTerm
    let yAt (t : NumTerm 1) : SigmaB0 (bY :: L) 1 := SigmaB0.bit ⟨0, Nat.succ_pos _⟩ t
    let zeroRule : SigmaB0 (bY :: L) 0 :=
      SigmaB0.not (SigmaB0.bit ⟨0, Nat.succ_pos _⟩ (NumTerm.const 0))
    let leafRule : SigmaB0 (bY :: L) 0 :=
      SigmaB0.bAll mTerm
        ((yAt (NumTerm.add mLift (NumTerm.var 0))).iff (inp.weakenHead bY))
    let intRule : SigmaB0 (bY :: L) 0 :=
      SigmaB0.bAll mTerm
        (SigmaB0.imp (SigmaB0.ltNum (NumTerm.const 0) (NumTerm.var 0))
          ((yAt (NumTerm.var 0)).iff
            (mfvOpSigmaB0 (g₀.weakenHead bY) (g₁.weakenHead bY)
              (yAt (NumTerm.mul (NumTerm.const 2) (NumTerm.var 0)))
              (yAt (NumTerm.add (NumTerm.mul (NumTerm.const 2) (NumTerm.var 0))
                (NumTerm.const 1))))))
    .and zeroRule (.and leafRule intRule)

/-- Semantic correctness of `mfvCircuit` against the `Σ^B_0` specification `mfvSigmaB1`. -/
theorem eval_mfvSigmaB1_matrix {L : List (NumTerm 0)} (mTerm : NumTerm 0)
    (g₀ g₁ inp : SigmaB0 L 1) (n : ℕ) (X : BitString (totalLen L n)) :
    let m := mTerm.evalClosed n
    let g₀v : BitString m := fun i => g₀.eval n ![i.val] X
    let g₁v : BitString m := fun i => g₁.eval n ![i.val] X
    let inpv : BitString m := fun i => inp.eval n ![i.val] X
    let inp3 : BitString (m + m + m) := Fin.append (Fin.append g₀v g₁v) inpv
    let Y : BitString ((NumTerm.mul (NumTerm.const 2) mTerm).evalClosed n) :=
      fun idx => (mfvCircuit m).eval Boolean.interpretation inp3 idx
    (mfvSigmaB1 mTerm g₀ g₁ inp).matrix.eval n Fin.elim0 (Fin.append Y X) = true := by
  intro m g₀v g₁v inpv inp3 Y
  have hY : ∀ (k : ℕ) (hk : k < ((NumTerm.const 2).mul mTerm).evalClosed n),
      Y ⟨k, hk⟩ = mfvEvalNode m inp3 k :=
    fun k hk => eval_mfvCircuit m inp3 ⟨k, hk⟩
  have hinp0 : ∀ (v : ℕ) (hv : v < m), inp3 ⟨v, by omega⟩ = g₀.eval n ![v] X := fun v hv => by
    have hidx : (⟨v, by omega⟩ : Fin (m + m + m)) =
        Fin.castAdd m (Fin.castAdd m ⟨v, hv⟩) := Fin.ext rfl
    rw [hidx]; dsimp only [inp3, g₀v]; rw [Fin.append_left, Fin.append_left]
  have hinp1 : ∀ (v : ℕ) (hv : v < m), inp3 ⟨m + v, by omega⟩ = g₁.eval n ![v] X := fun v hv => by
    have hidx : (⟨m + v, by omega⟩ : Fin (m + m + m)) =
        Fin.castAdd m (Fin.natAdd m ⟨v, hv⟩) := Fin.ext rfl
    rw [hidx]; dsimp only [inp3, g₁v]; rw [Fin.append_left, Fin.append_right]
  have hinp2 : ∀ (j : ℕ) (hj : j < m), inp3 ⟨m + m + j, by omega⟩ = inp.eval n ![j] X :=
    fun j hj => by
      have hidx : (⟨m + m + j, by omega⟩ : Fin (m + m + m)) =
          Fin.natAdd (m + m) ⟨j, hj⟩ := Fin.ext rfl
      rw [hidx]; dsimp only [inp3, inpv]; rw [Fin.append_right]
  simp only [mfvSigmaB1, SigmaB0.eval, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    NumTerm.eval]
  refine ⟨?_, ?_, ?_⟩
  · rw [strBit_cons_zero]
    split_ifs with h0
    · rw [hY 0 h0]
      unfold mfvEvalNode
      simp
    · rfl
  · intro j
    simp only [SigmaB0.eval_iff, SigmaB0.eval, SigmaB0.eval_weakenHead, NumTerm.eval,
      NumTerm.eval_ofClosed, Fin.cons_zero]
    have hjm : j.val < m := j.isLt
    have hlt : mTerm.evalClosed n + j.val < (NumTerm.mul (NumTerm.const 2) mTerm).evalClosed n := by
      change m + j.val < 2 * m; omega
    rw [strBit_cons_zero, dite_eq_left hlt, hY (mTerm.evalClosed n + j.val) hlt]
    change (mfvEvalNode m inp3 (m + j.val) == inp.eval n (Fin.cons j.val Fin.elim0) X) = true
    unfold mfvEvalNode
    rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
    have hsub : m + j.val - m = j.val := by omega
    have hcons : Fin.cons j.val Fin.elim0 = ![j.val] := by
      funext i; fin_cases i; rfl
    rw [hcons, show (⟨m + m + (m + j.val - m), by omega⟩ : Fin (m + m + m)) =
        ⟨m + m + j.val, by omega⟩ from Fin.ext (by simp [hsub]), hinp2 j.val hjm, beq_self_eq_true]
  · intro v
    simp only [SigmaB0.eval_imp, SigmaB0.eval_iff, eval_mfvOpSigmaB0, SigmaB0.eval,
      SigmaB0.eval_weakenHead, Bool.or_eq_true, Bool.not_eq_true', NumTerm.eval, Fin.cons_zero]
    by_cases hv0 : 0 < v.val
    · refine Or.inr ?_
      have hvm : v.val < m := v.isLt
      have hv_lt : v.val < (NumTerm.mul (NumTerm.const 2) mTerm).evalClosed n := by
        change v.val < 2 * m; omega
      have h2v_lt : 2 * v.val < (NumTerm.mul (NumTerm.const 2) mTerm).evalClosed n := by
        change 2 * v.val < 2 * m; omega
      have h2v1_lt : 2 * v.val + 1 < (NumTerm.mul (NumTerm.const 2) mTerm).evalClosed n := by
        change 2 * v.val + 1 < 2 * m; omega
      rw [strBit_cons_zero, dite_eq_left hv_lt, strBit_cons_zero, dite_eq_left h2v_lt,
        strBit_cons_zero, dite_eq_left h2v1_lt, hY v.val hv_lt, hY (2 * v.val) h2v_lt,
        hY (2 * v.val + 1) h2v1_lt]
      have hcons : Fin.cons v.val Fin.elim0 = ![v.val] := by
        funext i; fin_cases i; rfl
      rw [hcons]
      have hstep : mfvEvalNode m inp3 v.val =
          mfvOp (g₀.eval n ![v.val] X) (g₁.eval n ![v.val] X)
            (mfvEvalNode m inp3 (2 * v.val)) (mfvEvalNode m inp3 (2 * v.val + 1)) := by
        conv_lhs => unfold mfvEvalNode
        rw [dite_eq_right (by omega), dite_eq_right (by omega), hinp0 v.val hvm, hinp1 v.val hvm]
      rw [hstep, beq_self_eq_true]
    · exact Or.inl (by simp [hv0])

end MFV

/-! ### Bounded arithmetic Gentzen sequent calculus (`V⁰`, `VNC¹`, `D¹₂`) -/

section SequentCalculus

/-- The `V⁰` `Σ^B_0`-Comprehension axiom formula: `∃ Y (|Y| = b), ∀ i < b, Y(i) ↔ ψ(i, X)`. -/
def compSigmaB1 {L : List (NumTerm 0)} (b : NumTerm 0) (ψ : SigmaB0 L 1) : SigmaB1 L where
  bound := b
  matrix :=
    SigmaB0.bAll b
      ((SigmaB0.bit ⟨0, by simp⟩ (NumTerm.var 0)).iff (ψ.weakenHead b))

/-- Unary counter bitstring `1^t 0^(m - t)` of length `m`. -/
def unaryCounter (m t : ℕ) : BitString m :=
  fun i => decide (i.val < t)

/-- `Σ^B_0` predicate asserting that string `0` (of length `uLen`) is a valid unary counter strictly
below `uLen` (i.e. `U = 1^t 0^(uLen - t)` with `t < uLen`, meaning monotone and last bit `0`). -/
def isValidStepCounter {L : List (NumTerm 0)} (uLen : NumTerm 0) : SigmaB0 (uLen :: L) 0 :=
  let u0 : Fin (uLen :: L).length := ⟨0, by simp⟩
  let monotone : SigmaB0 (uLen :: L) 0 :=
    SigmaB0.bAll uLen
      (SigmaB0.bAll (NumTerm.var 0)
        (SigmaB0.imp (SigmaB0.bit u0 (NumTerm.var 1)) (SigmaB0.bit u0 (NumTerm.var 0))))
  let notFull : SigmaB0 (uLen :: L) 0 :=
    SigmaB0.imp (SigmaB0.ltNum (NumTerm.const 0) uLen)
      (SigmaB0.not (SigmaB0.bit u0 (NumTerm.sub uLen (NumTerm.const 1))))
  .and monotone notFull

theorem eval_isValidStepCounter_unaryCounter {L : List (NumTerm 0)} (uLen : NumTerm 0)
    (n t : ℕ) (ht : t < uLen.evalClosed n) (X : BitString (totalLen L n)) :
    (isValidStepCounter (L := L) uLen).eval n Fin.elim0
      (Fin.append (unaryCounter (uLen.evalClosed n) t) X) = true := by
  simp only [isValidStepCounter, SigmaB0.eval, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun i => ?_, ?_⟩
  · intro j
    have hi : i.val < uLen.evalClosed n := i.isLt
    have hj : j.val < uLen.evalClosed n := lt_trans j.isLt hi
    have h1 : (Fin.cons j.val (Fin.cons i.val (Fin.elim0 : Fin 0 → ℕ)) : Fin 2 → ℕ) 1 =
        i.val := rfl
    simp only [SigmaB0.eval_imp, SigmaB0.eval, Bool.or_eq_true, Bool.not_eq_true',
      NumTerm.eval, Fin.cons_zero, h1, strBit_cons_zero, hi, hj, ↓reduceDIte,
      unaryCounter, decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases h : i.val < t
    · exact Or.inr (lt_trans j.isLt h)
    · exact Or.inl h
  · simp only [SigmaB0.eval_imp, SigmaB0.eval, Bool.or_eq_true, Bool.not_eq_true',
      NumTerm.eval]
    have hpos : 0 < uLen.evalClosed n := Nat.lt_of_le_of_lt (Nat.zero_le t) ht
    refine Or.inr ?_
    have hsub : uLen.evalClosed n - 1 < uLen.evalClosed n := by omega
    rw [strBit_cons_zero]
    change (if h : uLen.evalClosed n - 1 < uLen.evalClosed n then
      unaryCounter (uLen.evalClosed n) t ⟨uLen.evalClosed n - 1, h⟩ else false) = false
    rw [dite_eq_left hsub]
    simp only [unaryCounter, decide_eq_false_iff_not]
    omega

/-- Substitute the all-zero counter `U = 0^uLen` into string index `1` of
`Φ : SigmaB0 (s :: uLen :: L) r`. -/
def substCounterFalse {L : List (NumTerm 0)} (s uLen : NumTerm 0) :
    ∀ {r : ℕ}, SigmaB0 (s :: uLen :: L) r → SigmaB0 (s :: L) r
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .eqNum a b => .eqNum a b
  | _, .ltNum a b => .ltNum a b
  | _, .bit idx pos =>
    if h0 : idx.val = 0 then .bit ⟨0, Nat.succ_pos _⟩ pos
    else if h1 : idx.val = 1 then .ff
    else .bit ⟨idx.val - 1, by have := idx.isLt; simp at this ⊢; omega⟩ pos
  | _, .not φ => .not (substCounterFalse s uLen φ)
  | _, .and φ ψ => .and (substCounterFalse s uLen φ) (substCounterFalse s uLen ψ)
  | _, .or φ ψ => .or (substCounterFalse s uLen φ) (substCounterFalse s uLen ψ)
  | _, .bAll b ψ => .bAll b (substCounterFalse s uLen ψ)
  | _, .bEx b ψ => .bEx b (substCounterFalse s uLen ψ)

/-- Substitute the all-one counter `U = 1^uLen` into string index `1` of
`Φ : SigmaB0 (s :: uLen :: L) r`. -/
def substCounterTrue {L : List (NumTerm 0)} (s uLen : NumTerm 0) :
    ∀ {r : ℕ}, SigmaB0 (s :: uLen :: L) r → SigmaB0 (s :: L) r
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .eqNum a b => .eqNum a b
  | _, .ltNum a b => .ltNum a b
  | _, .bit idx pos =>
    if h0 : idx.val = 0 then .bit ⟨0, Nat.succ_pos _⟩ pos
    else if h1 : idx.val = 1 then .ltNum pos (NumTerm.ofClosed uLen)
    else .bit ⟨idx.val - 1, by have := idx.isLt; simp at this ⊢; omega⟩ pos
  | _, .not φ => .not (substCounterTrue s uLen φ)
  | _, .and φ ψ => .and (substCounterTrue s uLen φ) (substCounterTrue s uLen ψ)
  | _, .or φ ψ => .or (substCounterTrue s uLen φ) (substCounterTrue s uLen ψ)
  | _, .bAll b ψ => .bAll b (substCounterTrue s uLen ψ)
  | _, .bEx b ψ => .bEx b (substCounterTrue s uLen ψ)

/-- Shift unary counter `U` at string index `1` to its unary successor `1 :: U` (prepending `true`
and shifting bit `pos > 0` to `U(pos - 1)` within `uLen`). -/
def shiftCounter {L : List (NumTerm 0)} (s uLen : NumTerm 0) :
    ∀ {r : ℕ}, SigmaB0 (s :: uLen :: L) r → SigmaB0 (s :: uLen :: L) r
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .eqNum a b => .eqNum a b
  | _, .ltNum a b => .ltNum a b
  | _, .bit idx pos =>
    if idx.val = 1 then
      let uClosed := NumTerm.ofClosed uLen
      .and (.ltNum pos uClosed)
        (.or (.eqNum pos (.const 0)) (.bit idx (.sub pos (.const 1))))
    else .bit idx pos
  | _, .not φ => .not (shiftCounter s uLen φ)
  | _, .and φ ψ => .and (shiftCounter s uLen φ) (shiftCounter s uLen ψ)
  | _, .or φ ψ => .or (shiftCounter s uLen φ) (shiftCounter s uLen ψ)
  | _, .bAll b ψ => .bAll b (shiftCounter s uLen ψ)
  | _, .bEx b ψ => .bEx b (shiftCounter s uLen ψ)

theorem eval_substCounterFalse {L : List (NumTerm 0)} (s uLen : NumTerm 0) {r n : ℕ}
    (Φ : SigmaB0 (s :: uLen :: L) r) (ρ : Fin r → ℕ)
    (S : BitString (s.evalClosed n)) (X : BitString (totalLen L n)) :
    (substCounterFalse s uLen Φ).eval n ρ (Fin.append S X) =
      Φ.eval n ρ (Fin.append S (Fin.append (unaryCounter (uLen.evalClosed n) 0) X)) := by
  induction Φ with
  | tt | ff | eqNum _ _ | ltNum _ _ => rfl
  | bit idx pos =>
    simp only [substCounterFalse]
    split_ifs with h0 h1
    · have hidx : idx = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
      subst hidx
      simp only [SigmaB0.eval, strBit_cons_zero]
    · have hidx : idx = (⟨0, Nat.succ_pos _⟩ : Fin (uLen :: L).length).succ := Fin.ext h1
      subst hidx
      simp only [SigmaB0.eval, strBit_cons_succ, strBit_cons_zero]
      split_ifs <;> simp [unaryCounter]
    · obtain ⟨j, hj⟩ : ∃ j : Fin L.length, idx = j.succ.succ :=
        ⟨⟨idx.val - 2, by have := idx.isLt; simp only [List.length_cons] at this; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      subst hj
      have hidx' : (⟨j.succ.succ.val - 1, by simp⟩ : Fin (s :: L).length) = j.succ :=
        Fin.ext (by simp)
      simp only [SigmaB0.eval]
      rw [hidx', strBit_cons_succ, strBit_cons_succ, strBit_cons_succ]
  | not φ ih => exact congrArg (!·) (ih ρ)
  | and φ ψ ih₁ ih₂ => exact congrArg₂ (· && ·) (ih₁ ρ) (ih₂ ρ)
  | or φ ψ ih₁ ih₂ => exact congrArg₂ (· || ·) (ih₁ ρ) (ih₂ ρ)
  | bAll b ψ ih =>
    simp only [substCounterFalse, SigmaB0.eval]
    congr 1; exact propext (forall_congr' fun y => by rw [ih (Fin.cons y.val ρ)])
  | bEx b ψ ih =>
    simp only [substCounterFalse, SigmaB0.eval]
    congr 1; exact propext (exists_congr fun y => by rw [ih (Fin.cons y.val ρ)])

theorem eval_substCounterTrue {L : List (NumTerm 0)} (s uLen : NumTerm 0) {r n : ℕ}
    (Φ : SigmaB0 (s :: uLen :: L) r) (ρ : Fin r → ℕ)
    (S : BitString (s.evalClosed n)) (X : BitString (totalLen L n)) :
    (substCounterTrue s uLen Φ).eval n ρ (Fin.append S X) =
      Φ.eval n ρ
        (Fin.append S (Fin.append (unaryCounter (uLen.evalClosed n) (uLen.evalClosed n)) X)) := by
  induction Φ with
  | tt | ff | eqNum _ _ | ltNum _ _ => rfl
  | bit idx pos =>
    simp only [substCounterTrue]
    split_ifs with h0 h1
    · have hidx : idx = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
      subst hidx
      simp only [SigmaB0.eval, strBit_cons_zero]
    · have hidx : idx = (⟨0, Nat.succ_pos _⟩ : Fin (uLen :: L).length).succ := Fin.ext h1
      subst hidx
      simp only [SigmaB0.eval, strBit_cons_succ, strBit_cons_zero, NumTerm.eval_ofClosed]
      by_cases hlt : pos.eval n ρ < uLen.evalClosed n
      · simp [hlt, unaryCounter]
      · simp [hlt]
    · obtain ⟨j, hj⟩ : ∃ j : Fin L.length, idx = j.succ.succ :=
        ⟨⟨idx.val - 2, by have := idx.isLt; simp only [List.length_cons] at this; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      subst hj
      have hidx' : (⟨j.succ.succ.val - 1, by simp⟩ : Fin (s :: L).length) = j.succ :=
        Fin.ext (by simp)
      simp only [SigmaB0.eval]
      rw [hidx', strBit_cons_succ, strBit_cons_succ, strBit_cons_succ]
  | not φ ih => exact congrArg (!·) (ih ρ)
  | and φ ψ ih₁ ih₂ => exact congrArg₂ (· && ·) (ih₁ ρ) (ih₂ ρ)
  | or φ ψ ih₁ ih₂ => exact congrArg₂ (· || ·) (ih₁ ρ) (ih₂ ρ)
  | bAll b ψ ih =>
    simp only [substCounterTrue, SigmaB0.eval]
    congr 1; exact propext (forall_congr' fun y => by rw [ih (Fin.cons y.val ρ)])
  | bEx b ψ ih =>
    simp only [substCounterTrue, SigmaB0.eval]
    congr 1; exact propext (exists_congr fun y => by rw [ih (Fin.cons y.val ρ)])

theorem eval_shiftCounter {L : List (NumTerm 0)} (s uLen : NumTerm 0) {r n t : ℕ}
    (Φ : SigmaB0 (s :: uLen :: L) r) (ρ : Fin r → ℕ)
    (S : BitString (s.evalClosed n)) (X : BitString (totalLen L n)) :
    (shiftCounter s uLen Φ).eval n ρ
        (Fin.append S (Fin.append (unaryCounter (uLen.evalClosed n) t) X)) =
      Φ.eval n ρ
        (Fin.append S (Fin.append (unaryCounter (uLen.evalClosed n) (t + 1)) X)) := by
  induction Φ with
  | tt | ff | eqNum _ _ | ltNum _ _ => rfl
  | bit idx pos =>
    simp only [shiftCounter]
    split_ifs with h1
    · have hidx : idx = (⟨0, Nat.succ_pos _⟩ : Fin (uLen :: L).length).succ := Fin.ext h1
      subst hidx
      simp only [SigmaB0.eval, NumTerm.eval_ofClosed, NumTerm.eval, strBit_cons_succ,
        strBit_cons_zero]
      by_cases hlt : pos.eval n ρ < uLen.evalClosed n
      · rw [dite_eq_left hlt]
        by_cases hp0 : pos.eval n ρ = 0
        · simp [hp0, unaryCounter]
          omega
        · have hsub : pos.eval n ρ - 1 < uLen.evalClosed n := by omega
          rw [dite_eq_left hsub]
          simp only [hlt, hp0, decide_true, decide_false, Bool.true_and, Bool.false_or,
            unaryCounter]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          omega
      · simp [hlt]
    · by_cases h0 : idx.val = 0
      · have hidx : idx = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
        subst hidx
        simp only [SigmaB0.eval, strBit_cons_zero]
      · obtain ⟨j, hj⟩ : ∃ j : Fin L.length, idx = j.succ.succ :=
          ⟨⟨idx.val - 2, by have := idx.isLt; simp only [List.length_cons] at this; omega⟩,
            Fin.ext (by dsimp; omega)⟩
        subst hj
        simp only [SigmaB0.eval, strBit_cons_succ]
  | not φ ih => exact congrArg (!·) (ih ρ)
  | and φ ψ ih₁ ih₂ => exact congrArg₂ (· && ·) (ih₁ ρ) (ih₂ ρ)
  | or φ ψ ih₁ ih₂ => exact congrArg₂ (· || ·) (ih₁ ρ) (ih₂ ρ)
  | bAll b ψ ih =>
    simp only [shiftCounter, SigmaB0.eval]
    congr 1; exact propext (forall_congr' fun y => by rw [ih (Fin.cons y.val ρ)])
  | bEx b ψ ih =>
    simp only [shiftCounter, SigmaB0.eval]
    congr 1; exact propext (exists_congr fun y => by rw [ih (Fin.cons y.val ρ)])

/-- Gentzen sequent calculus for two-sorted bounded arithmetic theories:
* `allowLogInd = false`: `VNC¹` (containing `V⁰` via `comp` and balanced tree evaluation via `mfv`,
  closed under `Σ^B_1`-Cut and `Σ^B_0` reasoning, staying at level `k = 1`).
* `allowLogInd = true`: `D¹₂` (extending `VNC¹` with logarithmic `Σ^B_1`-Induction `logInd` over
  `|b|` steps, where each nested `logInd` increments the uniform `NC` depth exponent `k`). -/
inductive Derivation :
    Bool → ℕ → ∀ {L : List (NumTerm 0)}, List (SigmaB1 L) → List (SigmaB1 L) → Type
  | ax {allowLogInd : Bool} {L : List (NumTerm 0)} (φ : SigmaB1 L) :
      Derivation allowLogInd 1 [φ] [φ]
  | weakL {allowLogInd : Bool} {L : List (NumTerm 0)} {k : ℕ} {Γ Δ : List (SigmaB1 L)}
      (φ : SigmaB1 L) :
      Derivation allowLogInd k Γ Δ → Derivation allowLogInd k (φ :: Γ) Δ
  | weakR {allowLogInd : Bool} {L : List (NumTerm 0)} {k : ℕ} {Γ Δ : List (SigmaB1 L)}
      (φ : SigmaB1 L) :
      Derivation allowLogInd k Γ Δ → Derivation allowLogInd k Γ (φ :: Δ)
  | exchangeL {allowLogInd : Bool} {L : List (NumTerm 0)} {k : ℕ} {Γ Δ : List (SigmaB1 L)}
      (φ ψ : SigmaB1 L) :
      Derivation allowLogInd k (φ :: ψ :: Γ) Δ → Derivation allowLogInd k (ψ :: φ :: Γ) Δ
  | exchangeR {allowLogInd : Bool} {L : List (NumTerm 0)} {k : ℕ} {Γ Δ : List (SigmaB1 L)}
      (φ ψ : SigmaB1 L) :
      Derivation allowLogInd k Γ (φ :: ψ :: Δ) → Derivation allowLogInd k Γ (ψ :: φ :: Δ)
  | contractL {allowLogInd : Bool} {L : List (NumTerm 0)} {k : ℕ} {Γ Δ : List (SigmaB1 L)}
      (φ : SigmaB1 L) :
      Derivation allowLogInd k (φ :: φ :: Γ) Δ → Derivation allowLogInd k (φ :: Γ) Δ
  | contractR {allowLogInd : Bool} {L : List (NumTerm 0)} {k : ℕ} {Γ Δ : List (SigmaB1 L)}
      (φ : SigmaB1 L) :
      Derivation allowLogInd k Γ (φ :: φ :: Δ) → Derivation allowLogInd (max k 1) Γ (φ :: Δ)
  | cut {allowLogInd : Bool} {L : List (NumTerm 0)} {k₁ k₂ : ℕ} {Γ Δ : List (SigmaB1 L)}
      (φ : SigmaB1 L) :
      Derivation allowLogInd k₁ Γ (φ :: Δ) →
      Derivation allowLogInd k₂ (φ :: Γ) Δ →
      Derivation allowLogInd (max (max k₁ k₂) 1) Γ Δ
  | sigmaB0Valid {allowLogInd : Bool} {L : List (NumTerm 0)} (ψ : SigmaB0 L 0)
      (hvalid : ∀ (n : ℕ) (X : BitString (totalLen L n)), ψ.eval n Fin.elim0 X = true) :
      Derivation allowLogInd 1 [] [SigmaB1.ofSigmaB0 ψ]
  | sigmaB0Cases {allowLogInd : Bool} {L : List (NumTerm 0)} {k₁ k₂ : ℕ} {Γ Δ : List (SigmaB1 L)}
      (θ : SigmaB0 L 0) :
      Derivation allowLogInd k₁ (SigmaB1.ofSigmaB0 θ :: Γ) Δ →
      Derivation allowLogInd k₂ (SigmaB1.ofSigmaB0 θ.not :: Γ) Δ →
      Derivation allowLogInd (max (max k₁ k₂) 1) Γ Δ
  | sigmaB1Implies {allowLogInd : Bool} {L : List (NumTerm 0)} (φ ψ : SigmaB1 L)
      (hb : φ.bound = ψ.bound)
      (himp : ∀ (n : ℕ) (Y : BitString (φ.bound.evalClosed n)) (X : BitString (totalLen L n)),
        φ.matrix.eval n Fin.elim0 (Fin.append Y X) = true →
        ψ.matrix.eval n Fin.elim0
          (Fin.append (fun i => Y (Fin.cast (congrArg (fun t => t.evalClosed n) hb).symm i)) X) =
          true) :
      Derivation allowLogInd 1 [φ] [ψ]
  | sigmaB0Import {allowLogInd : Bool} {L : List (NumTerm 0)}
      (θ : SigmaB0 L 0) (φ : SigmaB1 L) :
      Derivation allowLogInd 1 [SigmaB1.ofSigmaB0 θ, φ]
        [⟨φ.bound, .and (θ.weakenHead φ.bound) φ.matrix⟩]
  | existsL {allowLogInd : Bool} {L : List (NumTerm 0)} {k : ℕ} {Γ Δ : List (SigmaB1 L)}
      (φ : SigmaB1 L) :
      Derivation allowLogInd k
        (SigmaB1.ofSigmaB0 φ.matrix :: Γ.map (SigmaB1.weakenHead φ.bound))
        (Δ.map (SigmaB1.weakenHead φ.bound)) →
      Derivation allowLogInd k (φ :: Γ) Δ
  | comp {allowLogInd : Bool} {L : List (NumTerm 0)} (b : NumTerm 0) (ψ : SigmaB0 L 1) :
      Derivation allowLogInd 1 [] [compSigmaB1 b ψ]
  | mfv {allowLogInd : Bool} {L : List (NumTerm 0)} (mTerm : NumTerm 0)
      (g₀ g₁ inp : SigmaB0 L 1) :
      Derivation allowLogInd 1 [] [mfvSigmaB1 mTerm g₀ g₁ inp]
  | logInd {L : List (NumTerm 0)} {k₀ k₁ : ℕ} {Γ : List (SigmaB1 L)}
      (b s : NumTerm 0) (Φ : SigmaB0 (s :: NumTerm.bitLen b :: L) 0) :
      Derivation true k₀ Γ [⟨s, substCounterFalse s (NumTerm.bitLen b) Φ⟩] →
      Derivation true k₁
        (SigmaB1.ofSigmaB0 (isValidStepCounter (L := L) (NumTerm.bitLen b)) ::
          ⟨s, Φ⟩ :: Γ.map (SigmaB1.weakenHead (NumTerm.bitLen b)))
        [⟨s, shiftCounter s (NumTerm.bitLen b) Φ⟩] →
      Derivation true (max k₀ (k₁ + 1)) Γ [⟨s, substCounterTrue s (NumTerm.bitLen b) Φ⟩]

/-- Semantic validity of a `Σ^B_1` sequent `Γ ⊢ Δ` in the standard structure. -/
def SequentValid {L : List (NumTerm 0)} (Γ Δ : List (SigmaB1 L)) : Prop :=
  ∀ (n : ℕ) (X : BitString (totalLen L n)),
    (∀ φ ∈ Γ, φ.Realize n X) → ∃ ψ ∈ Δ, ψ.Realize n X

/-- **Soundness of the bounded arithmetic sequent calculus**: every derivation in `VNC¹` or `D¹₂`
establishes a semantically valid `Σ^B_1` sequent. -/
theorem Derivation.sound {allowLogInd : Bool} {k : ℕ} {L : List (NumTerm 0)}
    {Γ Δ : List (SigmaB1 L)} (d : Derivation allowLogInd k Γ Δ) :
    SequentValid Γ Δ := by
  induction d with
  | ax φ =>
    intro n X hΓ
    exact ⟨φ, List.mem_cons_self .., hΓ φ (List.mem_cons_self ..)⟩
  | weakL φ _ ih =>
    intro n X hΓ
    exact ih n X fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
  | weakR φ _ ih =>
    intro n X hΓ
    obtain ⟨ψ, hψ, hR⟩ := ih n X hΓ
    exact ⟨ψ, List.mem_cons_of_mem _ hψ, hR⟩
  | exchangeL φ ψ _ ih =>
    intro n X hΓ
    refine ih n X fun γ hγ => ?_
    simp only [List.mem_cons] at hγ
    rcases hγ with rfl | rfl | hmem
    · exact hΓ _ (by simp)
    · exact hΓ _ (by simp)
    · exact hΓ _ (by simp [hmem])
  | exchangeR φ ψ _ ih =>
    intro n X hΓ
    obtain ⟨γ, hγ, hR⟩ := ih n X hΓ
    simp only [List.mem_cons] at hγ
    rcases hγ with rfl | rfl | hmem
    · exact ⟨_, by simp, hR⟩
    · exact ⟨_, by simp, hR⟩
    · exact ⟨_, by simp [hmem], hR⟩
  | contractL φ _ ih =>
    intro n X hΓ
    refine ih n X fun γ hγ => ?_
    simp only [List.mem_cons] at hγ
    rcases hγ with rfl | rfl | hmem
    · exact hΓ _ (by simp)
    · exact hΓ _ (by simp)
    · exact hΓ _ (by simp [hmem])
  | contractR φ _ ih =>
    intro n X hΓ
    obtain ⟨γ, hγ, hR⟩ := ih n X hΓ
    simp only [List.mem_cons] at hγ
    rcases hγ with rfl | rfl | hmem
    · exact ⟨_, by simp, hR⟩
    · exact ⟨_, by simp, hR⟩
    · exact ⟨_, by simp [hmem], hR⟩
  | cut φ _ _ ih₁ ih₂ =>
    intro n X hΓ
    obtain ⟨γ, hγ, hR⟩ := ih₁ n X hΓ
    rcases List.mem_cons.mp hγ with rfl | hmem
    · exact ih₂ n X fun α hα => by
        rcases List.mem_cons.mp hα with rfl | hα'
        · exact hR
        · exact hΓ α hα'
    · exact ⟨γ, hmem, hR⟩
  | sigmaB0Valid ψ hvalid =>
    intro n X _
    exact ⟨SigmaB1.ofSigmaB0 ψ, List.mem_cons_self ..,
      (SigmaB1.realize_ofSigmaB0 ψ n X).mpr (hvalid n X)⟩
  | sigmaB0Cases θ _ _ ih₁ ih₂ =>
    intro n X hΓ
    cases hθ : θ.eval n Fin.elim0 X
    · refine ih₂ n X fun α hα => ?_
      rcases List.mem_cons.mp hα with rfl | hα'
      · exact (SigmaB1.realize_ofSigmaB0 θ.not n X).mpr (by simp [SigmaB0.eval, hθ])
      · exact hΓ α hα'
    · refine ih₁ n X fun α hα => ?_
      rcases List.mem_cons.mp hα with rfl | hα'
      · exact (SigmaB1.realize_ofSigmaB0 θ n X).mpr hθ
      · exact hΓ α hα'
  | sigmaB1Implies φ ψ hb himp =>
    intro n X hΓ
    obtain ⟨Y, hY⟩ := hΓ φ (List.mem_cons_self ..)
    exact ⟨ψ, List.mem_cons_self ..,
      fun i => Y (Fin.cast (congrArg (fun t => t.evalClosed n) hb).symm i), himp n Y X hY⟩
  | sigmaB0Import θ φ =>
    intro n X hΓ
    have hθ := (SigmaB1.realize_ofSigmaB0 θ n X).mp (hΓ _ (by simp))
    obtain ⟨Y, hY⟩ := hΓ φ (by simp)
    refine ⟨_, List.mem_cons_self .., Y, ?_⟩
    simp only [SigmaB0.eval, Bool.and_eq_true, SigmaB0.eval_weakenHead]
    exact ⟨hθ, hY⟩
  | @existsL _ L' _ Γ' _ φ _ ih =>
    intro n X hΓ
    obtain ⟨Y, hY⟩ := hΓ φ (List.mem_cons_self ..)
    have hΓ' : ∀ γ ∈ (SigmaB1.ofSigmaB0 φ.matrix :: Γ'.map (SigmaB1.weakenHead φ.bound)),
        γ.Realize n (Fin.append Y X) := by
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hmem
      · exact (SigmaB1.realize_ofSigmaB0 _ _ _).mpr hY
      · rw [List.mem_map] at hmem
        obtain ⟨α, hα, rfl⟩ := hmem
        obtain ⟨W, hW⟩ := hΓ α (List.mem_cons_of_mem _ hα)
        exact ⟨W, by simpa [SigmaB1.weakenHead] using hW⟩
    obtain ⟨ψ', hψ', W, hW⟩ := ih n (Fin.append Y X) hΓ'
    rw [List.mem_map] at hψ'
    obtain ⟨ψ, hψ, rfl⟩ := hψ'
    exact ⟨ψ, hψ, W,
      (SigmaB0.eval_weakenSecond ψ.bound φ.bound ψ.matrix Fin.elim0 W Y X).symm.trans hW⟩
  | comp b ψ =>
    intro n X _
    refine ⟨compSigmaB1 b ψ, List.mem_cons_self ..,
      fun i => ψ.eval n ![i.val] X, ?_⟩
    simp only [compSigmaB1, SigmaB0.eval, decide_eq_true_eq]
    intro y
    simp only [SigmaB0.eval_iff, SigmaB0.eval, SigmaB0.eval_weakenHead, NumTerm.eval,
      Fin.cons_zero, strBit_cons_zero]
    have hy : y.val < b.evalClosed n := y.isLt
    rw [dite_eq_left hy]
    have hcons : Fin.cons y.val Fin.elim0 = ![y.val] := by
      funext i; fin_cases i; rfl
    rw [hcons, beq_self_eq_true]
  | mfv mTerm g₀ g₁ inp =>
    intro n X _
    exact ⟨mfvSigmaB1 mTerm g₀ g₁ inp, List.mem_cons_self .., _,
      eval_mfvSigmaB1_matrix mTerm g₀ g₁ inp n X⟩
  | @logInd L' k₀ k₁ Γ b s Φ _ _ ih₀ ih₁ =>
    intro n X hΓ
    let uLen := NumTerm.bitLen b
    have hstep : ∀ t ≤ uLen.evalClosed n,
        ∃ S : BitString (s.evalClosed n),
          Φ.eval n Fin.elim0 (Fin.append S (Fin.append (unaryCounter (uLen.evalClosed n) t) X)) =
            true := by
      intro t
      induction t with
      | zero =>
        intro _
        obtain ⟨ψ, hψ, S, hS⟩ := ih₀ n X hΓ
        obtain rfl := List.mem_singleton.mp hψ
        rw [eval_substCounterFalse] at hS
        exact ⟨S, hS⟩
      | succ t ih =>
        intro ht
        obtain ⟨S, hS⟩ := ih (by omega)
        have hΓ' : ∀ γ ∈ (SigmaB1.ofSigmaB0 (isValidStepCounter (L := L') uLen) ::
            ⟨s, Φ⟩ :: Γ.map (SigmaB1.weakenHead uLen)),
            γ.Realize n (Fin.append (unaryCounter (uLen.evalClosed n) t) X) := by
          intro γ hγ
          rcases List.mem_cons.mp hγ with rfl | hγ'
          · exact (SigmaB1.realize_ofSigmaB0 _ _ _).mpr
              (eval_isValidStepCounter_unaryCounter uLen n t (by omega) X)
          · rcases List.mem_cons.mp hγ' with rfl | hγ''
            · exact ⟨S, hS⟩
            · rw [List.mem_map] at hγ''
              obtain ⟨φ, hφ, rfl⟩ := hγ''
              obtain ⟨W, hW⟩ := hΓ φ hφ
              exact ⟨W, by simpa [SigmaB1.weakenHead] using hW⟩
        obtain ⟨ψ, hψ, S', hS'⟩ := ih₁ n (Fin.append (unaryCounter (uLen.evalClosed n) t) X) hΓ'
        obtain rfl := List.mem_singleton.mp hψ
        rw [eval_shiftCounter] at hS'
        exact ⟨S', hS'⟩
    obtain ⟨S, hS⟩ := hstep (uLen.evalClosed n) le_rfl
    exact ⟨_, List.mem_cons_self .., S, by rw [eval_substCounterTrue]; exact hS⟩

end SequentCalculus

/-! ### Constructive `Σ^B_1` witnessing theorems for `VNC¹` and `D¹₂` -/

section Witnessing

/-! #### Antecedent/succedent witness semantics and circuit combinator helpers -/

/-- Recursive antecedent witness satisfaction: `W` bundles a witnessing bitstring for each `Σ^B_1`
formula in `Γ`, satisfying its matrix with respect to context `X`. -/
def AnteSat {L : List (NumTerm 0)} (n : ℕ) (X : BitString (totalLen L n)) :
    ∀ Γ : List (SigmaB1 L), BitString (totalLen (Γ.map SigmaB1.bound) n) → Prop
  | [], _ => True
  | φ :: Γ, W =>
    φ.matrix.eval n Fin.elim0 (Fin.append (fun i => W (Fin.castAdd _ i)) X) = true ∧
      AnteSat n X Γ (fun i => W (Fin.natAdd _ i))

/-- Recursive succedent witness satisfaction: `V` bundles candidate witness strings for `Δ`, at
least one of which satisfies its matrix with respect to context `X`. -/
def SuccSat {L : List (NumTerm 0)} (n : ℕ) (X : BitString (totalLen L n)) :
    ∀ Δ : List (SigmaB1 L), BitString (totalLen (Δ.map SigmaB1.bound) n) → Prop
  | [], _ => False
  | ψ :: Δ, V =>
    ψ.matrix.eval n Fin.elim0 (Fin.append (fun i => V (Fin.castAdd _ i)) X) = true ∨
      SuccSat n X Δ (fun i => V (Fin.natAdd _ i))

@[simp] theorem anteSat_cons_append {L : List (NumTerm 0)} {n : ℕ}
    {X : BitString (totalLen L n)} {φ : SigmaB1 L} {Γ : List (SigmaB1 L)}
    (w : BitString (φ.bound.evalClosed n))
    (W : BitString (totalLen (Γ.map SigmaB1.bound) n)) :
    AnteSat n X (φ :: Γ) (Fin.append w W) ↔
      φ.matrix.eval n Fin.elim0 (Fin.append w X) = true ∧ AnteSat n X Γ W := by
  simp only [AnteSat]
  have hL : (fun i => Fin.append w W (Fin.castAdd _ i)) = w :=
    funext fun i => Fin.append_left w W i
  have hR : (fun i => Fin.append w W (Fin.natAdd _ i)) = W :=
    funext fun i => Fin.append_right w W i
  rw [hL, hR]

@[simp] theorem succSat_cons_append {L : List (NumTerm 0)} {n : ℕ}
    {X : BitString (totalLen L n)} {ψ : SigmaB1 L} {Δ : List (SigmaB1 L)}
    (v : BitString (ψ.bound.evalClosed n))
    (V : BitString (totalLen (Δ.map SigmaB1.bound) n)) :
    SuccSat n X (ψ :: Δ) (Fin.append v V) ↔
      ψ.matrix.eval n Fin.elim0 (Fin.append v X) = true ∨ SuccSat n X Δ V := by
  simp only [SuccSat]
  have hL : (fun i => Fin.append v V (Fin.castAdd _ i)) = v :=
    funext fun i => Fin.append_left v V i
  have hR : (fun i => Fin.append v V (Fin.natAdd _ i)) = V :=
    funext fun i => Fin.append_right v V i
  rw [hL, hR]

private theorem map_bound_weakenHead {L : List (NumTerm 0)} (b : NumTerm 0)
    (Γ : List (SigmaB1 L)) :
    (Γ.map (SigmaB1.weakenHead b)).map SigmaB1.bound = Γ.map SigmaB1.bound := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih => simp [SigmaB1.weakenHead, ih]

private theorem totalLen_weakenHead {L : List (NumTerm 0)} (b : NumTerm 0)
    (Γ : List (SigmaB1 L)) (n : ℕ) :
    totalLen ((Γ.map (SigmaB1.weakenHead b)).map SigmaB1.bound) n =
      totalLen (Γ.map SigmaB1.bound) n :=
  congrArg (fun M => totalLen M n) (map_bound_weakenHead b Γ)

private theorem anteSat_weakenHead {L : List (NumTerm 0)} (b : NumTerm 0) (n : ℕ)
    (u : BitString (b.evalClosed n)) (X : BitString (totalLen L n)) :
    ∀ (Γ : List (SigmaB1 L)) (W : BitString (totalLen (Γ.map SigmaB1.bound) n)),
      AnteSat n (Fin.append u X) (Γ.map (SigmaB1.weakenHead b))
        (fun i => W (Fin.cast (totalLen_weakenHead b Γ n) i)) ↔
      AnteSat n X Γ W
  | [], _ => Iff.rfl
  | φ :: Γ, W => by
    change ((φ.matrix.weakenSecond φ.bound b).eval n Fin.elim0
        (Fin.append
          (fun i => W (Fin.cast (totalLen_weakenHead b (φ :: Γ) n) (Fin.castAdd _ i)))
          (Fin.append u X)) = true ∧
      AnteSat n (Fin.append u X) (Γ.map (SigmaB1.weakenHead b))
        (fun i => W (Fin.cast (totalLen_weakenHead b (φ :: Γ) n) (Fin.natAdd _ i)))) ↔
      (φ.matrix.eval n Fin.elim0 (Fin.append (fun i => W (Fin.castAdd _ i)) X) = true ∧
        AnteSat n X Γ (fun i => W (Fin.natAdd _ i)))
    have h1 : (fun i : Fin (φ.bound.evalClosed n) =>
        W (Fin.cast (totalLen_weakenHead b (φ :: Γ) n) (Fin.castAdd _ i))) =
        fun i => W (Fin.castAdd _ i) := funext fun i => congrArg W (Fin.ext rfl)
    have h2 : (fun i : Fin (totalLen ((Γ.map (SigmaB1.weakenHead b)).map SigmaB1.bound) n) =>
        W (Fin.cast (totalLen_weakenHead b (φ :: Γ) n) (Fin.natAdd _ i))) =
        fun i => (fun j => W (Fin.natAdd _ j)) (Fin.cast (totalLen_weakenHead b Γ n) i) :=
      funext fun i => congrArg W (Fin.ext rfl)
    rw [h1, h2, SigmaB0.eval_weakenSecond]
    exact and_congr Iff.rfl (anteSat_weakenHead b n u X Γ (fun j => W (Fin.natAdd _ j)))

private theorem succSat_weakenHead {L : List (NumTerm 0)} (b : NumTerm 0) (n : ℕ)
    (u : BitString (b.evalClosed n)) (X : BitString (totalLen L n)) :
    ∀ (Δ : List (SigmaB1 L)) (V : BitString (totalLen (Δ.map SigmaB1.bound) n)),
      SuccSat n (Fin.append u X) (Δ.map (SigmaB1.weakenHead b))
        (fun i => V (Fin.cast (totalLen_weakenHead b Δ n) i)) ↔
      SuccSat n X Δ V
  | [], _ => Iff.rfl
  | ψ :: Δ, V => by
    change ((ψ.matrix.weakenSecond ψ.bound b).eval n Fin.elim0
        (Fin.append
          (fun i => V (Fin.cast (totalLen_weakenHead b (ψ :: Δ) n) (Fin.castAdd _ i)))
          (Fin.append u X)) = true ∨
      SuccSat n (Fin.append u X) (Δ.map (SigmaB1.weakenHead b))
        (fun i => V (Fin.cast (totalLen_weakenHead b (ψ :: Δ) n) (Fin.natAdd _ i)))) ↔
      (ψ.matrix.eval n Fin.elim0 (Fin.append (fun i => V (Fin.castAdd _ i)) X) = true ∨
        SuccSat n X Δ (fun i => V (Fin.natAdd _ i)))
    have h1 : (fun i : Fin (ψ.bound.evalClosed n) =>
        V (Fin.cast (totalLen_weakenHead b (ψ :: Δ) n) (Fin.castAdd _ i))) =
        fun i => V (Fin.castAdd _ i) := funext fun i => congrArg V (Fin.ext rfl)
    have h2 : (fun i : Fin (totalLen ((Δ.map (SigmaB1.weakenHead b)).map SigmaB1.bound) n) =>
        V (Fin.cast (totalLen_weakenHead b (ψ :: Δ) n) (Fin.natAdd _ i))) =
        fun i => (fun j => V (Fin.natAdd _ j)) (Fin.cast (totalLen_weakenHead b Δ n) i) :=
      funext fun i => congrArg V (Fin.ext rfl)
    rw [h1, h2, SigmaB0.eval_weakenSecond]
    exact or_congr Iff.rfl (succSat_weakenHead b n u X Δ (fun j => V (Fin.natAdd _ j)))

/-- A uniform `FNC^k` witnessing circuit family for a `Σ^B_1` sequent `Γ ⊢ Δ`: given antecedent
witnesses `W` for `Γ` and context strings `X` for `L`, it computes succedent witnesses `V` for `Δ`
in depth `O((log n + 1)^k)` with a polynomial-time computable circuit description. -/
def SequentWitness {L : List (NumTerm 0)} (k : ℕ) (Γ Δ : List (SigmaB1 L)) : Prop :=
  ∃ (c : ℕ)
    (C : ∀ n, Circuit Boolean.signature
      (totalLen (Γ.map SigmaB1.bound) n + totalLen L n)
      (totalLen (Δ.map SigmaB1.bound) n)),
    ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode ∧
    (∀ n, (C n).depth ≤ c * (Nat.log 2 n + 1) ^ k) ∧
    (∀ (n : ℕ) (W : BitString (totalLen (Γ.map SigmaB1.bound) n))
        (X : BitString (totalLen L n)),
      AnteSat n X Γ W →
      SuccSat n X Δ ((C n).eval Boolean.interpretation (Fin.append W X)))

private theorem eval_wiring_apply {σ : Signature} {U : Type*} (I : Interpretation σ U)
    {n m : ℕ} (f : Fin m → Fin n) (x : Fin n → U) (i : Fin m) :
    (Circuit.wiring σ f).eval I x i = x (f i) := rfl

private theorem eval_id_apply {σ : Signature} {U : Type*} (I : Interpretation σ U)
    {n : ℕ} (x : Fin n → U) (i : Fin n) :
    (Circuit.id σ n).eval I x i = x i := rfl

private theorem depth_id_eq {σ : Signature} (n : ℕ) : (Circuit.id σ n).depth = 0 :=
  Circuit.depth_wiring _root_.id

private theorem computableInPolyTime_sequentInLen_unary {L : List (NumTerm 0)}
    (Γ : List (SigmaB1 L)) :
    ComputableInPolyTime
      (fun n => totalLen (Γ.map SigmaB1.bound) n + totalLen L n) encUnary encUnary :=
  ComputableInPolyTime.unary_add' (computableInPolyTime_totalLen _)
    (computableInPolyTime_totalLen L)

private theorem computableInPolyTime_sequentInLen {L : List (NumTerm 0)}
    (Γ : List (SigmaB1 L)) :
    ComputableInPolyTime
      (fun n => totalLen (Γ.map SigmaB1.bound) n + totalLen L n) encUnary encNat :=
  ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_sequentInLen_unary Γ)

private theorem pow_log_mono {j k n : ℕ} (h : j ≤ k) :
    (Nat.log 2 n + 1) ^ j ≤ (Nat.log 2 n + 1) ^ k :=
  Nat.pow_le_pow_right (by omega) h

/-- Depth-1 constant-false circuit with `n` inputs and `m` outputs. -/
private def constFalseCircuit (n m : ℕ) : Circuit Boolean.signature n m :=
  (Circuit.wiring Boolean.signature (fun _ : Fin m => (0 : Fin 1))).comp
    (Circuit.oneGate (σ := Boolean.signature) (n := n) (Boolean.Op.const false) Fin.elim0)

private theorem depth_constFalseCircuit_le (n m : ℕ) : (constFalseCircuit n m).depth ≤ 1 := by
  have h1 := Circuit.depth_comp_le
    (Circuit.wiring Boolean.signature (fun _ : Fin m => (0 : Fin 1)))
    (Circuit.oneGate (σ := Boolean.signature) (n := n) (Boolean.Op.const false) Fin.elim0)
  have h2 : (Circuit.oneGate (σ := Boolean.signature) (n := n)
      (Boolean.Op.const false) Fin.elim0).depth ≤ 1 := by
    simp [Circuit.depth_oneGate]
  simp only [Circuit.depth_wiring, Nat.zero_add] at h1
  exact h1.trans h2

private theorem computableInPolyTime_code_constFalseCircuit {α : Type} {enc : α ↪ List Bool}
    {nFn mFn : α → ℕ}
    (hn : ComputableInPolyTime nFn enc encNat)
    (hm : ComputableInPolyTime mFn enc encUnary) :
    ComputableInPolyTime (fun a => (constFalseCircuit (nFn a) (mFn a)).code)
      enc Boolean.encCode :=
  Circuit.computableInPolyTime_code_comp hn
    (Circuit.computableInPolyTime_code_wiring hm (ComputableInPolyTime.const 0))
    (Circuit.computableInPolyTime_code_oneGate (σ := Boolean.signature) (encOp := Boolean.encOp)
      (Boolean.Op.const false) (args := fun _ => Fin.elim0) hn (fun j => j.elim0))

/-- Constant 2-gate circuit outputting `![false, true]` on `n` inputs. -/
private def constFalseTrue (n : ℕ) : Circuit Boolean.signature n 2 :=
  (Circuit.oneGate (σ := Boolean.signature) (n := n) (Boolean.Op.const false) Fin.elim0).append
    (Circuit.oneGate (σ := Boolean.signature) (n := n) (Boolean.Op.const true) Fin.elim0)

/-- Depth-1, size-2 circuit outputting the unary counter `1^t 0^(m - t)` on `n` inputs. -/
private def unaryCounterCircuit (n m t : ℕ) : Circuit Boolean.signature n m :=
  (Circuit.wiring Boolean.signature fun i : Fin m =>
      if i.val < t then (1 : Fin 2) else (0 : Fin 2)).comp
    (constFalseTrue n)

private theorem eval_unaryCounterCircuit (n m t : ℕ) (x : BitString n) (i : Fin m) :
    (unaryCounterCircuit n m t).eval Boolean.interpretation x i = unaryCounter m t i := by
  rw [unaryCounterCircuit, Circuit.eval_comp, eval_wiring_apply]
  dsimp only [constFalseTrue, unaryCounter]
  split_ifs with h
  · have h1 : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := rfl
    rw [h1, Circuit.eval_append, Fin.append_right, Circuit.eval_oneGate]
    simp [Boolean.interpretation, h]
  · have h0 : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := rfl
    rw [h0, Circuit.eval_append, Fin.append_left, Circuit.eval_oneGate]
    simp [Boolean.interpretation, h]

private theorem depth_unaryCounterCircuit_le (n m t : ℕ) :
    (unaryCounterCircuit n m t).depth ≤ 1 := by
  have h1 := Circuit.depth_comp_le
    (Circuit.wiring Boolean.signature fun i : Fin m =>
      if i.val < t then (1 : Fin 2) else (0 : Fin 2))
    (constFalseTrue n)
  have h2 : (constFalseTrue n).depth ≤ 1 := by
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_) <;>
      simp [Circuit.depth_oneGate]
  simp only [Circuit.depth_wiring, Nat.zero_add] at h1
  exact h1.trans h2

private theorem size_unaryCounterCircuit (n m t : ℕ) :
    (unaryCounterCircuit n m t).size = 2 := rfl

private theorem computableInPolyTime_code_unaryCounterCircuit {α : Type} {enc : α ↪ List Bool}
    {nFn mFn tFn : α → ℕ}
    (hn : ComputableInPolyTime nFn enc encNat)
    (hm : ComputableInPolyTime mFn enc encUnary)
    (ht : ComputableInPolyTime tFn enc encUnary) :
    ComputableInPolyTime (fun a => (unaryCounterCircuit (nFn a) (mFn a) (tFn a)).code)
      enc Boolean.encCode := by
  have hft : ComputableInPolyTime (fun a => (constFalseTrue (nFn a)).code) enc Boolean.encCode :=
    Circuit.computableInPolyTime_code_append hn
      (Circuit.computableInPolyTime_code_oneGate (σ := Boolean.signature) (encOp := Boolean.encOp)
        (Boolean.Op.const false) (args := fun _ => Fin.elim0) hn (fun j => j.elim0))
      (Circuit.computableInPolyTime_code_oneGate (σ := Boolean.signature) (encOp := Boolean.encOp)
        (Boolean.Op.const true) (args := fun _ => Fin.elim0) hn (fun j => j.elim0))
  have hfst := Circuit.computableInPolyTime_withFinUnary_fst
    (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary enc mFn))
  have hval := Circuit.computableInPolyTime_withFinUnary_val
    (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary enc mFn))
  have hcmp := ComputableInPolyTime.unary_lt' hval (ht.comp hfst)
  have hwIdx : ComputableInPolyTime
      (fun q : Σ a, Fin (mFn a) => (if q.2.val < tFn q.1 then (1 : Fin 2) else (0 : Fin 2)).val)
      (Circuit.encWithFinUnary enc mFn) encNat :=
    computableInPolyTime_congr_fun
      (hcmp.ite (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)) fun q => by
        by_cases h : q.2.val < tFn q.1 <;> simp [h]
  exact Circuit.computableInPolyTime_code_comp hn
    (Circuit.computableInPolyTime_code_wiring hm hwIdx) hft

/-- Uniform `m`-bit 2-to-1 circuit multiplexer driven by a 1-bit selector circuit `sel`. -/
private def muxSelect {n m : ℕ} (sel : Circuit Boolean.signature n 1)
    (c₁ c₂ : Circuit Boolean.signature n m) : Circuit Boolean.signature n m :=
  (muxCircuit m).comp ((sel.append c₁).append c₂)

private theorem eval_muxSelect {n m : ℕ} (sel : Circuit Boolean.signature n 1)
    (c₁ c₂ : Circuit Boolean.signature n m) (x : BitString n) (i : Fin m) :
    (muxSelect sel c₁ c₂).eval Boolean.interpretation x i =
      if sel.eval Boolean.interpretation x 0 then c₁.eval Boolean.interpretation x i
      else c₂.eval Boolean.interpretation x i := by
  rw [muxSelect, Circuit.eval_comp, eval_muxCircuit]
  have h0 : ((sel.append c₁).append c₂).eval Boolean.interpretation x ⟨0, by omega⟩ =
      sel.eval Boolean.interpretation x 0 := by
    have hidx : (⟨0, by omega⟩ : Fin (1 + m + m)) =
        Fin.castAdd m (Fin.castAdd m (0 : Fin 1)) := Fin.ext rfl
    rw [hidx, Circuit.eval_append, Fin.append_left, Circuit.eval_append, Fin.append_left]
  have h1 : ((sel.append c₁).append c₂).eval Boolean.interpretation x ⟨1 + i.val, by omega⟩ =
      c₁.eval Boolean.interpretation x i := by
    have hidx : (⟨1 + i.val, by omega⟩ : Fin (1 + m + m)) =
        Fin.castAdd m (Fin.natAdd 1 i) := Fin.ext rfl
    rw [hidx, Circuit.eval_append, Fin.append_left, Circuit.eval_append, Fin.append_right]
  have h2 : ((sel.append c₁).append c₂).eval Boolean.interpretation x ⟨1 + m + i.val, by omega⟩ =
      c₂.eval Boolean.interpretation x i := by
    have hidx : (⟨1 + m + i.val, by omega⟩ : Fin (1 + m + m)) =
        Fin.natAdd (1 + m) i := Fin.ext rfl
    rw [hidx, Circuit.eval_append, Fin.append_right]
  rw [h0, h1, h2]

private theorem depth_muxSelect_le {n m : ℕ} (sel : Circuit Boolean.signature n 1)
    (c₁ c₂ : Circuit Boolean.signature n m) :
    (muxSelect sel c₁ c₂).depth ≤ 3 + max sel.depth (max c₁.depth c₂.depth) := by
  have h1 := Circuit.depth_comp_le (muxCircuit m) ((sel.append c₁).append c₂)
  have h2 := depth_muxCircuit_le m
  have h3 := Circuit.depth_append_le (sel.append c₁) c₂
  have h4 := Circuit.depth_append_le sel c₁
  refine h1.trans (Nat.add_le_add h2 (h3.trans (max_le ?_ ?_)))
  · exact h4.trans (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem computableInPolyTime_code_muxSelect {α : Type} {enc : α ↪ List Bool}
    {nFn mFn : α → ℕ}
    {sel : ∀ a, Circuit Boolean.signature (nFn a) 1}
    {c₁ c₂ : ∀ a, Circuit Boolean.signature (nFn a) (mFn a)}
    (hn : ComputableInPolyTime nFn enc encNat)
    (hm : ComputableInPolyTime mFn enc encUnary)
    (hsel : ComputableInPolyTime (fun a => (sel a).code) enc Boolean.encCode)
    (hc₁ : ComputableInPolyTime (fun a => (c₁ a).code) enc Boolean.encCode)
    (hc₂ : ComputableInPolyTime (fun a => (c₂ a).code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => (muxSelect (sel a) (c₁ a) (c₂ a)).code)
      enc Boolean.encCode :=
  Circuit.computableInPolyTime_code_comp hn
    (computableInPolyTime_code_muxCircuit.comp hm)
    (Circuit.computableInPolyTime_code_append hn
      (Circuit.computableInPolyTime_code_append hn hsel hc₁) hc₂)

private theorem polynomiallyBounded_size_of_code {inArity outArity : ℕ → ℕ}
    {C : ∀ n, Circuit Boolean.signature (inArity n) (outArity n)}
    (hU : ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode) :
    PolynomiallyBounded fun n => (C n).size := by
  obtain ⟨bound, hbound, hle⟩ := hU.polyBounded_length
  refine hbound.mono_of_le fun n => ?_
  have h1 := size_le_length_encCode Boolean.encOp (C n)
  have h2 := hle n
  simp only [encUnary_apply, List.length_replicate] at h2
  exact h1.trans h2

/-- Uniform projection of the `L`-context suffix from a sequent input `(W, X)`. -/
private def projCtxWiring {L : List (NumTerm 0)} (Γ : List (SigmaB1 L)) (n : ℕ) :
    Circuit Boolean.signature
      (totalLen (Γ.map SigmaB1.bound) n + totalLen L n) (totalLen L n) :=
  Circuit.wiring Boolean.signature fun i => Fin.natAdd (totalLen (Γ.map SigmaB1.bound) n) i

private theorem computableInPolyTime_code_projCtxWiring {L : List (NumTerm 0)}
    (Γ : List (SigmaB1 L)) :
    ComputableInPolyTime (fun n => (projCtxWiring Γ n).code) encUnary Boolean.encCode := by
  have hfst := Circuit.computableInPolyTime_withFinUnary_fst
    (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary (totalLen L)))
  have hval := Circuit.computableInPolyTime_withFinUnary_val
    (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary (totalLen L)))
  exact Circuit.computableInPolyTime_code_wiring (computableInPolyTime_totalLen L)
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        ((computableInPolyTime_totalLen (Γ.map SigmaB1.bound)).comp hfst) hval))

private theorem eval_projCtxWiring {L : List (NumTerm 0)} (Γ : List (SigmaB1 L)) (n : ℕ)
    (W : BitString (totalLen (Γ.map SigmaB1.bound) n)) (X : BitString (totalLen L n)) :
    (projCtxWiring Γ n).eval Boolean.interpretation (Fin.append W X) = X := by
  funext i
  rw [projCtxWiring, eval_wiring_apply, Fin.append_right]

/-! #### Per-rule witnessing lemmas -/

private theorem witness_ax {L : List (NumTerm 0)} (φ : SigmaB1 L) :
    SequentWitness 1 [φ] [φ] := by
  let C (n : ℕ) : Circuit Boolean.signature
      (totalLen ([φ].map SigmaB1.bound) n + totalLen L n)
      (totalLen ([φ].map SigmaB1.bound) n) :=
    Circuit.wiring Boolean.signature fun i => Fin.castAdd (totalLen L n) i
  refine ⟨0, C, ?_, fun n => by simp [C], fun n W X hΓ => ?_⟩
  · exact Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_totalLen ([φ].map SigmaB1.bound))
      (Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn :=
          Circuit.encWithFinUnary encUnary (totalLen ([φ].map SigmaB1.bound)))))
  · have hev : (C n).eval Boolean.interpretation (Fin.append W X) = W := by
      funext i
      rw [eval_wiring_apply, Fin.append_left]
    rw [hev]
    exact Or.inl hΓ.1

private theorem witness_weakL {L : List (NumTerm 0)} {k : ℕ} {Γ Δ : List (SigmaB1 L)}
    (φ : SigmaB1 L) (ih : SequentWitness k Γ Δ) :
    SequentWitness k (φ :: Γ) Δ := by
  obtain ⟨c, C0, hU0, hd0, hsat0⟩ := ih
  let w (n : ℕ) : Circuit Boolean.signature
      (totalLen ((φ :: Γ).map SigmaB1.bound) n + totalLen L n)
      (totalLen (Γ.map SigmaB1.bound) n + totalLen L n) :=
    Circuit.wiring Boolean.signature fun i =>
      ⟨φ.bound.evalClosed n + i.val, by
        have hi := i.isLt
        change φ.bound.evalClosed n + i.val <
          (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n
        omega⟩
  let C (n : ℕ) := (C0 n).comp (w n)
  have hwU : ComputableInPolyTime (fun n => (w n).code) encUnary Boolean.encCode := by
    let outFn (n : ℕ) := totalLen (Γ.map SigmaB1.bound) n + totalLen L n
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outFn))
    have hval := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outFn))
    exact Circuit.computableInPolyTime_code_wiring (computableInPolyTime_sequentInLen_unary Γ)
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (φ.bound.computableInPolyTime_evalClosed.comp hfst) hval))
  refine ⟨c, C,
    Circuit.computableInPolyTime_code_comp (computableInPolyTime_sequentInLen (φ :: Γ)) hU0 hwU,
    fun n => (Circuit.depth_comp_le (C0 n) (w n)).trans (by simp [w, hd0 n]),
    fun n W X hΓ => ?_⟩
  have hev : (w n).eval Boolean.interpretation (Fin.append W X) =
      Fin.append (fun i => W (Fin.natAdd _ i)) X := by
    funext i
    rw [eval_wiring_apply]
    by_cases hi : i.val < totalLen (Γ.map SigmaB1.bound) n
    · have hL : (⟨φ.bound.evalClosed n + i.val, by
          have := i.isLt
          change φ.bound.evalClosed n + i.val <
            (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n
          omega⟩ : Fin (totalLen ((φ :: Γ).map SigmaB1.bound) n + totalLen L n)) =
          Fin.castAdd (totalLen L n) (Fin.natAdd (φ.bound.evalClosed n) ⟨i.val, hi⟩) :=
        Fin.ext rfl
      have hR : i = Fin.castAdd (totalLen L n) ⟨i.val, hi⟩ := Fin.ext rfl
      rw [hL, Fin.append_left]
      conv_rhs => rw [hR, Fin.append_left]
    · have hsub : i.val - totalLen (Γ.map SigmaB1.bound) n < totalLen L n := by
        have := i.isLt; omega
      have hL : (⟨φ.bound.evalClosed n + i.val, by
          have := i.isLt
          change φ.bound.evalClosed n + i.val <
            (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n
          omega⟩ : Fin (totalLen ((φ :: Γ).map SigmaB1.bound) n + totalLen L n)) =
          Fin.natAdd (totalLen ((φ :: Γ).map SigmaB1.bound) n)
            ⟨i.val - totalLen (Γ.map SigmaB1.bound) n, hsub⟩ := by
        apply Fin.ext
        change φ.bound.evalClosed n + i.val =
          (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) +
            (i.val - totalLen (Γ.map SigmaB1.bound) n)
        omega
      have hR : i = Fin.natAdd (totalLen (Γ.map SigmaB1.bound) n)
          ⟨i.val - totalLen (Γ.map SigmaB1.bound) n, hsub⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hL, Fin.append_right]
      conv_rhs => rw [hR, Fin.append_right]
  dsimp only [C]
  rw [Circuit.eval_comp, hev]
  exact hsat0 n (fun i => W (Fin.natAdd _ i)) X hΓ.2

private theorem witness_weakR {L : List (NumTerm 0)} {k : ℕ} {Γ Δ : List (SigmaB1 L)}
    (φ : SigmaB1 L) (ih : SequentWitness k Γ Δ) :
    SequentWitness k Γ (φ :: Δ) := by
  obtain ⟨c, C0, hU0, hd0, hsat0⟩ := ih
  let C (n : ℕ) : Circuit Boolean.signature
      (totalLen (Γ.map SigmaB1.bound) n + totalLen L n)
      (totalLen ((φ :: Δ).map SigmaB1.bound) n) :=
    (constFalseCircuit _ (φ.bound.evalClosed n)).append (C0 n)
  have hU : ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode :=
    Circuit.computableInPolyTime_code_append (computableInPolyTime_sequentInLen Γ)
      (computableInPolyTime_code_constFalseCircuit (computableInPolyTime_sequentInLen Γ)
        φ.bound.computableInPolyTime_evalClosed)
      hU0
  refine ⟨c + 1, C, hU, fun n => ?_, fun n W X hΓ => ?_⟩
  · have h1 := Circuit.depth_append_le
      (constFalseCircuit (totalLen (Γ.map SigmaB1.bound) n + totalLen L n)
        (φ.bound.evalClosed n)) (C0 n)
    have h2 := depth_constFalseCircuit_le
      (totalLen (Γ.map SigmaB1.bound) n + totalLen L n) (φ.bound.evalClosed n)
    have h3 := hd0 n
    have hpow : 1 ≤ (Nat.log 2 n + 1) ^ k := Nat.one_le_pow k _ (by omega)
    refine h1.trans (max_le ?_ ?_) <;> nlinarith
  · dsimp only [C]
    rw [Circuit.eval_append, succSat_cons_append]
    exact Or.inr (hsat0 n W X hΓ)

private theorem witness_exchangeL {L : List (NumTerm 0)} {k : ℕ} {Γ Δ : List (SigmaB1 L)}
    (φ ψ : SigmaB1 L) (ih : SequentWitness k (φ :: ψ :: Γ) Δ) :
    SequentWitness k (ψ :: φ :: Γ) Δ := by
  obtain ⟨c, C0, hU0, hd0, hsat0⟩ := ih
  let w (n : ℕ) : Circuit Boolean.signature
      (totalLen ((ψ :: φ :: Γ).map SigmaB1.bound) n + totalLen L n)
      (totalLen ((φ :: ψ :: Γ).map SigmaB1.bound) n + totalLen L n) :=
    Circuit.wiring Boolean.signature fun i =>
      let bφ := φ.bound.evalClosed n
      let bψ := ψ.bound.evalClosed n
      if h1 : i.val < bφ then
        ⟨bψ + i.val, by
          change bψ + i.val < (bψ + (bφ + totalLen (Γ.map SigmaB1.bound) n)) + totalLen L n
          omega⟩
      else if h2 : i.val < bφ + bψ then
        ⟨i.val - bφ, by
          change i.val - bφ < (bψ + (bφ + totalLen (Γ.map SigmaB1.bound) n)) + totalLen L n
          omega⟩
      else
        ⟨i.val, by
          have := i.isLt
          change i.val < (bφ + (bψ + totalLen (Γ.map SigmaB1.bound) n)) + totalLen L n at this
          change i.val < (bψ + (bφ + totalLen (Γ.map SigmaB1.bound) n)) + totalLen L n
          omega⟩
  let C (n : ℕ) := (C0 n).comp (w n)
  have hwU : ComputableInPolyTime (fun n => (w n).code) encUnary Boolean.encCode := by
    let outFn (n : ℕ) := totalLen ((φ :: ψ :: Γ).map SigmaB1.bound) n + totalLen L n
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outFn))
    have hval := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outFn))
    have hbφ := φ.bound.computableInPolyTime_evalClosed.comp hfst
    have hbψ := ψ.bound.computableInPolyTime_evalClosed.comp hfst
    have hcond1 := ComputableInPolyTime.unary_lt' hval hbφ
    have hcond2 := ComputableInPolyTime.unary_lt' hval (ComputableInPolyTime.unary_add' hbφ hbψ)
    have hb1 := ComputableInPolyTime.unary_add' hbψ hval
    have hb2 := ComputableInPolyTime.unary_sub' hval hbφ
    have hidx : ComputableInPolyTime
        (fun q : Σ n, Fin (outFn n) =>
          (if h1 : q.2.val < φ.bound.evalClosed q.1 then
            (⟨ψ.bound.evalClosed q.1 + q.2.val, by
              change ψ.bound.evalClosed q.1 + q.2.val <
                (ψ.bound.evalClosed q.1 +
                  (φ.bound.evalClosed q.1 + totalLen (Γ.map SigmaB1.bound) q.1)) +
                  totalLen L q.1
              omega⟩ : Fin (totalLen ((ψ :: φ :: Γ).map SigmaB1.bound) q.1 + totalLen L q.1))
          else if h2 : q.2.val < φ.bound.evalClosed q.1 + ψ.bound.evalClosed q.1 then
            ⟨q.2.val - φ.bound.evalClosed q.1, by
              change q.2.val - φ.bound.evalClosed q.1 <
                (ψ.bound.evalClosed q.1 +
                  (φ.bound.evalClosed q.1 + totalLen (Γ.map SigmaB1.bound) q.1)) +
                  totalLen L q.1
              omega⟩
          else
            ⟨q.2.val, by
              have := q.2.isLt
              change q.2.val <
                (φ.bound.evalClosed q.1 +
                  (ψ.bound.evalClosed q.1 + totalLen (Γ.map SigmaB1.bound) q.1)) +
                  totalLen L q.1 at this
              change q.2.val <
                (ψ.bound.evalClosed q.1 +
                  (φ.bound.evalClosed q.1 + totalLen (Γ.map SigmaB1.bound) q.1)) +
                  totalLen L q.1
              omega⟩).val)
        (Circuit.encWithFinUnary encUnary outFn) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (computableInPolyTime_congr_fun (hcond1.ite hb1 (hcond2.ite hb2 hval)) fun q => by
          by_cases h1 : q.2.val < φ.bound.evalClosed q.1
          · simp [h1]
          · by_cases h2 : q.2.val < φ.bound.evalClosed q.1 + ψ.bound.evalClosed q.1 <;>
              simp [h1, h2])
    exact Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_sequentInLen_unary (φ :: ψ :: Γ)) hidx
  refine ⟨c, C,
    Circuit.computableInPolyTime_code_comp
      (computableInPolyTime_sequentInLen (ψ :: φ :: Γ)) hU0 hwU,
    fun n => (Circuit.depth_comp_le (C0 n) (w n)).trans (by simp [w, hd0 n]),
    fun n W X hΓ => ?_⟩
  let wψ : BitString (ψ.bound.evalClosed n) := fun i => W (Fin.castAdd _ i)
  let wφ : BitString (φ.bound.evalClosed n) :=
    fun i => W (Fin.natAdd (ψ.bound.evalClosed n) (Fin.castAdd _ i))
  let wΓ : BitString (totalLen (Γ.map SigmaB1.bound) n) :=
    fun i => W (Fin.natAdd (ψ.bound.evalClosed n) (Fin.natAdd (φ.bound.evalClosed n) i))
  let W' : BitString (totalLen ((φ :: ψ :: Γ).map SigmaB1.bound) n) :=
    Fin.append wφ (Fin.append wψ wΓ)
  have hW' : (w n).eval Boolean.interpretation (Fin.append W X) = Fin.append W' X := by
    funext i
    rw [eval_wiring_apply]
    dsimp only
    by_cases h1 : i.val < φ.bound.evalClosed n
    · rw [dite_eq_left h1]
      have hL : (⟨ψ.bound.evalClosed n + i.val, by
          change ψ.bound.evalClosed n + i.val <
            (ψ.bound.evalClosed n +
              (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n)) + totalLen L n
          omega⟩ : Fin (totalLen ((ψ :: φ :: Γ).map SigmaB1.bound) n + totalLen L n)) =
          Fin.castAdd (totalLen L n)
            (Fin.natAdd (ψ.bound.evalClosed n) (Fin.castAdd _ ⟨i.val, h1⟩)) := Fin.ext rfl
      have hR : i = Fin.castAdd (totalLen L n) (Fin.castAdd _ ⟨i.val, h1⟩) := Fin.ext rfl
      rw [hL, Fin.append_left]
      conv_rhs => rw [hR, Fin.append_left]
      dsimp only [W']
      rw [Fin.append_left]
    · rw [dite_eq_right h1]
      by_cases h2 : i.val < φ.bound.evalClosed n + ψ.bound.evalClosed n
      · rw [dite_eq_left h2]
        have hsub : i.val - φ.bound.evalClosed n < ψ.bound.evalClosed n := by omega
        have hL : (⟨i.val - φ.bound.evalClosed n, by
            change i.val - φ.bound.evalClosed n <
              (ψ.bound.evalClosed n +
                (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n)) + totalLen L n
            omega⟩ : Fin (totalLen ((ψ :: φ :: Γ).map SigmaB1.bound) n + totalLen L n)) =
            Fin.castAdd (totalLen L n)
              (Fin.castAdd _ ⟨i.val - φ.bound.evalClosed n, hsub⟩) := Fin.ext rfl
        have hR : i = Fin.castAdd (totalLen L n)
            (Fin.natAdd (φ.bound.evalClosed n)
              (Fin.castAdd _ ⟨i.val - φ.bound.evalClosed n, hsub⟩)) :=
          Fin.ext (by dsimp; omega)
        rw [hL, Fin.append_left]
        conv_rhs => rw [hR, Fin.append_left]
        dsimp only [W']
        rw [Fin.append_right, Fin.append_left]
      · rw [dite_eq_right h2]
        by_cases h3 : i.val < totalLen ((φ :: ψ :: Γ).map SigmaB1.bound) n
        · have hsub : i.val - (φ.bound.evalClosed n + ψ.bound.evalClosed n) <
              totalLen (Γ.map SigmaB1.bound) n := by
            change i.val < φ.bound.evalClosed n +
              (ψ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) at h3
            omega
          have hL : (⟨i.val, by
              change i.val < (ψ.bound.evalClosed n +
                (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n)) + totalLen L n
              change i.val < φ.bound.evalClosed n +
                (ψ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) at h3
              omega⟩ : Fin (totalLen ((ψ :: φ :: Γ).map SigmaB1.bound) n + totalLen L n)) =
              Fin.castAdd (totalLen L n)
                (Fin.natAdd (ψ.bound.evalClosed n)
                  (Fin.natAdd (φ.bound.evalClosed n)
                    ⟨i.val - (φ.bound.evalClosed n + ψ.bound.evalClosed n), hsub⟩)) :=
            Fin.ext (by dsimp; omega)
          have hR : i = Fin.castAdd (totalLen L n)
              (Fin.natAdd (φ.bound.evalClosed n)
                (Fin.natAdd (ψ.bound.evalClosed n)
                  ⟨i.val - (φ.bound.evalClosed n + ψ.bound.evalClosed n), hsub⟩)) :=
            Fin.ext (by dsimp; omega)
          rw [hL, Fin.append_left]
          conv_rhs => rw [hR, Fin.append_left]
          dsimp only [W']
          rw [Fin.append_right, Fin.append_right]
        · have hsub : i.val - totalLen ((φ :: ψ :: Γ).map SigmaB1.bound) n < totalLen L n := by
            have := i.isLt; omega
          have hL : (⟨i.val, by
              have := i.isLt
              change i.val < (φ.bound.evalClosed n +
                (ψ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n)) + totalLen L n at this
              change i.val < (ψ.bound.evalClosed n +
                (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n)) + totalLen L n
              omega⟩ : Fin (totalLen ((ψ :: φ :: Γ).map SigmaB1.bound) n + totalLen L n)) =
              Fin.natAdd (totalLen ((ψ :: φ :: Γ).map SigmaB1.bound) n)
                ⟨i.val - totalLen ((φ :: ψ :: Γ).map SigmaB1.bound) n, hsub⟩ := by
            apply Fin.ext
            change i.val = (ψ.bound.evalClosed n +
              (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n)) +
              (i.val - (φ.bound.evalClosed n +
                (ψ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n)))
            change ¬ i.val < φ.bound.evalClosed n +
              (ψ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) at h3
            omega
          have hR : i = Fin.natAdd (totalLen ((φ :: ψ :: Γ).map SigmaB1.bound) n)
              ⟨i.val - totalLen ((φ :: ψ :: Γ).map SigmaB1.bound) n, hsub⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hL, Fin.append_right]
          conv_rhs => rw [hR, Fin.append_right]
  dsimp only [C]
  rw [Circuit.eval_comp, hW']
  refine hsat0 n W' X ?_
  simp only [W', anteSat_cons_append]
  exact ⟨hΓ.2.1, hΓ.1, hΓ.2.2⟩

private theorem witness_exchangeR {L : List (NumTerm 0)} {k : ℕ} {Γ Δ : List (SigmaB1 L)}
    (φ ψ : SigmaB1 L) (ih : SequentWitness k Γ (φ :: ψ :: Δ)) :
    SequentWitness k Γ (ψ :: φ :: Δ) := by
  obtain ⟨c, C0, hU0, hd0, hsat0⟩ := ih
  let w (n : ℕ) : Circuit Boolean.signature
      (totalLen ((φ :: ψ :: Δ).map SigmaB1.bound) n)
      (totalLen ((ψ :: φ :: Δ).map SigmaB1.bound) n) :=
    Circuit.wiring Boolean.signature fun i =>
      let bφ := φ.bound.evalClosed n
      let bψ := ψ.bound.evalClosed n
      if h1 : i.val < bψ then
        ⟨bφ + i.val, by
          change bφ + i.val < bφ + (bψ + totalLen (Δ.map SigmaB1.bound) n)
          omega⟩
      else if h2 : i.val < bψ + bφ then
        ⟨i.val - bψ, by
          change i.val - bψ < bφ + (bψ + totalLen (Δ.map SigmaB1.bound) n)
          omega⟩
      else
        ⟨i.val, by
          have := i.isLt
          change i.val < bψ + (bφ + totalLen (Δ.map SigmaB1.bound) n) at this
          change i.val < bφ + (bψ + totalLen (Δ.map SigmaB1.bound) n)
          omega⟩
  let C (n : ℕ) := (w n).comp (C0 n)
  have hwU : ComputableInPolyTime (fun n => (w n).code) encUnary Boolean.encCode := by
    let outFn (n : ℕ) := totalLen ((ψ :: φ :: Δ).map SigmaB1.bound) n
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outFn))
    have hval := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outFn))
    have hbφ := φ.bound.computableInPolyTime_evalClosed.comp hfst
    have hbψ := ψ.bound.computableInPolyTime_evalClosed.comp hfst
    have hcond1 := ComputableInPolyTime.unary_lt' hval hbψ
    have hcond2 := ComputableInPolyTime.unary_lt' hval (ComputableInPolyTime.unary_add' hbψ hbφ)
    have hb1 := ComputableInPolyTime.unary_add' hbφ hval
    have hb2 := ComputableInPolyTime.unary_sub' hval hbψ
    have hidx : ComputableInPolyTime
        (fun q : Σ n, Fin (outFn n) =>
          (if h1 : q.2.val < ψ.bound.evalClosed q.1 then
            (⟨φ.bound.evalClosed q.1 + q.2.val, by
              change φ.bound.evalClosed q.1 + q.2.val <
                φ.bound.evalClosed q.1 +
                  (ψ.bound.evalClosed q.1 + totalLen (Δ.map SigmaB1.bound) q.1)
              omega⟩ : Fin (totalLen ((φ :: ψ :: Δ).map SigmaB1.bound) q.1))
          else if h2 : q.2.val < ψ.bound.evalClosed q.1 + φ.bound.evalClosed q.1 then
            ⟨q.2.val - ψ.bound.evalClosed q.1, by
              change q.2.val - ψ.bound.evalClosed q.1 <
                φ.bound.evalClosed q.1 +
                  (ψ.bound.evalClosed q.1 + totalLen (Δ.map SigmaB1.bound) q.1)
              omega⟩
          else
            ⟨q.2.val, by
              have := q.2.isLt
              change q.2.val < ψ.bound.evalClosed q.1 +
                (φ.bound.evalClosed q.1 + totalLen (Δ.map SigmaB1.bound) q.1) at this
              change q.2.val < φ.bound.evalClosed q.1 +
                (ψ.bound.evalClosed q.1 + totalLen (Δ.map SigmaB1.bound) q.1)
              omega⟩).val)
        (Circuit.encWithFinUnary encUnary outFn) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (computableInPolyTime_congr_fun (hcond1.ite hb1 (hcond2.ite hb2 hval)) fun q => by
          by_cases h1 : q.2.val < ψ.bound.evalClosed q.1
          · simp [h1]
          · by_cases h2 : q.2.val < ψ.bound.evalClosed q.1 + φ.bound.evalClosed q.1 <;>
              simp [h1, h2])
    exact Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_totalLen ((ψ :: φ :: Δ).map SigmaB1.bound)) hidx
  refine ⟨c, C,
    Circuit.computableInPolyTime_code_comp (computableInPolyTime_sequentInLen Γ) hwU hU0,
    fun n => (Circuit.depth_comp_le (w n) (C0 n)).trans (by simp [w, hd0 n]),
    fun n W X hΓ => ?_⟩
  let V := (C0 n).eval Boolean.interpretation (Fin.append W X)
  have hV : SuccSat n X (φ :: ψ :: Δ) V := hsat0 n W X hΓ
  have hev1 : (fun i : Fin (ψ.bound.evalClosed n) =>
      (C n).eval Boolean.interpretation (Fin.append W X) (Fin.castAdd _ i)) =
      fun i => V (Fin.natAdd (φ.bound.evalClosed n) (Fin.castAdd _ i)) := by
    funext i
    dsimp only [C, V]
    rw [Circuit.eval_comp, eval_wiring_apply]
    simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte]
    rfl
  have hev2 : (fun i : Fin (φ.bound.evalClosed n) =>
      (C n).eval Boolean.interpretation (Fin.append W X)
        (Fin.natAdd (ψ.bound.evalClosed n) (Fin.castAdd _ i))) =
      fun i => V (Fin.castAdd _ i) := by
    funext i
    dsimp only [C, V]
    rw [Circuit.eval_comp, eval_wiring_apply]
    have h1 : ¬ ψ.bound.evalClosed n + i.val < ψ.bound.evalClosed n := by omega
    have h2 : ψ.bound.evalClosed n + i.val <
        ψ.bound.evalClosed n + φ.bound.evalClosed n := by have := i.isLt; omega
    simp only [Fin.val_natAdd, Fin.val_castAdd, h1, h2, ↓reduceDIte]
    exact congrArg V (Fin.ext (by dsimp; omega))
  have hev3 : (fun i : Fin (totalLen (Δ.map SigmaB1.bound) n) =>
      (C n).eval Boolean.interpretation (Fin.append W X)
        (Fin.natAdd (ψ.bound.evalClosed n) (Fin.natAdd (φ.bound.evalClosed n) i))) =
      fun i => V (Fin.natAdd (φ.bound.evalClosed n) (Fin.natAdd (ψ.bound.evalClosed n) i)) := by
    funext i
    dsimp only [C, V]
    rw [Circuit.eval_comp, eval_wiring_apply]
    have h1 : ¬ ψ.bound.evalClosed n + (φ.bound.evalClosed n + i.val) <
        ψ.bound.evalClosed n := by omega
    have h2 : ¬ ψ.bound.evalClosed n + (φ.bound.evalClosed n + i.val) <
        ψ.bound.evalClosed n + φ.bound.evalClosed n := by omega
    simp only [Fin.val_natAdd, h1, h2, ↓reduceDIte]
    exact congrArg V (Fin.ext (by dsimp; omega))
  simp only [SuccSat] at hV ⊢
  rw [hev1, hev2, hev3]
  rcases hV with hφ | hψ | hΔ
  · exact Or.inr (Or.inl hφ)
  · exact Or.inl hψ
  · exact Or.inr (Or.inr hΔ)

private theorem witness_contractL {L : List (NumTerm 0)} {k : ℕ} {Γ Δ : List (SigmaB1 L)}
    (φ : SigmaB1 L) (ih : SequentWitness k (φ :: φ :: Γ) Δ) :
    SequentWitness k (φ :: Γ) Δ := by
  obtain ⟨c, C0, hU0, hd0, hsat0⟩ := ih
  let w (n : ℕ) : Circuit Boolean.signature
      (totalLen ((φ :: Γ).map SigmaB1.bound) n + totalLen L n)
      (totalLen ((φ :: φ :: Γ).map SigmaB1.bound) n + totalLen L n) :=
    Circuit.wiring Boolean.signature fun i =>
      let bφ := φ.bound.evalClosed n
      if h1 : i.val < bφ then
        ⟨i.val, by
          change i.val < (bφ + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n
          omega⟩
      else
        ⟨i.val - bφ, by
          have := i.isLt
          change i.val < (bφ + (bφ + totalLen (Γ.map SigmaB1.bound) n)) + totalLen L n at this
          change i.val - bφ < (bφ + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n
          omega⟩
  let C (n : ℕ) := (C0 n).comp (w n)
  have hwU : ComputableInPolyTime (fun n => (w n).code) encUnary Boolean.encCode := by
    let outFn (n : ℕ) := totalLen ((φ :: φ :: Γ).map SigmaB1.bound) n + totalLen L n
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outFn))
    have hval := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outFn))
    have hbφ := φ.bound.computableInPolyTime_evalClosed.comp hfst
    have hcond := ComputableInPolyTime.unary_lt' hval hbφ
    have hsub := ComputableInPolyTime.unary_sub' hval hbφ
    have hidx : ComputableInPolyTime
        (fun q : Σ n, Fin (outFn n) =>
          (if h1 : q.2.val < φ.bound.evalClosed q.1 then
            (⟨q.2.val, by
              change q.2.val <
                (φ.bound.evalClosed q.1 + totalLen (Γ.map SigmaB1.bound) q.1) + totalLen L q.1
              omega⟩ : Fin (totalLen ((φ :: Γ).map SigmaB1.bound) q.1 + totalLen L q.1))
          else
            ⟨q.2.val - φ.bound.evalClosed q.1, by
              have := q.2.isLt
              change q.2.val <
                (φ.bound.evalClosed q.1 +
                  (φ.bound.evalClosed q.1 + totalLen (Γ.map SigmaB1.bound) q.1)) +
                  totalLen L q.1 at this
              change q.2.val - φ.bound.evalClosed q.1 <
                (φ.bound.evalClosed q.1 + totalLen (Γ.map SigmaB1.bound) q.1) + totalLen L q.1
              omega⟩).val)
        (Circuit.encWithFinUnary encUnary outFn) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (computableInPolyTime_congr_fun (hcond.ite hval hsub) fun q => by
          by_cases h1 : q.2.val < φ.bound.evalClosed q.1 <;> simp [h1])
    exact Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_sequentInLen_unary (φ :: φ :: Γ)) hidx
  refine ⟨c, C,
    Circuit.computableInPolyTime_code_comp (computableInPolyTime_sequentInLen (φ :: Γ)) hU0 hwU,
    fun n => (Circuit.depth_comp_le (C0 n) (w n)).trans (by simp [w, hd0 n]),
    fun n W X hΓ => ?_⟩
  let wφ : BitString (φ.bound.evalClosed n) := fun i => W (Fin.castAdd _ i)
  let W' : BitString (totalLen ((φ :: φ :: Γ).map SigmaB1.bound) n) := Fin.append wφ W
  have hW' : (w n).eval Boolean.interpretation (Fin.append W X) = Fin.append W' X := by
    funext i
    rw [eval_wiring_apply]
    dsimp only
    by_cases h1 : i.val < φ.bound.evalClosed n
    · rw [dite_eq_left h1]
      have hL : (⟨i.val, by
          change i.val < (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n
          omega⟩ : Fin (totalLen ((φ :: Γ).map SigmaB1.bound) n + totalLen L n)) =
          Fin.castAdd (totalLen L n) (Fin.castAdd _ ⟨i.val, h1⟩) := Fin.ext rfl
      have hR : i = Fin.castAdd (totalLen L n) (Fin.castAdd _ ⟨i.val, h1⟩) := Fin.ext rfl
      rw [hL, Fin.append_left]
      conv_rhs => rw [hR, Fin.append_left]
      dsimp only [W']
      rw [Fin.append_left]
    · rw [dite_eq_right h1]
      by_cases h2 : i.val < totalLen ((φ :: φ :: Γ).map SigmaB1.bound) n
      · have hsub : i.val - φ.bound.evalClosed n < totalLen ((φ :: Γ).map SigmaB1.bound) n := by
          change i.val < φ.bound.evalClosed n +
            (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) at h2
          change i.val - φ.bound.evalClosed n <
            φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n
          omega
        have hL : (⟨i.val - φ.bound.evalClosed n, by
            have := i.isLt
            change i.val < (φ.bound.evalClosed n +
              (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n)) + totalLen L n at this
            change i.val - φ.bound.evalClosed n <
              (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n
            omega⟩ : Fin (totalLen ((φ :: Γ).map SigmaB1.bound) n + totalLen L n)) =
            Fin.castAdd (totalLen L n) ⟨i.val - φ.bound.evalClosed n, hsub⟩ := Fin.ext rfl
        have hR : i = Fin.castAdd (totalLen L n)
            (Fin.natAdd (φ.bound.evalClosed n) ⟨i.val - φ.bound.evalClosed n, hsub⟩) :=
          Fin.ext (by dsimp; omega)
        rw [hL, Fin.append_left]
        conv_rhs => rw [hR, Fin.append_left]
        dsimp only [W']
        rw [Fin.append_right]
      · have hsub : i.val - totalLen ((φ :: φ :: Γ).map SigmaB1.bound) n < totalLen L n := by
          have := i.isLt; omega
        have hL : (⟨i.val - φ.bound.evalClosed n, by
            have := i.isLt
            change i.val < (φ.bound.evalClosed n +
              (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n)) + totalLen L n at this
            change i.val - φ.bound.evalClosed n <
              (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n
            omega⟩ : Fin (totalLen ((φ :: Γ).map SigmaB1.bound) n + totalLen L n)) =
            Fin.natAdd (totalLen ((φ :: Γ).map SigmaB1.bound) n)
              ⟨i.val - totalLen ((φ :: φ :: Γ).map SigmaB1.bound) n, hsub⟩ := by
          apply Fin.ext
          change i.val - φ.bound.evalClosed n =
            (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) +
            (i.val - (φ.bound.evalClosed n +
              (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n)))
          change ¬ i.val < φ.bound.evalClosed n +
            (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) at h2
          omega
        have hR : i = Fin.natAdd (totalLen ((φ :: φ :: Γ).map SigmaB1.bound) n)
            ⟨i.val - totalLen ((φ :: φ :: Γ).map SigmaB1.bound) n, hsub⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hL, Fin.append_right]
        conv_rhs => rw [hR, Fin.append_right]
  dsimp only [C]
  rw [Circuit.eval_comp, hW']
  refine hsat0 n W' X ?_
  simp only [W', anteSat_cons_append]
  exact ⟨hΓ.1, hΓ⟩

private theorem witness_contractR {L : List (NumTerm 0)} {k : ℕ} {Γ Δ : List (SigmaB1 L)}
    (φ : SigmaB1 L) (ih : SequentWitness k Γ (φ :: φ :: Δ)) :
    SequentWitness (max k 1) Γ (φ :: Δ) := by
  obtain ⟨c, C0, hU0, hd0, hsat0⟩ := ih
  let inLen (n : ℕ) := totalLen (Γ.map SigmaB1.bound) n + totalLen L n
  let outLen (n : ℕ) := totalLen ((φ :: Δ).map SigmaB1.bound) n
  let projV1 (n : ℕ) : Circuit Boolean.signature
      (totalLen ((φ :: φ :: Δ).map SigmaB1.bound) n) (φ.bound.evalClosed n) :=
    Circuit.wiring Boolean.signature fun i => Fin.castAdd _ i
  let sel (n : ℕ) : Circuit Boolean.signature (inLen n) 1 :=
    (φ.matrix.toCircuit n Fin.elim0).comp (((projV1 n).comp (C0 n)).append (projCtxWiring Γ n))
  let w1 (n : ℕ) : Circuit Boolean.signature
      (totalLen ((φ :: φ :: Δ).map SigmaB1.bound) n) (outLen n) :=
    Circuit.wiring Boolean.signature fun i =>
      if h : i.val < φ.bound.evalClosed n then
        ⟨i.val, by
          change i.val < φ.bound.evalClosed n +
            (φ.bound.evalClosed n + totalLen (Δ.map SigmaB1.bound) n)
          omega⟩
      else
        ⟨i.val + φ.bound.evalClosed n, by
          have := i.isLt
          change i.val < φ.bound.evalClosed n + totalLen (Δ.map SigmaB1.bound) n at this
          change i.val + φ.bound.evalClosed n < φ.bound.evalClosed n +
            (φ.bound.evalClosed n + totalLen (Δ.map SigmaB1.bound) n)
          omega⟩
  let w2 (n : ℕ) : Circuit Boolean.signature
      (totalLen ((φ :: φ :: Δ).map SigmaB1.bound) n) (outLen n) :=
    Circuit.wiring Boolean.signature fun i =>
      ⟨φ.bound.evalClosed n + i.val, by
        have := i.isLt
        change i.val < φ.bound.evalClosed n + totalLen (Δ.map SigmaB1.bound) n at this
        change φ.bound.evalClosed n + i.val < φ.bound.evalClosed n +
          (φ.bound.evalClosed n + totalLen (Δ.map SigmaB1.bound) n)
        omega⟩
  let opt1 (n : ℕ) := (w1 n).comp (C0 n)
  let opt2 (n : ℕ) := (w2 n).comp (C0 n)
  let C (n : ℕ) := muxSelect (sel n) (opt1 n) (opt2 n)
  have hin := computableInPolyTime_sequentInLen Γ
  have hselU : ComputableInPolyTime (fun n => (sel n).code) encUnary Boolean.encCode := by
    have hφC : ComputableInPolyTime (fun n => (φ.matrix.toCircuit n Fin.elim0).code)
        encUnary Boolean.encCode :=
      computableInPolyTime_congr_fun
        (φ.matrix.computableInPolyTime_code_toCircuit (α := ℕ) (enc := encUnary)
          (n := id) (ρ := Fin.elim0) ComputableInPolyTime.id' (fun i => i.elim0))
        fun n => by congr 2; funext i; exact i.elim0
    have hp1U : ComputableInPolyTime (fun n => (projV1 n).code) encUnary Boolean.encCode :=
      Circuit.computableInPolyTime_code_wiring φ.bound.computableInPolyTime_evalClosed
        (Circuit.computableInPolyTime_withFinUnary_val_binary
          (ComputableInPolyTime.id' (encIn :=
            Circuit.encWithFinUnary encUnary (fun n => φ.bound.evalClosed n))))
    exact Circuit.computableInPolyTime_code_comp hin hφC
      (Circuit.computableInPolyTime_code_append hin
        (Circuit.computableInPolyTime_code_comp hin hp1U hU0)
        (computableInPolyTime_code_projCtxWiring Γ))
  have hw1U : ComputableInPolyTime (fun n => (w1 n).code) encUnary Boolean.encCode := by
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outLen))
    have hval := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outLen))
    have hbφ := φ.bound.computableInPolyTime_evalClosed.comp hfst
    have hcond := ComputableInPolyTime.unary_lt' hval hbφ
    have hidx : ComputableInPolyTime
        (fun q : Σ n, Fin (outLen n) =>
          (if h : q.2.val < φ.bound.evalClosed q.1 then
            (⟨q.2.val, by
              change q.2.val < φ.bound.evalClosed q.1 +
                (φ.bound.evalClosed q.1 + totalLen (Δ.map SigmaB1.bound) q.1)
              omega⟩ : Fin (totalLen ((φ :: φ :: Δ).map SigmaB1.bound) q.1))
          else
            ⟨q.2.val + φ.bound.evalClosed q.1, by
              have := q.2.isLt
              change q.2.val < φ.bound.evalClosed q.1 +
                totalLen (Δ.map SigmaB1.bound) q.1 at this
              change q.2.val + φ.bound.evalClosed q.1 < φ.bound.evalClosed q.1 +
                (φ.bound.evalClosed q.1 + totalLen (Δ.map SigmaB1.bound) q.1)
              omega⟩).val)
        (Circuit.encWithFinUnary encUnary outLen) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (computableInPolyTime_congr_fun
          (hcond.ite hval (ComputableInPolyTime.unary_add' hval hbφ)) fun q => by
            by_cases h : q.2.val < φ.bound.evalClosed q.1 <;> simp [h])
    exact Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_totalLen ((φ :: Δ).map SigmaB1.bound)) hidx
  have hw2U : ComputableInPolyTime (fun n => (w2 n).code) encUnary Boolean.encCode := by
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outLen))
    have hval := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outLen))
    exact Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_totalLen ((φ :: Δ).map SigmaB1.bound))
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (φ.bound.computableInPolyTime_evalClosed.comp hfst) hval))
  have hU : ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode :=
    computableInPolyTime_code_muxSelect hin
      (computableInPolyTime_totalLen ((φ :: Δ).map SigmaB1.bound)) hselU
      (Circuit.computableInPolyTime_code_comp hin hw1U hU0)
      (Circuit.computableInPolyTime_code_comp hin hw2U hU0)
  obtain ⟨cφ, hcφ⟩ := φ.matrix.depth_toCircuit_le (B := fun _ => 0) (PolynomiallyBounded.const 0)
  refine ⟨3 + cφ + c, C, hU, fun n => ?_, fun n W X hΓ => ?_⟩
  · have hdm := depth_muxSelect_le (sel n) (opt1 n) (opt2 n)
    have hdsel : (sel n).depth ≤ cφ * (Nat.log 2 n + 1) + (C0 n).depth := by
      have h1 := Circuit.depth_comp_le (φ.matrix.toCircuit n Fin.elim0)
        (((projV1 n).comp (C0 n)).append (projCtxWiring Γ n))
      have h2 := Circuit.depth_append_le ((projV1 n).comp (C0 n)) (projCtxWiring Γ n)
      have h3 := Circuit.depth_comp_le (projV1 n) (C0 n)
      have h4 := hcφ n Fin.elim0 (fun i => i.elim0)
      have hp1 : (projV1 n).depth = 0 := Circuit.depth_wiring _
      have hpX : (projCtxWiring Γ n).depth = 0 := Circuit.depth_wiring _
      rw [hp1, Nat.zero_add] at h3
      rw [hpX, max_eq_left (Nat.zero_le _)] at h2
      dsimp only [sel]
      omega
    have hd1 : (opt1 n).depth ≤ (C0 n).depth :=
      (Circuit.depth_comp_le (w1 n) (C0 n)).trans (by simp [w1])
    have hd2 : (opt2 n).depth ≤ (C0 n).depth :=
      (Circuit.depth_comp_le (w2 n) (C0 n)).trans (by simp [w2])
    have hC0 := (hd0 n).trans (Nat.mul_le_mul_left c (pow_log_mono (le_max_left k 1)))
    have hlog : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ max k 1 := by
      simpa only [pow_one] using pow_log_mono (n := n) (le_max_right k 1)
    have hpow : 1 ≤ (Nat.log 2 n + 1) ^ max k 1 := Nat.one_le_pow _ _ (by omega)
    have hmax : max (sel n).depth (max (opt1 n).depth (opt2 n).depth) ≤
        cφ * (Nat.log 2 n + 1) + (C0 n).depth :=
      max_le hdsel (max_le (hd1.trans (Nat.le_add_left _ _)) (hd2.trans (Nat.le_add_left _ _)))
    have hle : (C n).depth ≤ 3 + (cφ * (Nat.log 2 n + 1) + (C0 n).depth) :=
      hdm.trans (Nat.add_le_add_left hmax 3)
    nlinarith
  · let V := (C0 n).eval Boolean.interpretation (Fin.append W X)
    have hV : SuccSat n X (φ :: φ :: Δ) V := hsat0 n W X hΓ
    have hselEval : (sel n).eval Boolean.interpretation (Fin.append W X) 0 =
        φ.matrix.eval n Fin.elim0 (Fin.append (fun i => V (Fin.castAdd _ i)) X) := by
      dsimp only [sel, V]
      rw [Circuit.eval_comp, SigmaB0.eval_toCircuit]
      congr 1
      funext i
      rw [Circuit.eval_append]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · rw [Fin.append_left, Fin.append_left, Circuit.eval_comp, eval_wiring_apply]
      · rw [Fin.append_right, Fin.append_right, eval_projCtxWiring]
    cases hcond : φ.matrix.eval n Fin.elim0 (Fin.append (fun i => V (Fin.castAdd _ i)) X)
    · have hres : (C n).eval Boolean.interpretation (Fin.append W X) =
          fun i => V (Fin.natAdd (φ.bound.evalClosed n) i) := by
        funext i
        dsimp only [C, opt2, V]
        rw [eval_muxSelect, hselEval, hcond]
        simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_comp]
        rw [eval_wiring_apply]
        rfl
      rw [hres]
      rcases hV with h1 | hrest
      · rw [hcond] at h1; cases h1
      · exact hrest
    · refine Or.inl ?_
      have hhead : (fun i : Fin (φ.bound.evalClosed n) =>
          (C n).eval Boolean.interpretation (Fin.append W X) (Fin.castAdd _ i)) =
          fun i => V (Fin.castAdd _ i) := by
        funext i
        dsimp only [C, opt1, V]
        rw [eval_muxSelect, hselEval, hcond]
        simp only [↓reduceIte, Circuit.eval_comp]
        rw [eval_wiring_apply]
        simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte]
        rfl
      rw [hhead]
      exact hcond

private theorem witness_cut {L : List (NumTerm 0)} {k₁ k₂ : ℕ} {Γ Δ : List (SigmaB1 L)}
    (φ : SigmaB1 L) (ih₁ : SequentWitness k₁ Γ (φ :: Δ)) (ih₂ : SequentWitness k₂ (φ :: Γ) Δ) :
    SequentWitness (max (max k₁ k₂) 1) Γ Δ := by
  obtain ⟨c₁, C₁, hU₁, hd₁, hsat₁⟩ := ih₁
  obtain ⟨c₂, C₂, hU₂, hd₂, hsat₂⟩ := ih₂
  let inLen (n : ℕ) := totalLen (Γ.map SigmaB1.bound) n + totalLen L n
  let outLen (n : ℕ) := totalLen (Δ.map SigmaB1.bound) n
  let projVφ (n : ℕ) : Circuit Boolean.signature
      (totalLen ((φ :: Δ).map SigmaB1.bound) n) (φ.bound.evalClosed n) :=
    Circuit.wiring Boolean.signature fun i => Fin.castAdd _ i
  let projVΔ (n : ℕ) : Circuit Boolean.signature
      (totalLen ((φ :: Δ).map SigmaB1.bound) n) (outLen n) :=
    Circuit.wiring Boolean.signature fun i => Fin.natAdd (φ.bound.evalClosed n) i
  let assocW (n : ℕ) : Circuit Boolean.signature
      (φ.bound.evalClosed n + inLen n)
      (totalLen ((φ :: Γ).map SigmaB1.bound) n + totalLen L n) :=
    Circuit.wiring Boolean.signature fun i =>
      Fin.cast (Nat.add_assoc (φ.bound.evalClosed n) _ _) i
  let sel (n : ℕ) : Circuit Boolean.signature (inLen n) 1 :=
    (φ.matrix.toCircuit n Fin.elim0).comp (((projVφ n).comp (C₁ n)).append (projCtxWiring Γ n))
  let opt1 (n : ℕ) : Circuit Boolean.signature (inLen n) (outLen n) :=
    (C₂ n).comp ((assocW n).comp (((projVφ n).comp (C₁ n)).append (Circuit.id _ (inLen n))))
  let opt2 (n : ℕ) : Circuit Boolean.signature (inLen n) (outLen n) :=
    (projVΔ n).comp (C₁ n)
  let C (n : ℕ) := muxSelect (sel n) (opt1 n) (opt2 n)
  have hin := computableInPolyTime_sequentInLen Γ
  have hpφU : ComputableInPolyTime (fun n => (projVφ n).code) encUnary Boolean.encCode :=
    Circuit.computableInPolyTime_code_wiring φ.bound.computableInPolyTime_evalClosed
      (Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn :=
          Circuit.encWithFinUnary encUnary (fun n => φ.bound.evalClosed n))))
  have hpΔU : ComputableInPolyTime (fun n => (projVΔ n).code) encUnary Boolean.encCode := by
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outLen))
    have hval := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outLen))
    exact Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_totalLen (Δ.map SigmaB1.bound))
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (φ.bound.computableInPolyTime_evalClosed.comp hfst) hval))
  have hselU : ComputableInPolyTime (fun n => (sel n).code) encUnary Boolean.encCode := by
    have hφC : ComputableInPolyTime (fun n => (φ.matrix.toCircuit n Fin.elim0).code)
        encUnary Boolean.encCode :=
      computableInPolyTime_congr_fun
        (φ.matrix.computableInPolyTime_code_toCircuit (α := ℕ) (enc := encUnary)
          (n := id) (ρ := Fin.elim0) ComputableInPolyTime.id' (fun i => i.elim0))
        fun n => by congr 2; funext i; exact i.elim0
    exact Circuit.computableInPolyTime_code_comp hin hφC
      (Circuit.computableInPolyTime_code_append hin
        (Circuit.computableInPolyTime_code_comp hin hpφU hU₁)
        (computableInPolyTime_code_projCtxWiring Γ))
  have hassocU : ComputableInPolyTime (fun n => (assocW n).code) encUnary Boolean.encCode :=
    Circuit.computableInPolyTime_code_wiring (computableInPolyTime_sequentInLen_unary (φ :: Γ))
      (Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn :=
          Circuit.encWithFinUnary encUnary
            (fun n => totalLen ((φ :: Γ).map SigmaB1.bound) n + totalLen L n))))
  have hopt1U : ComputableInPolyTime (fun n => (opt1 n).code) encUnary Boolean.encCode :=
    Circuit.computableInPolyTime_code_comp hin hU₂
      (Circuit.computableInPolyTime_code_comp hin hassocU
        (Circuit.computableInPolyTime_code_append hin
          (Circuit.computableInPolyTime_code_comp hin hpφU hU₁)
          (Circuit.computableInPolyTime_code_id (computableInPolyTime_sequentInLen_unary Γ))))
  have hopt2U : ComputableInPolyTime (fun n => (opt2 n).code) encUnary Boolean.encCode :=
    Circuit.computableInPolyTime_code_comp hin hpΔU hU₁
  have hU : ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode :=
    computableInPolyTime_code_muxSelect hin
      (computableInPolyTime_totalLen (Δ.map SigmaB1.bound)) hselU hopt1U hopt2U
  obtain ⟨cφ, hcφ⟩ := φ.matrix.depth_toCircuit_le (B := fun _ => 0) (PolynomiallyBounded.const 0)
  refine ⟨3 + cφ + c₁ + c₂, C, hU, fun n => ?_, fun n W X hΓ => ?_⟩
  · have hdm := depth_muxSelect_le (sel n) (opt1 n) (opt2 n)
    have hdsel : (sel n).depth ≤ cφ * (Nat.log 2 n + 1) + (C₁ n).depth := by
      have h1 := Circuit.depth_comp_le (φ.matrix.toCircuit n Fin.elim0)
        (((projVφ n).comp (C₁ n)).append (projCtxWiring Γ n))
      have h2 := Circuit.depth_append_le ((projVφ n).comp (C₁ n)) (projCtxWiring Γ n)
      have h3 := Circuit.depth_comp_le (projVφ n) (C₁ n)
      have h4 := hcφ n Fin.elim0 (fun i => i.elim0)
      have hp1 : (projVφ n).depth = 0 := Circuit.depth_wiring _
      have hpX : (projCtxWiring Γ n).depth = 0 := Circuit.depth_wiring _
      rw [hp1, Nat.zero_add] at h3
      rw [hpX, max_eq_left (Nat.zero_le _)] at h2
      dsimp only [sel]
      omega
    have hd1 : (opt1 n).depth ≤ (C₂ n).depth + (C₁ n).depth := by
      have h1 := Circuit.depth_comp_le (C₂ n)
        ((assocW n).comp (((projVφ n).comp (C₁ n)).append (Circuit.id _ (inLen n))))
      have h2 := Circuit.depth_comp_le (assocW n)
        (((projVφ n).comp (C₁ n)).append (Circuit.id _ (inLen n)))
      have h3 := Circuit.depth_append_le ((projVφ n).comp (C₁ n)) (Circuit.id _ (inLen n))
      have h4 := Circuit.depth_comp_le (projVφ n) (C₁ n)
      have ha : (assocW n).depth = 0 := Circuit.depth_wiring _
      have hp1 : (projVφ n).depth = 0 := Circuit.depth_wiring _
      rw [ha, Nat.zero_add] at h2
      rw [depth_id_eq, max_eq_left (Nat.zero_le _)] at h3
      rw [hp1, Nat.zero_add] at h4
      dsimp only [opt1]
      omega
    have hd2 : (opt2 n).depth ≤ (C₁ n).depth :=
      (Circuit.depth_comp_le (projVΔ n) (C₁ n)).trans (by simp [projVΔ])
    have hC1 := (hd₁ n).trans
      (Nat.mul_le_mul_left c₁ (pow_log_mono ((le_max_left k₁ k₂).trans (le_max_left _ 1))))
    have hC2 := (hd₂ n).trans
      (Nat.mul_le_mul_left c₂ (pow_log_mono ((le_max_right k₁ k₂).trans (le_max_left _ 1))))
    have hlog : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ max (max k₁ k₂) 1 := by
      simpa only [pow_one] using pow_log_mono (n := n) (le_max_right (max k₁ k₂) 1)
    have hpow : 1 ≤ (Nat.log 2 n + 1) ^ max (max k₁ k₂) 1 := Nat.one_le_pow _ _ (by omega)
    have hmax : max (sel n).depth (max (opt1 n).depth (opt2 n).depth) ≤
        cφ * (Nat.log 2 n + 1) + (C₁ n).depth + (C₂ n).depth :=
      max_le (hdsel.trans (Nat.le_add_right _ _))
        (max_le (by omega) (by omega))
    have hle : (C n).depth ≤ 3 + (cφ * (Nat.log 2 n + 1) + (C₁ n).depth + (C₂ n).depth) :=
      hdm.trans (Nat.add_le_add_left hmax 3)
    nlinarith
  · let V := (C₁ n).eval Boolean.interpretation (Fin.append W X)
    let vφ : BitString (φ.bound.evalClosed n) := fun i => V (Fin.castAdd _ i)
    let vΔ : BitString (outLen n) := fun i => V (Fin.natAdd _ i)
    have hV : SuccSat n X (φ :: Δ) V := hsat₁ n W X hΓ
    have hselEval : (sel n).eval Boolean.interpretation (Fin.append W X) 0 =
        φ.matrix.eval n Fin.elim0 (Fin.append vφ X) := by
      dsimp only [sel, vφ, V]
      rw [Circuit.eval_comp, SigmaB0.eval_toCircuit]
      congr 1
      funext i
      rw [Circuit.eval_append]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · rw [Fin.append_left, Fin.append_left, Circuit.eval_comp, eval_wiring_apply]
      · rw [Fin.append_right, Fin.append_right, eval_projCtxWiring]
    cases hcond : φ.matrix.eval n Fin.elim0 (Fin.append vφ X)
    · have hres : (C n).eval Boolean.interpretation (Fin.append W X) = vΔ := by
        funext i
        dsimp only [C, opt2, vΔ, V]
        rw [eval_muxSelect, hselEval, hcond]
        simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_comp]
        rw [eval_wiring_apply]
      rw [hres]
      rcases hV with h1 | h2
      · rw [hcond] at h1; cases h1
      · exact h2
    · have hres : (C n).eval Boolean.interpretation (Fin.append W X) =
          (C₂ n).eval Boolean.interpretation (Fin.append (Fin.append vφ W) X) := by
        funext i
        dsimp only [C, opt1]
        rw [eval_muxSelect, hselEval, hcond]
        simp only [↓reduceIte, Circuit.eval_comp]
        congr 1
        funext j
        rw [eval_wiring_apply, Circuit.eval_append]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a
          · have hcast : Fin.cast (Nat.add_assoc (φ.bound.evalClosed n)
                (totalLen (Γ.map SigmaB1.bound) n) (totalLen L n))
                (Fin.castAdd (totalLen L n)
                  (Fin.castAdd (totalLen (Γ.map SigmaB1.bound) n) a1)) =
                Fin.castAdd (inLen n) a1 := Fin.ext rfl
            rw [hcast, Fin.append_left, Fin.append_left, Fin.append_left, Circuit.eval_comp,
              eval_wiring_apply]
          · have hcast : Fin.cast (Nat.add_assoc (φ.bound.evalClosed n)
                (totalLen (Γ.map SigmaB1.bound) n) (totalLen L n))
                (Fin.castAdd (totalLen L n) (Fin.natAdd (φ.bound.evalClosed n) a2)) =
                Fin.natAdd (φ.bound.evalClosed n) (Fin.castAdd (totalLen L n) a2) := Fin.ext rfl
            rw [hcast, Fin.append_right, eval_id_apply, Fin.append_left, Fin.append_left,
              Fin.append_right]
        · have hcast : Fin.cast (Nat.add_assoc (φ.bound.evalClosed n)
              (totalLen (Γ.map SigmaB1.bound) n) (totalLen L n))
              (Fin.natAdd (totalLen ((φ :: Γ).map SigmaB1.bound) n) b) =
              Fin.natAdd (φ.bound.evalClosed n)
                (Fin.natAdd (totalLen (Γ.map SigmaB1.bound) n) b) := by
            apply Fin.ext
            change (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) + b.val =
              φ.bound.evalClosed n + (totalLen (Γ.map SigmaB1.bound) n + b.val)
            omega
          rw [hcast, Fin.append_right, eval_id_apply, Fin.append_right, Fin.append_right]
      rw [hres]
      refine hsat₂ n (Fin.append vφ W) X ?_
      rw [anteSat_cons_append]
      exact ⟨hcond, hΓ⟩

private theorem witness_sigmaB0Valid {L : List (NumTerm 0)} (ψ : SigmaB0 L 0)
    (hvalid : ∀ (n : ℕ) (X : BitString (totalLen L n)), ψ.eval n Fin.elim0 X = true) :
    SequentWitness 1 [] [SigmaB1.ofSigmaB0 ψ] := by
  let C (n : ℕ) : Circuit Boolean.signature
      (totalLen (([] : List (SigmaB1 L)).map SigmaB1.bound) n + totalLen L n)
      (totalLen ([SigmaB1.ofSigmaB0 ψ].map SigmaB1.bound) n) :=
    Circuit.wiring Boolean.signature fun i => False.elim (Nat.not_lt_zero _ i.isLt)
  refine ⟨0, C, ?_, fun n => by simp [C], fun n _ X _ => ?_⟩
  · exact Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_totalLen ([SigmaB1.ofSigmaB0 ψ].map SigmaB1.bound))
      (computableInPolyTime_congr_fun (ComputableInPolyTime.const 0) fun q =>
        False.elim (Nat.not_lt_zero _ q.2.isLt))
  · refine Or.inl ?_
    exact (SigmaB0.eval_weakenHead (NumTerm.const 0) ψ (n := n) Fin.elim0 _ X).trans (hvalid n X)

private theorem witness_sigmaB0Cases {L : List (NumTerm 0)} {k₁ k₂ : ℕ} {Γ Δ : List (SigmaB1 L)}
    (θ : SigmaB0 L 0)
    (ih₁ : SequentWitness k₁ (SigmaB1.ofSigmaB0 θ :: Γ) Δ)
    (ih₂ : SequentWitness k₂ (SigmaB1.ofSigmaB0 θ.not :: Γ) Δ) :
    SequentWitness (max (max k₁ k₂) 1) Γ Δ := by
  obtain ⟨c₁, C₁, hU₁, hd₁, hsat₁⟩ := ih₁
  obtain ⟨c₂, C₂, hU₂, hd₂, hsat₂⟩ := ih₂
  let inLen (n : ℕ) := totalLen (Γ.map SigmaB1.bound) n + totalLen L n
  let castW (n : ℕ) : Circuit Boolean.signature (inLen n)
      (totalLen ((SigmaB1.ofSigmaB0 θ :: Γ).map SigmaB1.bound) n + totalLen L n) :=
    Circuit.wiring Boolean.signature fun i =>
      ⟨i.val, by
        have := i.isLt
        change i.val < (0 + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n at this
        simpa [inLen] using this⟩
  let castW' (n : ℕ) : Circuit Boolean.signature (inLen n)
      (totalLen ((SigmaB1.ofSigmaB0 θ.not :: Γ).map SigmaB1.bound) n + totalLen L n) :=
    Circuit.wiring Boolean.signature fun i =>
      ⟨i.val, by
        have := i.isLt
        change i.val < (0 + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n at this
        simpa [inLen] using this⟩
  let sel (n : ℕ) := (θ.toCircuit n Fin.elim0).comp (projCtxWiring Γ n)
  let opt1 (n : ℕ) := (C₁ n).comp (castW n)
  let opt2 (n : ℕ) := (C₂ n).comp (castW' n)
  let C (n : ℕ) := muxSelect (sel n) (opt1 n) (opt2 n)
  have hin := computableInPolyTime_sequentInLen Γ
  have hselU : ComputableInPolyTime (fun n => (sel n).code) encUnary Boolean.encCode := by
    have hθC : ComputableInPolyTime (fun n => (θ.toCircuit n Fin.elim0).code)
        encUnary Boolean.encCode :=
      computableInPolyTime_congr_fun
        (θ.computableInPolyTime_code_toCircuit (α := ℕ) (enc := encUnary)
          (n := id) (ρ := Fin.elim0) ComputableInPolyTime.id' (fun i => i.elim0))
        fun n => by congr 2; funext i; exact i.elim0
    exact Circuit.computableInPolyTime_code_comp hin hθC (computableInPolyTime_code_projCtxWiring Γ)
  have hcWU : ComputableInPolyTime (fun n => (castW n).code) encUnary Boolean.encCode :=
    Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_sequentInLen_unary (SigmaB1.ofSigmaB0 θ :: Γ))
      (Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn :=
          Circuit.encWithFinUnary encUnary
            (fun n =>
              totalLen ((SigmaB1.ofSigmaB0 θ :: Γ).map SigmaB1.bound) n + totalLen L n))))
  have hcW'U : ComputableInPolyTime (fun n => (castW' n).code) encUnary Boolean.encCode :=
    Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_sequentInLen_unary (SigmaB1.ofSigmaB0 θ.not :: Γ))
      (Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn :=
          Circuit.encWithFinUnary encUnary
            (fun n =>
              totalLen ((SigmaB1.ofSigmaB0 θ.not :: Γ).map SigmaB1.bound) n + totalLen L n))))
  have hU : ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode :=
    computableInPolyTime_code_muxSelect hin
      (computableInPolyTime_totalLen (Δ.map SigmaB1.bound)) hselU
      (Circuit.computableInPolyTime_code_comp hin hU₁ hcWU)
      (Circuit.computableInPolyTime_code_comp hin hU₂ hcW'U)
  obtain ⟨cθ, hcθ⟩ := θ.depth_toCircuit_le (B := fun _ => 0) (PolynomiallyBounded.const 0)
  refine ⟨3 + cθ + c₁ + c₂, C, hU, fun n => ?_, fun n W X hΓ => ?_⟩
  · have hdm := depth_muxSelect_le (sel n) (opt1 n) (opt2 n)
    have hdsel : (sel n).depth ≤ cθ * (Nat.log 2 n + 1) := by
      have h1 := Circuit.depth_comp_le (θ.toCircuit n Fin.elim0) (projCtxWiring Γ n)
      have h2 := hcθ n Fin.elim0 (fun i => i.elim0)
      have hpX : (projCtxWiring Γ n).depth = 0 := Circuit.depth_wiring _
      rw [hpX, Nat.add_zero] at h1
      exact h1.trans h2
    have hd1 : (opt1 n).depth ≤ (C₁ n).depth :=
      (Circuit.depth_comp_le (C₁ n) (castW n)).trans (by simp [castW])
    have hd2 : (opt2 n).depth ≤ (C₂ n).depth :=
      (Circuit.depth_comp_le (C₂ n) (castW' n)).trans (by simp [castW'])
    have hC1 := (hd₁ n).trans
      (Nat.mul_le_mul_left c₁ (pow_log_mono ((le_max_left k₁ k₂).trans (le_max_left _ 1))))
    have hC2 := (hd₂ n).trans
      (Nat.mul_le_mul_left c₂ (pow_log_mono ((le_max_right k₁ k₂).trans (le_max_left _ 1))))
    have hlog : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ max (max k₁ k₂) 1 := by
      simpa only [pow_one] using pow_log_mono (n := n) (le_max_right (max k₁ k₂) 1)
    have hpow : 1 ≤ (Nat.log 2 n + 1) ^ max (max k₁ k₂) 1 := Nat.one_le_pow _ _ (by omega)
    have hmax : max (sel n).depth (max (opt1 n).depth (opt2 n).depth) ≤
        cθ * (Nat.log 2 n + 1) + (C₁ n).depth + (C₂ n).depth :=
      max_le (by omega) (max_le (by omega) (by omega))
    have hle : (C n).depth ≤ 3 + (cθ * (Nat.log 2 n + 1) + (C₁ n).depth + (C₂ n).depth) :=
      hdm.trans (Nat.add_le_add_left hmax 3)
    nlinarith
  · have hselEval : (sel n).eval Boolean.interpretation (Fin.append W X) 0 =
        θ.eval n Fin.elim0 X := by
      dsimp only [sel]
      rw [Circuit.eval_comp, eval_projCtxWiring, SigmaB0.eval_toCircuit]
    let w0 : BitString ((SigmaB1.ofSigmaB0 θ).bound.evalClosed n) := Fin.elim0
    let w0' : BitString ((SigmaB1.ofSigmaB0 θ.not).bound.evalClosed n) := Fin.elim0
    have hcast1 : (castW n).eval Boolean.interpretation (Fin.append W X) =
        Fin.append (Fin.append w0 W) X := by
      funext i
      rw [eval_wiring_apply]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · refine Fin.addCases (fun a0 => a0.elim0) (fun a1 => ?_) a
        have hL : (⟨(Fin.castAdd (totalLen L n)
              (Fin.natAdd ((SigmaB1.ofSigmaB0 θ).bound.evalClosed n) a1)).val, by
            have := a1.isLt
            change 0 + a1.val < totalLen (Γ.map SigmaB1.bound) n + totalLen L n
            omega⟩ : Fin (inLen n)) =
            Fin.castAdd (totalLen L n) a1 := Fin.ext (by
              change 0 + a1.val = a1.val; omega)
        rw [hL, Fin.append_left, Fin.append_left, Fin.append_right]
      · have hL : (⟨(Fin.natAdd (totalLen ((SigmaB1.ofSigmaB0 θ :: Γ).map SigmaB1.bound) n) b).val,
            by
              have := b.isLt
              change (0 + totalLen (Γ.map SigmaB1.bound) n) + b.val <
                totalLen (Γ.map SigmaB1.bound) n + totalLen L n
              omega⟩ : Fin (inLen n)) =
            Fin.natAdd (totalLen (Γ.map SigmaB1.bound) n) b := Fin.ext (by
              change (0 + totalLen (Γ.map SigmaB1.bound) n) + b.val =
                totalLen (Γ.map SigmaB1.bound) n + b.val
              omega)
        rw [hL, Fin.append_right]
        exact (Fin.append_right (Fin.append w0 W) X b).symm
    have hcast2 : (castW' n).eval Boolean.interpretation (Fin.append W X) =
        Fin.append (Fin.append w0' W) X := by
      funext i
      rw [eval_wiring_apply]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · refine Fin.addCases (fun a0 => a0.elim0) (fun a1 => ?_) a
        have hL : (⟨(Fin.castAdd (totalLen L n)
              (Fin.natAdd ((SigmaB1.ofSigmaB0 θ.not).bound.evalClosed n) a1)).val, by
            have := a1.isLt
            change 0 + a1.val < totalLen (Γ.map SigmaB1.bound) n + totalLen L n
            omega⟩ : Fin (inLen n)) =
            Fin.castAdd (totalLen L n) a1 := Fin.ext (by
              change 0 + a1.val = a1.val; omega)
        rw [hL, Fin.append_left, Fin.append_left, Fin.append_right]
      · have hL : (⟨(Fin.natAdd (totalLen ((SigmaB1.ofSigmaB0 θ.not :: Γ).map SigmaB1.bound) n)
              b).val, by
              have := b.isLt
              change (0 + totalLen (Γ.map SigmaB1.bound) n) + b.val <
                totalLen (Γ.map SigmaB1.bound) n + totalLen L n
              omega⟩ : Fin (inLen n)) =
            Fin.natAdd (totalLen (Γ.map SigmaB1.bound) n) b := Fin.ext (by
              change (0 + totalLen (Γ.map SigmaB1.bound) n) + b.val =
                totalLen (Γ.map SigmaB1.bound) n + b.val
              omega)
        rw [hL, Fin.append_right]
        exact (Fin.append_right (Fin.append w0' W) X b).symm
    cases hθ : θ.eval n Fin.elim0 X
    · have hres : (C n).eval Boolean.interpretation (Fin.append W X) =
          (C₂ n).eval Boolean.interpretation (Fin.append (Fin.append w0' W) X) := by
        funext i
        dsimp only [C, opt2]
        rw [eval_muxSelect, hselEval, hθ]
        simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_comp, hcast2]
      rw [hres]
      refine hsat₂ n (Fin.append w0' W) X ?_
      rw [anteSat_cons_append]
      exact ⟨(SigmaB0.eval_weakenHead (NumTerm.const 0) θ.not (n := n) Fin.elim0 _ X).trans
        (by simp [SigmaB0.eval, hθ]), hΓ⟩
    · have hres : (C n).eval Boolean.interpretation (Fin.append W X) =
          (C₁ n).eval Boolean.interpretation (Fin.append (Fin.append w0 W) X) := by
        funext i
        dsimp only [C, opt1]
        rw [eval_muxSelect, hselEval, hθ]
        simp only [↓reduceIte, Circuit.eval_comp, hcast1]
      rw [hres]
      refine hsat₁ n (Fin.append w0 W) X ?_
      rw [anteSat_cons_append]
      exact ⟨(SigmaB0.eval_weakenHead (NumTerm.const 0) θ (n := n) Fin.elim0 _ X).trans hθ, hΓ⟩

private theorem witness_sigmaB1Implies {L : List (NumTerm 0)} (φ ψ : SigmaB1 L)
    (hb : φ.bound = ψ.bound)
    (himp : ∀ (n : ℕ) (Y : BitString (φ.bound.evalClosed n)) (X : BitString (totalLen L n)),
      φ.matrix.eval n Fin.elim0 (Fin.append Y X) = true →
      ψ.matrix.eval n Fin.elim0
        (Fin.append (fun i => Y (Fin.cast (congrArg (fun t => t.evalClosed n) hb).symm i)) X) =
        true) :
    SequentWitness 1 [φ] [ψ] := by
  let C (n : ℕ) : Circuit Boolean.signature
      (totalLen ([φ].map SigmaB1.bound) n + totalLen L n)
      (totalLen ([ψ].map SigmaB1.bound) n) :=
    Circuit.wiring Boolean.signature fun i =>
      ⟨i.val, by
        have hi := i.isLt
        have heq : totalLen ([ψ].map SigmaB1.bound) n = totalLen ([φ].map SigmaB1.bound) n := by
          simp [hb]
        omega⟩
  refine ⟨0, C, ?_, fun n => by simp [C], fun n W X hΓ => ?_⟩
  · exact Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_totalLen ([ψ].map SigmaB1.bound))
      (Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn :=
          Circuit.encWithFinUnary encUnary (totalLen ([ψ].map SigmaB1.bound)))))
  · refine Or.inl ?_
    have h1 := himp n (fun i => W (Fin.castAdd _ i)) X hΓ.1
    have h2 : (fun i : Fin (ψ.bound.evalClosed n) =>
        (C n).eval Boolean.interpretation (Fin.append W X)
          (Fin.castAdd (totalLen (([] : List (SigmaB1 L)).map SigmaB1.bound) n) i)) =
        fun i => W (Fin.castAdd (totalLen (([] : List (SigmaB1 L)).map SigmaB1.bound) n)
          (Fin.cast (congrArg (fun t => t.evalClosed n) hb).symm i)) := by
      funext i
      rw [eval_wiring_apply]
      have hidx : (⟨(Fin.castAdd (totalLen (([] : List (SigmaB1 L)).map SigmaB1.bound) n) i).val,
          by
            have hi : i.val < totalLen ([ψ].map SigmaB1.bound) n := by
              have := i.isLt
              change i.val < ψ.bound.evalClosed n + 0
              omega
            have heq : totalLen ([ψ].map SigmaB1.bound) n =
                totalLen ([φ].map SigmaB1.bound) n := by simp [hb]
            change i.val < totalLen ([φ].map SigmaB1.bound) n + totalLen L n
            omega⟩ : Fin (totalLen ([φ].map SigmaB1.bound) n + totalLen L n)) =
          Fin.castAdd (totalLen L n)
            (Fin.castAdd (totalLen (([] : List (SigmaB1 L)).map SigmaB1.bound) n)
              (Fin.cast (congrArg (fun t => t.evalClosed n) hb).symm i)) := Fin.ext rfl
      rw [hidx, Fin.append_left]
    rw [h2]
    exact h1

private theorem witness_existsL {L : List (NumTerm 0)} {k : ℕ} {Γ Δ : List (SigmaB1 L)}
    (φ : SigmaB1 L)
    (ih : SequentWitness k
      (SigmaB1.ofSigmaB0 φ.matrix :: Γ.map (SigmaB1.weakenHead φ.bound))
      (Δ.map (SigmaB1.weakenHead φ.bound))) :
    SequentWitness k (φ :: Γ) Δ := by
  obtain ⟨c, C0, hU0, hd0, hsat0⟩ := ih
  let wIn (n : ℕ) : Circuit Boolean.signature
      (totalLen ((φ :: Γ).map SigmaB1.bound) n + totalLen L n)
      (totalLen ((SigmaB1.ofSigmaB0 φ.matrix :: Γ.map (SigmaB1.weakenHead φ.bound)).map
          SigmaB1.bound) n + totalLen (φ.bound :: L) n) :=
    Circuit.wiring Boolean.signature
      fun (i : Fin (totalLen ((SigmaB1.ofSigmaB0 φ.matrix :: Γ.map (SigmaB1.weakenHead φ.bound)).map
          SigmaB1.bound) n + totalLen (φ.bound :: L) n)) =>
      if h1 : i.val < totalLen (Γ.map SigmaB1.bound) n then
        ⟨φ.bound.evalClosed n + i.val, by
          change φ.bound.evalClosed n + i.val <
            (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n
          omega⟩
      else if h2 : i.val < totalLen (Γ.map SigmaB1.bound) n + φ.bound.evalClosed n then
        ⟨i.val - totalLen (Γ.map SigmaB1.bound) n, by
          change i.val - totalLen (Γ.map SigmaB1.bound) n <
            (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n
          omega⟩
      else
        ⟨i.val, by
          have := i.isLt
          have heq := totalLen_weakenHead φ.bound Γ n
          change i.val < (0 + totalLen ((Γ.map (SigmaB1.weakenHead φ.bound)).map
            SigmaB1.bound) n) + (φ.bound.evalClosed n + totalLen L n) at this
          change i.val < (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n
          omega⟩
  let C (n : ℕ) : Circuit Boolean.signature
      (totalLen ((φ :: Γ).map SigmaB1.bound) n + totalLen L n)
      (totalLen (Δ.map SigmaB1.bound) n) :=
    castCircuitOutputs (totalLen_weakenHead φ.bound Δ n) ((C0 n).comp (wIn n))
  have hwInU : ComputableInPolyTime (fun n => (wIn n).code) encUnary Boolean.encCode := by
    let outFn (n : ℕ) :=
      totalLen ((SigmaB1.ofSigmaB0 φ.matrix :: Γ.map (SigmaB1.weakenHead φ.bound)).map
        SigmaB1.bound) n + totalLen (φ.bound :: L) n
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outFn))
    have hval := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outFn))
    have hbφ := φ.bound.computableInPolyTime_evalClosed.comp hfst
    have hgΓ := (computableInPolyTime_totalLen (Γ.map SigmaB1.bound)).comp hfst
    have hcond1 := ComputableInPolyTime.unary_lt' hval hgΓ
    have hcond2 := ComputableInPolyTime.unary_lt' hval (ComputableInPolyTime.unary_add' hgΓ hbφ)
    have hb1 := ComputableInPolyTime.unary_add' hbφ hval
    have hb2 := ComputableInPolyTime.unary_sub' hval hgΓ
    have hidx : ComputableInPolyTime
        (fun q : Σ n, Fin (outFn n) =>
          (if h1 : q.2.val < totalLen (Γ.map SigmaB1.bound) q.1 then
            (⟨φ.bound.evalClosed q.1 + q.2.val, by
              change φ.bound.evalClosed q.1 + q.2.val <
                (φ.bound.evalClosed q.1 + totalLen (Γ.map SigmaB1.bound) q.1) + totalLen L q.1
              omega⟩ : Fin (totalLen ((φ :: Γ).map SigmaB1.bound) q.1 + totalLen L q.1))
          else if h2 : q.2.val < totalLen (Γ.map SigmaB1.bound) q.1 +
              φ.bound.evalClosed q.1 then
            ⟨q.2.val - totalLen (Γ.map SigmaB1.bound) q.1, by
              change q.2.val - totalLen (Γ.map SigmaB1.bound) q.1 <
                (φ.bound.evalClosed q.1 + totalLen (Γ.map SigmaB1.bound) q.1) + totalLen L q.1
              omega⟩
          else
            ⟨q.2.val, by
              have := q.2.isLt
              have heq := totalLen_weakenHead φ.bound Γ q.1
              change q.2.val < (0 + totalLen ((Γ.map (SigmaB1.weakenHead φ.bound)).map
                SigmaB1.bound) q.1) + (φ.bound.evalClosed q.1 + totalLen L q.1) at this
              change q.2.val <
                (φ.bound.evalClosed q.1 + totalLen (Γ.map SigmaB1.bound) q.1) + totalLen L q.1
              omega⟩).val)
        (Circuit.encWithFinUnary encUnary outFn) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (computableInPolyTime_congr_fun (hcond1.ite hb1 (hcond2.ite hb2 hval)) fun q => by
          by_cases h1 : q.2.val < totalLen (Γ.map SigmaB1.bound) q.1
          · simp [h1]
          · by_cases h2 : q.2.val < totalLen (Γ.map SigmaB1.bound) q.1 +
                φ.bound.evalClosed q.1 <;> simp [h1, h2])
    exact Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_sequentInLen_unary
        (SigmaB1.ofSigmaB0 φ.matrix :: Γ.map (SigmaB1.weakenHead φ.bound))) hidx
  have hU : ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode :=
    computableInPolyTime_congr_fun
      (Circuit.computableInPolyTime_code_comp
        (computableInPolyTime_sequentInLen (φ :: Γ)) hU0 hwInU)
      fun n => code_castCircuitOutputs _ _
  refine ⟨c, C, hU, fun n => ?_, fun n W X hΓ => ?_⟩
  · simp only [C, depth_castCircuitOutputs]
    exact (Circuit.depth_comp_le (C0 n) (wIn n)).trans (by simp [wIn, hd0 n])
  · let wφ : BitString (φ.bound.evalClosed n) := fun i => W (Fin.castAdd _ i)
    let wΓ : BitString (totalLen (Γ.map SigmaB1.bound) n) := fun i => W (Fin.natAdd _ i)
    let wΓ' : BitString (totalLen ((Γ.map (SigmaB1.weakenHead φ.bound)).map
        SigmaB1.bound) n) :=
      fun i => wΓ (Fin.cast (totalLen_weakenHead φ.bound Γ n) i)
    let w0 : BitString ((SigmaB1.ofSigmaB0 φ.matrix).bound.evalClosed n) := Fin.elim0
    have hwEval : (wIn n).eval Boolean.interpretation (Fin.append W X) =
        Fin.append (Fin.append w0 wΓ') (Fin.append wφ X) := by
      funext i
      rw [eval_wiring_apply]
      have heq := totalLen_weakenHead φ.bound Γ n
      by_cases h1 : i.val < totalLen (Γ.map SigmaB1.bound) n
      · rw [dite_eq_left h1]
        have hL : (⟨φ.bound.evalClosed n + i.val, by
            change φ.bound.evalClosed n + i.val <
              (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n
            omega⟩ : Fin (totalLen ((φ :: Γ).map SigmaB1.bound) n + totalLen L n)) =
            Fin.castAdd (totalLen L n) (Fin.natAdd (φ.bound.evalClosed n) ⟨i.val, h1⟩) :=
          Fin.ext rfl
        have hR : i = Fin.castAdd (totalLen (φ.bound :: L) n)
            (Fin.natAdd ((SigmaB1.ofSigmaB0 φ.matrix).bound.evalClosed n) ⟨i.val, by omega⟩) :=
          Fin.ext (by change i.val = 0 + i.val; omega)
        rw [hL, Fin.append_left]
        have hRR : Fin.append (Fin.append w0 wΓ') (Fin.append wφ X)
            (Fin.castAdd (totalLen (φ.bound :: L) n)
              (Fin.natAdd ((SigmaB1.ofSigmaB0 φ.matrix).bound.evalClosed n) ⟨i.val, by omega⟩)) =
            wΓ' ⟨i.val, by omega⟩ :=
          (Fin.append_left (Fin.append w0 wΓ') (Fin.append wφ X) _).trans
            (Fin.append_right w0 wΓ' _)
        conv_rhs => rw [hR, hRR]
        rfl
      · rw [dite_eq_right h1]
        by_cases h2 : i.val < totalLen (Γ.map SigmaB1.bound) n + φ.bound.evalClosed n
        · rw [dite_eq_left h2]
          have hsub : i.val - totalLen (Γ.map SigmaB1.bound) n < φ.bound.evalClosed n := by
            omega
          have hL : (⟨i.val - totalLen (Γ.map SigmaB1.bound) n, by
              change i.val - totalLen (Γ.map SigmaB1.bound) n <
                (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) + totalLen L n
              omega⟩ : Fin (totalLen ((φ :: Γ).map SigmaB1.bound) n + totalLen L n)) =
              Fin.castAdd (totalLen L n)
                (Fin.castAdd _ ⟨i.val - totalLen (Γ.map SigmaB1.bound) n, hsub⟩) := Fin.ext rfl
          have hR : i = Fin.natAdd
              (totalLen ((SigmaB1.ofSigmaB0 φ.matrix :: Γ.map (SigmaB1.weakenHead φ.bound)).map
                SigmaB1.bound) n)
              (Fin.castAdd (totalLen L n)
                ⟨i.val - totalLen (Γ.map SigmaB1.bound) n, hsub⟩) := by
            apply Fin.ext
            change i.val = (0 + totalLen ((Γ.map (SigmaB1.weakenHead φ.bound)).map
              SigmaB1.bound) n) + (i.val - totalLen (Γ.map SigmaB1.bound) n)
            omega
          rw [hL, Fin.append_left]
          have hRR := (Fin.append_right (Fin.append w0 wΓ') (Fin.append wφ X)
            (Fin.castAdd (totalLen L n) ⟨i.val - totalLen (Γ.map SigmaB1.bound) n, hsub⟩)).trans
            (Fin.append_left wφ X _)
          conv_rhs => rw [hR]
          exact hRR.symm
        · rw [dite_eq_right h2]
          have hsub : i.val - (totalLen (Γ.map SigmaB1.bound) n + φ.bound.evalClosed n) <
              totalLen L n := by
            have := i.isLt
            change i.val < (0 + totalLen ((Γ.map (SigmaB1.weakenHead φ.bound)).map
              SigmaB1.bound) n) + (φ.bound.evalClosed n + totalLen L n) at this
            omega
          have hL : (⟨i.val, by
              have := i.isLt
              change i.val < (0 + totalLen ((Γ.map (SigmaB1.weakenHead φ.bound)).map
                SigmaB1.bound) n) + (φ.bound.evalClosed n + totalLen L n) at this
              change i.val < (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) +
                totalLen L n
              omega⟩ : Fin (totalLen ((φ :: Γ).map SigmaB1.bound) n + totalLen L n)) =
              Fin.natAdd (totalLen ((φ :: Γ).map SigmaB1.bound) n)
                ⟨i.val - (totalLen (Γ.map SigmaB1.bound) n + φ.bound.evalClosed n), hsub⟩ := by
            apply Fin.ext
            change i.val = (φ.bound.evalClosed n + totalLen (Γ.map SigmaB1.bound) n) +
              (i.val - (totalLen (Γ.map SigmaB1.bound) n + φ.bound.evalClosed n))
            omega
          have hR : i = Fin.natAdd
              (totalLen ((SigmaB1.ofSigmaB0 φ.matrix :: Γ.map (SigmaB1.weakenHead φ.bound)).map
                SigmaB1.bound) n)
              (Fin.natAdd (φ.bound.evalClosed n)
                ⟨i.val - (totalLen (Γ.map SigmaB1.bound) n + φ.bound.evalClosed n), hsub⟩) := by
            apply Fin.ext
            change i.val = (0 + totalLen ((Γ.map (SigmaB1.weakenHead φ.bound)).map
              SigmaB1.bound) n) + (φ.bound.evalClosed n +
              (i.val - (totalLen (Γ.map SigmaB1.bound) n + φ.bound.evalClosed n)))
            omega
          rw [hL, Fin.append_right]
          have hRR := (Fin.append_right (Fin.append w0 wΓ') (Fin.append wφ X)
            (Fin.natAdd (φ.bound.evalClosed n)
              ⟨i.val - (totalLen (Γ.map SigmaB1.bound) n + φ.bound.evalClosed n), hsub⟩)).trans
            (Fin.append_right wφ X _)
          conv_rhs => rw [hR]
          exact hRR.symm
    have hAnte : AnteSat n (Fin.append wφ X)
        (SigmaB1.ofSigmaB0 φ.matrix :: Γ.map (SigmaB1.weakenHead φ.bound))
        (Fin.append w0 wΓ') := by
      rw [anteSat_cons_append]
      exact ⟨(SigmaB0.eval_weakenHead (NumTerm.const 0) φ.matrix (n := n) Fin.elim0 _ _).trans
        hΓ.1, (anteSat_weakenHead φ.bound n wφ X Γ wΓ).mpr hΓ.2⟩
    have hSucc := hsat0 n (Fin.append w0 wΓ') (Fin.append wφ X) hAnte
    have hEq : (C0 n).eval Boolean.interpretation
        (Fin.append (Fin.append w0 wΓ') (Fin.append wφ X)) =
        fun i => (C n).eval Boolean.interpretation (Fin.append W X)
          (Fin.cast (totalLen_weakenHead φ.bound Δ n) i) := by
      funext i
      dsimp only [C]
      rw [eval_castCircuitOutputs, Circuit.eval_comp, hwEval]
      exact congrArg _ (Fin.ext rfl)
    rw [hEq] at hSucc
    exact (succSat_weakenHead φ.bound n wφ X Δ _).mp hSucc

private theorem witness_comp {L : List (NumTerm 0)} (b : NumTerm 0) (ψ : SigmaB0 L 1) :
    SequentWitness 1 [] [compSigmaB1 b ψ] := by
  let body (n : ℕ) : Circuit Boolean.signature (totalLen L n) (b.evalClosed n) :=
    Circuit.pi fun j : Fin (b.evalClosed n) => ψ.toCircuit n ![j.val]
  let C (n : ℕ) : Circuit Boolean.signature
      (totalLen (([] : List (SigmaB1 L)).map SigmaB1.bound) n + totalLen L n)
      (totalLen ([compSigmaB1 b ψ].map SigmaB1.bound) n) :=
    castCircuitOutputs (Nat.add_zero (b.evalClosed n)).symm ((body n).comp (projCtxWiring [] n))
  have hU : ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode := by
    have hin := computableInPolyTime_sequentInLen (L := L) []
    have hLN : ComputableInPolyTime (totalLen L) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_totalLen L)
    let kFn (n : ℕ) := b.evalClosed n
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary kFn))
    have hval := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary kFn))
    have hψBody : ComputableInPolyTime
        (fun q : Σ n, Fin (kFn n) => (ψ.toCircuit q.1 ![q.2.val]).code)
        (Circuit.encWithFinUnary encUnary kFn) Boolean.encCode :=
      computableInPolyTime_congr_fun
        (ψ.computableInPolyTime_code_toCircuit (α := Σ n, Fin (kFn n))
          (enc := Circuit.encWithFinUnary encUnary kFn) (n := fun q => q.1)
          (ρ := fun _ q => q.2.val) hfst (fun _ => hval))
        fun q => by congr 2; funext i; fin_cases i; rfl
    have hbodyU : ComputableInPolyTime (fun n => (body n).code) encUnary Boolean.encCode :=
      Circuit.computableInPolyTime_code_pi hLN b.computableInPolyTime_evalClosed hψBody
    exact computableInPolyTime_congr_fun
      (Circuit.computableInPolyTime_code_comp hin hbodyU
        (computableInPolyTime_code_projCtxWiring []))
      fun n => code_castCircuitOutputs _ _
  obtain ⟨cψ, hcψ⟩ := ψ.depth_toCircuit_le b.polynomiallyBounded_evalClosed
  refine ⟨cψ, C, hU, fun n => ?_, fun n W X _ => ?_⟩
  · have hcast : (C n).depth = ((body n).comp (projCtxWiring [] n)).depth :=
      depth_castCircuitOutputs _ _
    rw [hcast, pow_one]
    have h1 := Circuit.depth_comp_le (body n) (projCtxWiring [] n)
    have hp : (projCtxWiring (L := L) [] n).depth = 0 := Circuit.depth_wiring _
    rw [hp, Nat.add_zero] at h1
    refine h1.trans (Circuit.depth_pi_le _ fun j => ?_)
    exact hcψ n ![j.val] fun i => by fin_cases i; exact Nat.le_of_lt j.isLt
  · refine Or.inl ?_
    simp only [compSigmaB1, SigmaB0.eval, decide_eq_true_eq]
    intro y
    simp only [SigmaB0.eval_iff, SigmaB0.eval, SigmaB0.eval_weakenHead, NumTerm.eval,
      Fin.cons_zero, strBit_cons_zero]
    have hy : y.val < b.evalClosed n := y.isLt
    rw [dite_eq_left hy]
    have hev : (C n).eval Boolean.interpretation (Fin.append W X)
        (Fin.castAdd 0 ⟨y.val, hy⟩) = ψ.eval n ![y.val] X := by
      change (castCircuitOutputs (Nat.add_zero (b.evalClosed n)).symm
          ((body n).comp (projCtxWiring [] n))).eval Boolean.interpretation (Fin.append W X)
          (Fin.castAdd 0 ⟨y.val, hy⟩) = ψ.eval n ![y.val] X
      rw [eval_castCircuitOutputs, Circuit.eval_comp, eval_projCtxWiring]
      dsimp only [body]
      rw [Circuit.eval_pi]
      dsimp only
      rw [SigmaB0.eval_toCircuit]
      rfl
    have hcons : Fin.cons y.val Fin.elim0 = ![y.val] := by funext i; fin_cases i; rfl
    change ((C n).eval Boolean.interpretation (Fin.append W X) (Fin.castAdd 0 ⟨y.val, hy⟩) ==
      ψ.eval n (Fin.cons y.val Fin.elim0) X) = true
    rw [hev, hcons, beq_self_eq_true]

private theorem witness_mfv {L : List (NumTerm 0)} (mTerm : NumTerm 0)
    (g₀ g₁ inp : SigmaB0 L 1) :
    SequentWitness 1 [] [mfvSigmaB1 mTerm g₀ g₁ inp] := by
  let mFn (n : ℕ) := mTerm.evalClosed n
  let mkPi (f : SigmaB0 L 1) (n : ℕ) :
      Circuit Boolean.signature (totalLen L n) (mFn n) :=
    Circuit.pi fun j : Fin (mFn n) => f.toCircuit n ![j.val]
  let core (n : ℕ) : Circuit Boolean.signature (totalLen L n) (2 * mFn n) :=
    (mfvCircuit (mFn n)).comp (((mkPi g₀ n).append (mkPi g₁ n)).append (mkPi inp n))
  let C (n : ℕ) : Circuit Boolean.signature
      (totalLen (([] : List (SigmaB1 L)).map SigmaB1.bound) n + totalLen L n)
      (totalLen ([mfvSigmaB1 mTerm g₀ g₁ inp].map SigmaB1.bound) n) :=
    castCircuitOutputs (Nat.add_zero (2 * mFn n)).symm ((core n).comp (projCtxWiring [] n))
  have hmkPiU : ∀ f : SigmaB0 L 1,
      ComputableInPolyTime (fun n => (mkPi f n).code) encUnary Boolean.encCode := fun f => by
    have hLN : ComputableInPolyTime (totalLen L) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_totalLen L)
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary mFn))
    have hval := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary mFn))
    have hfBody : ComputableInPolyTime
        (fun q : Σ n, Fin (mFn n) => (f.toCircuit q.1 ![q.2.val]).code)
        (Circuit.encWithFinUnary encUnary mFn) Boolean.encCode :=
      computableInPolyTime_congr_fun
        (f.computableInPolyTime_code_toCircuit (α := Σ n, Fin (mFn n))
          (enc := Circuit.encWithFinUnary encUnary mFn) (n := fun q => q.1)
          (ρ := fun _ q => q.2.val) hfst (fun _ => hval))
        fun q => by congr 2; funext i; fin_cases i; rfl
    exact Circuit.computableInPolyTime_code_pi hLN mTerm.computableInPolyTime_evalClosed hfBody
  have hU : ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode := by
    have hin := computableInPolyTime_sequentInLen (L := L) []
    have hLN : ComputableInPolyTime (totalLen L) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_totalLen L)
    have hmfvU : ComputableInPolyTime (fun n => (mfvCircuit (mFn n)).code)
        encUnary Boolean.encCode :=
      computableInPolyTime_code_mfvCircuit.comp mTerm.computableInPolyTime_evalClosed
    have hcoreU : ComputableInPolyTime (fun n => (core n).code) encUnary Boolean.encCode :=
      Circuit.computableInPolyTime_code_comp hLN hmfvU
        (Circuit.computableInPolyTime_code_append hLN
          (Circuit.computableInPolyTime_code_append hLN (hmkPiU g₀) (hmkPiU g₁)) (hmkPiU inp))
    exact computableInPolyTime_congr_fun
      (Circuit.computableInPolyTime_code_comp hin hcoreU
        (computableInPolyTime_code_projCtxWiring []))
      fun n => code_castCircuitOutputs _ _
  obtain ⟨E, hE⟩ := log_add_one_le_mul_of_polynomiallyBounded mTerm.polynomiallyBounded_evalClosed
  obtain ⟨c0, hc0⟩ := g₀.depth_toCircuit_le mTerm.polynomiallyBounded_evalClosed
  obtain ⟨c1, hc1⟩ := g₁.depth_toCircuit_le mTerm.polynomiallyBounded_evalClosed
  obtain ⟨ci, hci⟩ := inp.depth_toCircuit_le mTerm.polynomiallyBounded_evalClosed
  refine ⟨5 * E + 1 + max c0 (max c1 ci), C, hU, fun n => ?_, fun n W X _ => ?_⟩
  · have hcast : (C n).depth = ((core n).comp (projCtxWiring [] n)).depth :=
      depth_castCircuitOutputs _ _
    rw [hcast, pow_one]
    have h1 := Circuit.depth_comp_le (core n) (projCtxWiring [] n)
    have hp : (projCtxWiring (L := L) [] n).depth = 0 := Circuit.depth_wiring _
    rw [hp, Nat.add_zero] at h1
    have h2 := Circuit.depth_comp_le (mfvCircuit (mFn n))
      (((mkPi g₀ n).append (mkPi g₁ n)).append (mkPi inp n))
    have h3 := depth_mfvCircuit_le (mFn n)
    have hclog : Nat.clog 2 (mFn n) ≤ Nat.log 2 (mFn n) + 1 := by
      rcases Nat.eq_zero_or_pos (mFn n) with hm0 | hmpos
      · simp [hm0]
      · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two (mFn n)).le
    have h4 := Circuit.depth_append_le ((mkPi g₀ n).append (mkPi g₁ n)) (mkPi inp n)
    have h5 := Circuit.depth_append_le (mkPi g₀ n) (mkPi g₁ n)
    have hg0 : (mkPi g₀ n).depth ≤ c0 * (Nat.log 2 n + 1) :=
      Circuit.depth_pi_le _ fun j => hc0 n ![j.val] fun i => by fin_cases i; exact j.isLt.le
    have hg1 : (mkPi g₁ n).depth ≤ c1 * (Nat.log 2 n + 1) :=
      Circuit.depth_pi_le _ fun j => hc1 n ![j.val] fun i => by fin_cases i; exact j.isLt.le
    have hinp : (mkPi inp n).depth ≤ ci * (Nat.log 2 n + 1) :=
      Circuit.depth_pi_le _ fun j => hci n ![j.val] fun i => by fin_cases i; exact j.isLt.le
    have hEm : Nat.log 2 (mFn n) + 1 ≤ E * (Nat.log 2 n + 1) := hE n
    have h1le : 1 ≤ Nat.log 2 n + 1 := Nat.le_add_left _ _
    have hmax : max c0 (max c1 ci) ≥ c0 ∧ max c0 (max c1 ci) ≥ c1 ∧
        max c0 (max c1 ci) ≥ ci := ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)⟩
    have hpi_le : (((mkPi g₀ n).append (mkPi g₁ n)).append (mkPi inp n)).depth ≤
        max c0 (max c1 ci) * (Nat.log 2 n + 1) := by
      refine h4.trans (max_le (h5.trans (max_le ?_ ?_)) ?_)
      · exact hg0.trans (Nat.mul_le_mul_right _ hmax.1)
      · exact hg1.trans (Nat.mul_le_mul_right _ hmax.2.1)
      · exact hinp.trans (Nat.mul_le_mul_right _ hmax.2.2)
    have hcore_le : (core n).depth ≤ (5 * E + 1 + max c0 (max c1 ci)) * (Nat.log 2 n + 1) := by
      change ((mfvCircuit (mFn n)).comp
        (((mkPi g₀ n).append (mkPi g₁ n)).append (mkPi inp n))).depth ≤ _
      nlinarith
    exact h1.trans hcore_le
  · refine Or.inl ?_
    have hYeq : (fun i : Fin ((mfvSigmaB1 mTerm g₀ g₁ inp).bound.evalClosed n) =>
        (C n).eval Boolean.interpretation (Fin.append W X)
          (Fin.castAdd (totalLen (List.map SigmaB1.bound ([] : List (SigmaB1 L))) n) i)) =
        fun idx => (mfvCircuit (mTerm.evalClosed n)).eval Boolean.interpretation
          (Fin.append (Fin.append (fun i => g₀.eval n ![i.val] X)
            (fun i => g₁.eval n ![i.val] X)) (fun i => inp.eval n ![i.val] X)) idx := by
      funext idx
      change (castCircuitOutputs (Nat.add_zero (2 * mFn n)).symm
          ((core n).comp (projCtxWiring [] n))).eval Boolean.interpretation (Fin.append W X)
          (Fin.castAdd 0 idx) = _
      rw [eval_castCircuitOutputs, Circuit.eval_comp, eval_projCtxWiring]
      dsimp only [core]
      rw [Circuit.eval_comp]
      have hinpEq : (((mkPi g₀ n).append (mkPi g₁ n)).append (mkPi inp n)).eval
          Boolean.interpretation X =
          Fin.append (Fin.append (fun i => g₀.eval n ![i.val] X)
            (fun i => g₁.eval n ![i.val] X)) (fun i => inp.eval n ![i.val] X) := by
        funext j
        rw [Circuit.eval_append, Circuit.eval_append]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · refine Fin.addCases (fun a0 => ?_) (fun a1 => ?_) a
          · rw [Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left]
            simp [mkPi, Circuit.eval_pi, SigmaB0.eval_toCircuit]
          · rw [Fin.append_left, Fin.append_right, Fin.append_left, Fin.append_right]
            simp [mkPi, Circuit.eval_pi, SigmaB0.eval_toCircuit]
        · rw [Fin.append_right, Fin.append_right]
          simp [mkPi, Circuit.eval_pi, SigmaB0.eval_toCircuit]
      rw [hinpEq]
      rfl
    rw [hYeq]
    exact eval_mfvSigmaB1_matrix mTerm g₀ g₁ inp n X

/-- Abstract polynomial-time uniformity for iterating a uniform family of step circuits
`U n` times via `Boolean.compCode` and `ComputableInPolyTime.foldlWith_spec`. -/
private theorem computableInPolyTime_iterCompCode
    {N M U : ℕ → ℕ}
    {initC : ∀ n, Circuit Boolean.signature (N n) (M n)}
    {stepC : ∀ n, ℕ → Circuit Boolean.signature (M n) (M n)}
    (hN_b : ComputableInPolyTime N encUnary encNat)
    (hU_u : ComputableInPolyTime U encUnary encUnary)
    (hNp : PolynomiallyBounded N) (hMp : PolynomiallyBounded M) (hUp : PolynomiallyBounded U)
    (hinitU : ComputableInPolyTime (fun n => (initC n).code) encUnary Boolean.encCode)
    (hstepU : ComputableInPolyTime (fun p : ℕ × ℕ => (stepC p.1 p.2).code)
      (encPair encUnary encUnary) Boolean.encCode)
    (stepSz : ℕ → ℕ) (hstepSzPoly : PolynomiallyBounded stepSz)
    (hstepSz : ∀ n t, (stepC n t).size ≤ stepSz n) :
    ComputableInPolyTime
      (fun n => (Nat.rec (motive := fun _ => Circuit Boolean.signature (N n) (M n))
        (initC n) (fun t acc => (stepC n t).comp acc) (U n)).code)
      encUnary Boolean.encCode := by
  let iterC (n : ℕ) : ℕ → Circuit Boolean.signature (N n) (M n) :=
    Nat.rec (initC n) fun t acc => (stepC n t).comp acc
  let foldStep (n : ℕ) (acc : List (Boolean.Op × List ℕ) × List ℕ) (t : ℕ) :=
    Boolean.compCode (N n) (stepC n t).code acc
  have hfoldStepU : ComputableInPolyTime
      (fun p : (ℕ × (List (Boolean.Op × List ℕ) × List ℕ)) × ℕ =>
        foldStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary Boolean.encCode) encUnary) Boolean.encCode := by
    have hn := (ComputableInPolyTime.fst encUnary Boolean.encCode).comp
      (ComputableInPolyTime.fst (encPair encUnary Boolean.encCode) encUnary)
    have hacc := (ComputableInPolyTime.snd encUnary Boolean.encCode).comp
      (ComputableInPolyTime.fst (encPair encUnary Boolean.encCode) encUnary)
    have ht := ComputableInPolyTime.snd (encPair encUnary Boolean.encCode) encUnary
    exact Boolean.computableInPolyTime_compCode (hN_b.comp hn)
      (hstepU.comp (hn.prod ht)) hacc
  have hsz0 : PolynomiallyBounded fun n => (initC n).size :=
    polynomiallyBounded_size_of_code hinitU
  let maxSz (n : ℕ) := (initC n).size + U n * stepSz n
  have hmaxSz : PolynomiallyBounded maxSz := hsz0.add (hUp.mul hstepSzPoly)
  let sizeBound (n : ℕ) :=
    2 * maxSz n * (23 + 8 * (N n + maxSz n)) + 1 + M n * (2 * (N n + maxSz n) + 1)
  have hpb : PolynomiallyBounded sizeBound :=
    ((((PolynomiallyBounded.const 2).mul hmaxSz).mul
      ((PolynomiallyBounded.const 23).add
        ((PolynomiallyBounded.const 8).mul (hNp.add hmaxSz)))).add
      (PolynomiallyBounded.const 1)).add
      (hMp.mul (((PolynomiallyBounded.const 2).mul (hNp.add hmaxSz)).add
        (PolynomiallyBounded.const 1)))
  have hsizePoly : PolyBounded (fun n : ℕ => (encUnary n).length) sizeBound :=
    ⟨sizeBound, hpb, fun n => by simp [encUnary_apply]⟩
  have hiterSize : ∀ n i, (iterC n i).size ≤ (initC n).size + i * stepSz n := by
    intro n i
    induction i with
    | zero => simp [iterC]
    | succ i ih =>
      have hrec : (iterC n (i + 1)).size = (iterC n i).size + (stepC n i).size := rfl
      have hs := hstepSz n i
      rw [hrec, Nat.add_mul, Nat.one_mul]
      omega
  have hspec := ComputableInPolyTime.foldlWith_spec
    (par := _root_.id) (list := fun n => List.range (U n))
    (init := fun n => (initC n).code) (step := foldStep)
    ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hU_u)
    hinitU hfoldStepU
    (fun n consumed state =>
      ∃ i ≤ U n, consumed = List.range i ∧ state = (iterC n i).code)
    (fun n => ⟨0, Nat.zero_le _, rfl, rfl⟩)
    (fun n consumed state value hpref hinv => by
      obtain ⟨i, hi, rfl, rfl⟩ := hinv
      have hlen : (List.range i ++ [value]).length ≤ (List.range (U n)).length :=
        hpref.length_le
      simp only [List.length_append, List.length_range, List.length_singleton] at hlen
      have hvalEq : value = i := by
        obtain ⟨tail, htail⟩ := hpref
        have hget := congrArg (fun l : List ℕ => l[i]?) htail
        simp only [List.append_assoc,
          List.getElem?_append_right (by simp : (List.range i).length ≤ i),
          List.length_range, Nat.sub_self, List.cons_append, List.getElem?_cons_zero,
          List.getElem?_range (by omega : i < U n)] at hget
        exact Option.some.inj hget
      rw [hvalEq]
      refine ⟨i + 1, by omega, by rw [List.range_succ], ?_⟩
      exact Boolean.compCode_code (stepC n i) (iterC n i))
    hsizePoly
    (fun n consumed state _ hinv => by
      obtain ⟨i, hi, -, rfl⟩ := hinv
      have hlen := Boolean.length_encCode_le (iterC n i)
      have hsz : (iterC n i).size ≤ maxSz n :=
        (hiterSize n i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
      have hmono : 2 * (iterC n i).size * (23 + 8 * (N n + (iterC n i).size)) + 1 +
          M n * (2 * (N n + (iterC n i).size) + 1) ≤ sizeBound n := by
        dsimp only [sizeBound]
        have h1 : 23 + 8 * (N n + (iterC n i).size) ≤ 23 + 8 * (N n + maxSz n) := by omega
        have h2 : 2 * (iterC n i).size * (23 + 8 * (N n + (iterC n i).size)) ≤
            2 * maxSz n * (23 + 8 * (N n + maxSz n)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hsz) h1
        have h3 : M n * (2 * (N n + (iterC n i).size) + 1) ≤
            M n * (2 * (N n + maxSz n) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      exact hlen.trans hmono)
  refine computableInPolyTime_congr_fun hspec.1 fun n => ?_
  obtain ⟨i, -, hrange, hst⟩ := hspec.2 n
  have hi : i = U n := by
    have := congrArg List.length hrange
    simpa using this.symm
  subst hi
  exact hst.symm

private theorem witness_logInd {L : List (NumTerm 0)} {k₀ k₁ : ℕ} {Γ : List (SigmaB1 L)}
    (b s : NumTerm 0) (Φ : SigmaB0 (s :: NumTerm.bitLen b :: L) 0)
    (ih₀ : SequentWitness k₀ Γ [⟨s, substCounterFalse s (NumTerm.bitLen b) Φ⟩])
    (ih₁ : SequentWitness k₁
      (SigmaB1.ofSigmaB0 (isValidStepCounter (L := L) (NumTerm.bitLen b)) ::
        ⟨s, Φ⟩ :: Γ.map (SigmaB1.weakenHead (NumTerm.bitLen b)))
      [⟨s, shiftCounter s (NumTerm.bitLen b) Φ⟩]) :
    SequentWitness (max k₀ (k₁ + 1)) Γ [⟨s, substCounterTrue s (NumTerm.bitLen b) Φ⟩] := by
  obtain ⟨c₀, C₀, hU₀, hd₀, hsat₀⟩ := ih₀
  obtain ⟨c₁, C₁, hU₁, hd₁, hsat₁⟩ := ih₁
  let uLen := NumTerm.bitLen b
  let U (n : ℕ) := uLen.evalClosed n
  let S (n : ℕ) := s.evalClosed n
  let G (n : ℕ) := totalLen (Γ.map SigmaB1.bound) n
  let LN (n : ℕ) := totalLen L n
  let N (n : ℕ) := G n + LN n
  let M (n : ℕ) := S n + N n
  let projS0 (n : ℕ) : Circuit Boolean.signature (S n + 0) (S n) :=
    Circuit.wiring Boolean.signature fun i => Fin.castAdd 0 i
  let initC (n : ℕ) : Circuit Boolean.signature (N n) (M n) :=
    ((projS0 n).comp (C₀ n)).append (Circuit.id Boolean.signature (N n))
  let stepWire (n : ℕ) : Circuit Boolean.signature
      (U n + M n)
      (totalLen ((SigmaB1.ofSigmaB0 (isValidStepCounter (L := L) uLen) ::
        ⟨s, Φ⟩ :: Γ.map (SigmaB1.weakenHead uLen)).map SigmaB1.bound) n +
        totalLen (uLen :: L) n) :=
    Circuit.wiring Boolean.signature fun i =>
      if h1 : i.val < S n + G n then
        ⟨U n + i.val, by
          dsimp only [M, N]
          omega⟩
      else if h2 : i.val < S n + G n + U n then
        ⟨i.val - (S n + G n), by
          dsimp only [M, N]
          omega⟩
      else
        ⟨i.val, by
          have hi := i.isLt
          have heq : totalLen ((Γ.map (SigmaB1.weakenHead uLen)).map SigmaB1.bound) n = G n :=
            totalLen_weakenHead uLen Γ n
          change i.val < (0 + (S n + totalLen ((Γ.map (SigmaB1.weakenHead uLen)).map
            SigmaB1.bound) n)) + (U n + LN n) at hi
          dsimp only [M, N]
          omega⟩
  let projWX (n : ℕ) : Circuit Boolean.signature (M n) (N n) :=
    Circuit.wiring Boolean.signature fun i => Fin.natAdd (S n) i
  let stepC (n t : ℕ) : Circuit Boolean.signature (M n) (M n) :=
    ((projS0 n).comp ((C₁ n).comp ((stepWire n).comp
      ((unaryCounterCircuit (M n) (U n) t).append (Circuit.id Boolean.signature (M n)))))).append
      (projWX n)
  let iterC (n : ℕ) : ℕ → Circuit Boolean.signature (N n) (M n) :=
    Nat.rec (initC n) fun t acc => (stepC n t).comp acc
  let projFinal (n : ℕ) : Circuit Boolean.signature (M n) (S n + 0) :=
    Circuit.wiring Boolean.signature fun i => Fin.castAdd (N n) (Fin.cast (Nat.add_zero _) i)
  let C (n : ℕ) : Circuit Boolean.signature (N n) (S n + 0) :=
    (projFinal n).comp (iterC n (U n))
  have hU_poly : ComputableInPolyTime U encUnary encUnary := uLen.computableInPolyTime_evalClosed
  have hS_poly : ComputableInPolyTime S encUnary encUnary := s.computableInPolyTime_evalClosed
  have hG_poly : ComputableInPolyTime G encUnary encUnary :=
    computableInPolyTime_totalLen (Γ.map SigmaB1.bound)
  have hN_u : ComputableInPolyTime N encUnary encUnary :=
    computableInPolyTime_sequentInLen_unary Γ
  have hN_b : ComputableInPolyTime N encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp hN_u
  have hM_u : ComputableInPolyTime M encUnary encUnary :=
    ComputableInPolyTime.unary_add' hS_poly hN_u
  have hM_b : ComputableInPolyTime M encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp hM_u
  have hpS0U : ComputableInPolyTime (fun n => (projS0 n).code) encUnary Boolean.encCode :=
    Circuit.computableInPolyTime_code_wiring hS_poly
      (Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary S)))
  have hinitU : ComputableInPolyTime (fun n => (initC n).code) encUnary Boolean.encCode :=
    Circuit.computableInPolyTime_code_append hN_b
      (Circuit.computableInPolyTime_code_comp hN_b hpS0U hU₀)
      (Circuit.computableInPolyTime_code_id hN_u)
  have hstepWireU : ComputableInPolyTime (fun n => (stepWire n).code) encUnary Boolean.encCode := by
    let outFn (n : ℕ) :=
      totalLen ((SigmaB1.ofSigmaB0 (isValidStepCounter (L := L) uLen) ::
        ⟨s, Φ⟩ :: Γ.map (SigmaB1.weakenHead uLen)).map SigmaB1.bound) n +
        totalLen (uLen :: L) n
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outFn))
    have hval := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary outFn))
    have hSG := ComputableInPolyTime.unary_add' (hS_poly.comp hfst) (hG_poly.comp hfst)
    have hUp := hU_poly.comp hfst
    have hcond1 := ComputableInPolyTime.unary_lt' hval hSG
    have hcond2 := ComputableInPolyTime.unary_lt' hval (ComputableInPolyTime.unary_add' hSG hUp)
    have hb1 := ComputableInPolyTime.unary_add' hUp hval
    have hb2 := ComputableInPolyTime.unary_sub' hval hSG
    have hidx : ComputableInPolyTime
        (fun q : Σ n, Fin (outFn n) =>
          (if h1 : q.2.val < S q.1 + G q.1 then
            (⟨U q.1 + q.2.val, by
              dsimp only [M, N]
              omega⟩ : Fin (U q.1 + M q.1))
          else if h2 : q.2.val < S q.1 + G q.1 + U q.1 then
            ⟨q.2.val - (S q.1 + G q.1), by
              dsimp only [M, N]
              omega⟩
          else
            ⟨q.2.val, by
              have hi := q.2.isLt
              have heq : totalLen ((Γ.map (SigmaB1.weakenHead uLen)).map SigmaB1.bound) q.1 =
                  G q.1 := totalLen_weakenHead uLen Γ q.1
              change q.2.val < (0 + (S q.1 + totalLen ((Γ.map (SigmaB1.weakenHead uLen)).map
                SigmaB1.bound) q.1)) + (U q.1 + LN q.1) at hi
              dsimp only [M, N]
              omega⟩).val)
        (Circuit.encWithFinUnary encUnary outFn) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (computableInPolyTime_congr_fun (hcond1.ite hb1 (hcond2.ite hb2 hval)) fun q => by
          by_cases h1 : q.2.val < S q.1 + G q.1
          · simp [h1]
          · by_cases h2 : q.2.val < S q.1 + G q.1 + U q.1 <;> simp [h1, h2])
    exact Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_sequentInLen_unary
        (SigmaB1.ofSigmaB0 (isValidStepCounter (L := L) uLen) ::
          ⟨s, Φ⟩ :: Γ.map (SigmaB1.weakenHead uLen))) hidx
  have hpWXU : ComputableInPolyTime (fun n => (projWX n).code) encUnary Boolean.encCode := by
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary N))
    have hval := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encUnary N))
    exact Circuit.computableInPolyTime_code_wiring hN_u
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (hS_poly.comp hfst) hval))
  have hstepU : ComputableInPolyTime (fun p : ℕ × ℕ => (stepC p.1 p.2).code)
      (encPair encUnary encUnary) Boolean.encCode := by
    have h1 := ComputableInPolyTime.fst encUnary encUnary
    have h2 := ComputableInPolyTime.snd encUnary encUnary
    have hMb := hM_b.comp h1
    exact Circuit.computableInPolyTime_code_append hMb
      (Circuit.computableInPolyTime_code_comp hMb (hpS0U.comp h1)
        (Circuit.computableInPolyTime_code_comp hMb (hU₁.comp h1)
          (Circuit.computableInPolyTime_code_comp hMb (hstepWireU.comp h1)
            (Circuit.computableInPolyTime_code_append hMb
              (computableInPolyTime_code_unaryCounterCircuit hMb (hU_poly.comp h1) h2)
              (Circuit.computableInPolyTime_code_id (hM_u.comp h1))))))
      (hpWXU.comp h1)
  have hiterU : ComputableInPolyTime (fun n => (iterC n (U n)).code) encUnary Boolean.encCode :=
    computableInPolyTime_iterCompCode (initC := initC) (stepC := stepC)
      hN_b hU_poly
      ((polynomiallyBounded_totalLen (Γ.map SigmaB1.bound)).add (polynomiallyBounded_totalLen L))
      (s.polynomiallyBounded_evalClosed.add
        ((polynomiallyBounded_totalLen (Γ.map SigmaB1.bound)).add (polynomiallyBounded_totalLen L)))
      uLen.polynomiallyBounded_evalClosed
      hinitU hstepU
      (fun n => (C₁ n).size + 2)
      ((polynomiallyBounded_size_of_code hU₁).add (.const 2))
      (fun n t => by
        change ((((2 + 0) + 0) + (C₁ n).size) + 0) + 0 ≤ (C₁ n).size + 2
        omega)
  have hpFinalU : ComputableInPolyTime (fun n => (projFinal n).code) encUnary Boolean.encCode :=
    Circuit.computableInPolyTime_code_wiring
      (ComputableInPolyTime.unary_add' hS_poly (ComputableInPolyTime.const 0))
      (Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn :=
          Circuit.encWithFinUnary encUnary (fun n => S n + 0))))
  have hU : ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode :=
    Circuit.computableInPolyTime_code_comp hN_b hpFinalU hiterU
  obtain ⟨Cb, hCb⟩ := b.bitLen_evalClosed_le
  refine ⟨c₀ + Cb * (c₁ + 1), C, hU, fun n => ?_, fun n W X hΓ => ?_⟩
  · have hiterD : ∀ t, (iterC n t).depth ≤ (C₀ n).depth + t * ((C₁ n).depth + 1) := by
      intro t
      induction t with
      | zero =>
        change (initC n).depth ≤ _
        have h1 := Circuit.depth_append_le ((projS0 n).comp (C₀ n))
          (Circuit.id Boolean.signature (N n))
        have h2 := Circuit.depth_comp_le (projS0 n) (C₀ n)
        have hp : (projS0 n).depth = 0 := Circuit.depth_wiring _
        rw [hp, Nat.zero_add] at h2
        rw [depth_id_eq, max_eq_left (Nat.zero_le _)] at h1
        dsimp only [initC]
        omega
      | succ t ih =>
        have hstepD : (stepC n t).depth ≤ (C₁ n).depth + 1 := by
          have h1 := Circuit.depth_append_le
            ((projS0 n).comp ((C₁ n).comp ((stepWire n).comp
              ((unaryCounterCircuit (M n) (U n) t).append
                (Circuit.id Boolean.signature (M n))))))
            (projWX n)
          have h2 := Circuit.depth_comp_le (projS0 n)
            ((C₁ n).comp ((stepWire n).comp
              ((unaryCounterCircuit (M n) (U n) t).append
                (Circuit.id Boolean.signature (M n)))))
          have h3 := Circuit.depth_comp_le (C₁ n)
            ((stepWire n).comp
              ((unaryCounterCircuit (M n) (U n) t).append
                (Circuit.id Boolean.signature (M n))))
          have h4 := Circuit.depth_comp_le (stepWire n)
            ((unaryCounterCircuit (M n) (U n) t).append
              (Circuit.id Boolean.signature (M n)))
          have h5 := Circuit.depth_append_le (unaryCounterCircuit (M n) (U n) t)
            (Circuit.id Boolean.signature (M n))
          have h6 := depth_unaryCounterCircuit_le (M n) (U n) t
          have hpS : (projS0 n).depth = 0 := Circuit.depth_wiring _
          have hpSW : (stepWire n).depth = 0 := Circuit.depth_wiring _
          have hpWX : (projWX n).depth = 0 := Circuit.depth_wiring _
          rw [hpWX, max_eq_left (Nat.zero_le _)] at h1
          rw [hpS, Nat.zero_add] at h2
          rw [hpSW, Nat.zero_add] at h4
          rw [depth_id_eq, max_eq_left (Nat.zero_le _)] at h5
          dsimp only [stepC]
          omega
        change ((stepC n t).comp (iterC n t)).depth ≤ _
        have hc := Circuit.depth_comp_le (stepC n t) (iterC n t)
        have hmul : (t + 1) * ((C₁ n).depth + 1) = t * ((C₁ n).depth + 1) + ((C₁ n).depth + 1) :=
          by ring
        omega
    have hfinal : (C n).depth ≤ (C₀ n).depth + U n * ((C₁ n).depth + 1) := by
      dsimp only [C]
      have h1 := Circuit.depth_comp_le (projFinal n) (iterC n (U n))
      have hp : (projFinal n).depth = 0 := Circuit.depth_wiring _
      rw [hp, Nat.zero_add] at h1
      exact h1.trans (hiterD (U n))
    have hC0 : (C₀ n).depth ≤ c₀ * (Nat.log 2 n + 1) ^ max k₀ (k₁ + 1) :=
      (hd₀ n).trans (Nat.mul_le_mul_left c₀ (pow_log_mono (le_max_left k₀ (k₁ + 1))))
    have hC1 : (C₁ n).depth + 1 ≤ (c₁ + 1) * (Nat.log 2 n + 1) ^ k₁ := by
      have h1 := hd₁ n
      have hpow : 1 ≤ (Nat.log 2 n + 1) ^ k₁ := Nat.one_le_pow k₁ _ (by omega)
      nlinarith
    have hUle : U n ≤ Cb * (Nat.log 2 n + 1) := hCb n
    have hstepProd : U n * ((C₁ n).depth + 1) ≤
        Cb * (c₁ + 1) * (Nat.log 2 n + 1) ^ max k₀ (k₁ + 1) := by
      calc U n * ((C₁ n).depth + 1)
          ≤ (Cb * (Nat.log 2 n + 1)) * ((c₁ + 1) * (Nat.log 2 n + 1) ^ k₁) :=
            Nat.mul_le_mul hUle hC1
        _ = Cb * (c₁ + 1) * (Nat.log 2 n + 1) ^ (k₁ + 1) := by rw [pow_succ]; ring
        _ ≤ Cb * (c₁ + 1) * (Nat.log 2 n + 1) ^ max k₀ (k₁ + 1) :=
            Nat.mul_le_mul_left _ (pow_log_mono (le_max_right k₀ (k₁ + 1)))
    calc (C n).depth ≤ (C₀ n).depth + U n * ((C₁ n).depth + 1) := hfinal
      _ ≤ c₀ * (Nat.log 2 n + 1) ^ max k₀ (k₁ + 1) +
          Cb * (c₁ + 1) * (Nat.log 2 n + 1) ^ max k₀ (k₁ + 1) := Nat.add_le_add hC0 hstepProd
      _ = (c₀ + Cb * (c₁ + 1)) * (Nat.log 2 n + 1) ^ max k₀ (k₁ + 1) := (Nat.add_mul _ _ _).symm
  · have hinv : ∀ t ≤ U n,
        let st := (iterC n t).eval Boolean.interpretation (Fin.append W X)
        (fun i : Fin (N n) => st (Fin.natAdd (S n) i)) = Fin.append W X ∧
        Φ.eval n Fin.elim0
          (Fin.append (fun i : Fin (S n) => st (Fin.castAdd (N n) i))
            (Fin.append (unaryCounter (U n) t) X)) = true := by
      intro t
      induction t with
      | zero =>
        intro _
        have hR : (fun i : Fin (N n) =>
            (initC n).eval Boolean.interpretation (Fin.append W X) (Fin.natAdd (S n) i)) =
            Fin.append W X := by
          funext i
          dsimp only [initC]
          rw [Circuit.eval_append, Fin.append_right, eval_id_apply]
        have hL : (fun i : Fin (S n) =>
            (initC n).eval Boolean.interpretation (Fin.append W X) (Fin.castAdd (N n) i)) =
            fun i => (C₀ n).eval Boolean.interpretation (Fin.append W X) (Fin.castAdd 0 i) := by
          funext i
          dsimp only [initC]
          rw [Circuit.eval_append, Fin.append_left, Circuit.eval_comp, eval_wiring_apply]
        refine ⟨hR, ?_⟩
        change Φ.eval n Fin.elim0
          (Fin.append (fun i : Fin (S n) =>
            (initC n).eval Boolean.interpretation (Fin.append W X) (Fin.castAdd (N n) i))
            (Fin.append (unaryCounter (U n) 0) X)) = true
        rw [hL, ← eval_substCounterFalse]
        have h0 := hsat₀ n W X hΓ
        rcases h0 with h0 | hbot
        · exact h0
        · exact False.elim hbot
      | succ t ih =>
        intro ht
        obtain ⟨hWX, hΦ⟩ := ih (by omega)
        let st := (iterC n t).eval Boolean.interpretation (Fin.append W X)
        let S_t : BitString (S n) := fun i => st (Fin.castAdd (N n) i)
        have hst_eq : st = Fin.append S_t (Fin.append W X) := by
          funext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · rw [Fin.append_left]
          · rw [Fin.append_right, ← hWX]
        have hR : (fun i : Fin (N n) =>
            (iterC n (t + 1)).eval Boolean.interpretation (Fin.append W X)
              (Fin.natAdd (S n) i)) = Fin.append W X := by
          funext i
          change ((stepC n t).comp (iterC n t)).eval Boolean.interpretation (Fin.append W X)
            (Fin.natAdd (S n) i) = _
          rw [Circuit.eval_comp]
          change (stepC n t).eval Boolean.interpretation st (Fin.natAdd (S n) i) = _
          dsimp only [stepC]
          rw [Circuit.eval_append, Fin.append_right, eval_wiring_apply]
          exact congrFun hWX i
        refine ⟨hR, ?_⟩
        let wΓ' : BitString (totalLen ((Γ.map (SigmaB1.weakenHead uLen)).map
            SigmaB1.bound) n) :=
          fun i => W (Fin.cast (totalLen_weakenHead uLen Γ n) i)
        let w0 : BitString ((SigmaB1.ofSigmaB0 (isValidStepCounter (L := L) uLen)).bound.evalClosed
            n) := Fin.elim0
        have hstepFeed : (stepWire n).eval Boolean.interpretation
            (((unaryCounterCircuit (M n) (U n) t).append
              (Circuit.id Boolean.signature (M n))).eval Boolean.interpretation st) =
            Fin.append
              (Fin.append w0 (Fin.append S_t wΓ'))
              (Fin.append (unaryCounter (U n) t) X) := by
          funext i
          rw [eval_wiring_apply, Circuit.eval_append]
          have heq : totalLen ((Γ.map (SigmaB1.weakenHead uLen)).map SigmaB1.bound) n = G n :=
            totalLen_weakenHead uLen Γ n
          by_cases h1 : i.val < S n + G n
          · rw [dite_eq_left h1]
            have hL : (⟨U n + i.val, by dsimp only [M, N]; omega⟩ : Fin (U n + M n)) =
                Fin.natAdd (U n) ⟨i.val, by dsimp only [M, N]; omega⟩ := Fin.ext rfl
            rw [hL, Fin.append_right, eval_id_apply, hst_eq]
            by_cases h1a : i.val < S n
            · have hA : (⟨i.val, by dsimp only [M, N]; omega⟩ : Fin (M n)) =
                  Fin.castAdd (N n) ⟨i.val, h1a⟩ := Fin.ext rfl
              have hR' : i = Fin.castAdd (totalLen (uLen :: L) n)
                  (Fin.natAdd
                    ((SigmaB1.ofSigmaB0 (isValidStepCounter (L := L) uLen)).bound.evalClosed n)
                    (Fin.castAdd _ ⟨i.val, h1a⟩)) :=
                Fin.ext (by change i.val = 0 + i.val; omega)
              rw [hA, Fin.append_left]
              conv_rhs => rw [hR', Fin.append_left, Fin.append_right, Fin.append_left]
            · have hsub : i.val - S n < G n := by omega
              have hA : (⟨i.val, by dsimp only [M, N]; omega⟩ : Fin (M n)) =
                  Fin.natAdd (S n) (Fin.castAdd (LN n) ⟨i.val - S n, hsub⟩) :=
                Fin.ext (by dsimp; omega)
              have hR' : i = Fin.castAdd (totalLen (uLen :: L) n)
                  (Fin.natAdd
                    ((SigmaB1.ofSigmaB0 (isValidStepCounter (L := L) uLen)).bound.evalClosed n)
                    (Fin.natAdd (S n) ⟨i.val - S n, by omega⟩)) :=
                Fin.ext (by change i.val = 0 + (S n + (i.val - S n)); omega)
              rw [hA, Fin.append_right, Fin.append_left]
              conv_rhs => rw [hR', Fin.append_left, Fin.append_right, Fin.append_right]
              rfl
          · rw [dite_eq_right h1]
            by_cases h2 : i.val < S n + G n + U n
            · rw [dite_eq_left h2]
              have hsub : i.val - (S n + G n) < U n := by omega
              have hL : (⟨i.val - (S n + G n), by dsimp only [M, N]; omega⟩ : Fin (U n + M n)) =
                  Fin.castAdd (M n) ⟨i.val - (S n + G n), hsub⟩ := Fin.ext rfl
              have hR' : i = Fin.natAdd
                  (totalLen ((SigmaB1.ofSigmaB0 (isValidStepCounter (L := L) uLen) ::
                    ⟨s, Φ⟩ :: Γ.map (SigmaB1.weakenHead uLen)).map SigmaB1.bound) n)
                  (Fin.castAdd (LN n) ⟨i.val - (S n + G n), hsub⟩) := by
                apply Fin.ext
                change i.val = (0 + (S n + totalLen ((Γ.map (SigmaB1.weakenHead uLen)).map
                  SigmaB1.bound) n)) + (i.val - (S n + G n))
                omega
              rw [hL, Fin.append_left, eval_unaryCounterCircuit]
              have hRR := Fin.append_right (Fin.append w0 (Fin.append S_t wΓ'))
                (Fin.append (unaryCounter (U n) t) X)
                (Fin.castAdd (LN n) ⟨i.val - (S n + G n), hsub⟩)
              conv_rhs => rw [hR']
              exact (hRR.trans (Fin.append_left _ _ _)).symm
            · rw [dite_eq_right h2]
              have hsub : i.val - (S n + G n + U n) < LN n := by
                have hi := i.isLt
                change i.val < (0 + (S n + totalLen ((Γ.map (SigmaB1.weakenHead uLen)).map
                  SigmaB1.bound) n)) + (U n + LN n) at hi
                omega
              have hL : (⟨i.val, by
                  have hi := i.isLt
                  change i.val < (0 + (S n + totalLen ((Γ.map (SigmaB1.weakenHead uLen)).map
                    SigmaB1.bound) n)) + (U n + LN n) at hi
                  dsimp only [M, N]
                  omega⟩ : Fin (U n + M n)) =
                  Fin.natAdd (U n)
                    (Fin.natAdd (S n) (Fin.natAdd (G n)
                      ⟨i.val - (S n + G n + U n), hsub⟩)) := by
                apply Fin.ext
                change i.val = U n + (S n + (G n + (i.val - (S n + G n + U n))))
                omega
              have hR' : i = Fin.natAdd
                  (totalLen ((SigmaB1.ofSigmaB0 (isValidStepCounter (L := L) uLen) ::
                    ⟨s, Φ⟩ :: Γ.map (SigmaB1.weakenHead uLen)).map SigmaB1.bound) n)
                  (Fin.natAdd (U n) ⟨i.val - (S n + G n + U n), hsub⟩) := by
                apply Fin.ext
                change i.val = (0 + (S n + totalLen ((Γ.map (SigmaB1.weakenHead uLen)).map
                  SigmaB1.bound) n)) + (U n + (i.val - (S n + G n + U n)))
                omega
              rw [hL, Fin.append_right, eval_id_apply, hst_eq, Fin.append_right, Fin.append_right]
              have hRR := Fin.append_right (Fin.append w0 (Fin.append S_t wΓ'))
                (Fin.append (unaryCounter (U n) t) X)
                (Fin.natAdd (U n) ⟨i.val - (S n + G n + U n), hsub⟩)
              conv_rhs => rw [hR']
              exact (hRR.trans (Fin.append_right _ _ _)).symm
        have hAnte : AnteSat n (Fin.append (unaryCounter (U n) t) X)
            (SigmaB1.ofSigmaB0 (isValidStepCounter (L := L) uLen) ::
              ⟨s, Φ⟩ :: Γ.map (SigmaB1.weakenHead uLen))
            (Fin.append w0 (Fin.append S_t wΓ')) := by
          rw [anteSat_cons_append, anteSat_cons_append]
          refine ⟨(SigmaB0.eval_weakenHead (NumTerm.const 0) _ (n := n) Fin.elim0 _ _).trans
            (eval_isValidStepCounter_unaryCounter uLen n t (by dsimp only [U] at ht; omega) X), hΦ,
            (anteSat_weakenHead uLen n (unaryCounter (U n) t) X Γ W).mpr hΓ⟩
        have hnext := hsat₁ n (Fin.append w0 (Fin.append S_t wΓ'))
          (Fin.append (unaryCounter (U n) t) X) hAnte
        rcases hnext with hnext | hbot
        · rw [eval_shiftCounter] at hnext
          have hSnext : (fun i : Fin (S n) =>
              (iterC n (t + 1)).eval Boolean.interpretation (Fin.append W X)
                (Fin.castAdd (N n) i)) =
              fun i => (C₁ n).eval Boolean.interpretation
                (Fin.append (Fin.append w0 (Fin.append S_t wΓ'))
                  (Fin.append (unaryCounter (U n) t) X)) (Fin.castAdd 0 i) := by
            funext i
            change ((stepC n t).comp (iterC n t)).eval Boolean.interpretation (Fin.append W X)
              (Fin.castAdd (N n) i) = _
            rw [Circuit.eval_comp]
            change (stepC n t).eval Boolean.interpretation st (Fin.castAdd (N n) i) = _
            dsimp only [stepC]
            rw [Circuit.eval_append, Fin.append_left, Circuit.eval_comp, Circuit.eval_comp,
              Circuit.eval_comp, hstepFeed, eval_wiring_apply]
          rw [hSnext]
          exact hnext
        · exact False.elim hbot
    refine Or.inl ?_
    have hfin := (hinv (U n) le_rfl).2
    rw [← eval_substCounterTrue] at hfin
    have hCeq : (fun i : Fin (S n) =>
        (C n).eval Boolean.interpretation (Fin.append W X)
          (Fin.castAdd (totalLen (([] : List (SigmaB1 L)).map SigmaB1.bound) n) i)) =
        fun i => (iterC n (U n)).eval Boolean.interpretation (Fin.append W X)
          (Fin.castAdd (N n) i) := by
      funext i
      dsimp only [C]
      rw [Circuit.eval_comp, eval_wiring_apply]
      rfl
    rw [hCeq]
    exact hfin

/-! #### Main witnessing theorem and single-string corollaries -/

private theorem witness_sigmaB0Import {L : List (NumTerm 0)}
    (θ : SigmaB0 L 0) (φ : SigmaB1 L) :
    SequentWitness 1 [SigmaB1.ofSigmaB0 θ, φ]
      [⟨φ.bound, .and (θ.weakenHead φ.bound) φ.matrix⟩] := by
  let C (n : ℕ) : Circuit Boolean.signature
      (totalLen ([SigmaB1.ofSigmaB0 θ, φ].map SigmaB1.bound) n + totalLen L n)
      (totalLen ([⟨φ.bound, .and (θ.weakenHead φ.bound) φ.matrix⟩].map SigmaB1.bound) n) :=
    Circuit.wiring Boolean.signature fun i =>
      ⟨i.val, by
        have hi := i.isLt
        change i.val < φ.bound.evalClosed n + 0 at hi
        change i.val < (0 + (φ.bound.evalClosed n + 0)) + totalLen L n
        omega⟩
  refine ⟨0, C, ?_, fun n => by simp [C], fun n W X hΓ => ?_⟩
  · exact Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_totalLen
        ([⟨φ.bound, .and (θ.weakenHead φ.bound) φ.matrix⟩].map SigmaB1.bound))
      (Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn :=
          Circuit.encWithFinUnary encUnary
            (totalLen ([⟨φ.bound, .and (θ.weakenHead φ.bound) φ.matrix⟩].map SigmaB1.bound)))))
  · refine Or.inl ?_
    have hθ : θ.eval n Fin.elim0 X = true :=
      (SigmaB0.eval_weakenHead (NumTerm.const 0) θ (n := n) Fin.elim0 _ X).symm.trans hΓ.1
    have hYeq : (fun i : Fin (φ.bound.evalClosed n) =>
        (C n).eval Boolean.interpretation (Fin.append W X)
          (Fin.castAdd (totalLen (([] : List (SigmaB1 L)).map SigmaB1.bound) n) i)) =
        fun i => W (Fin.natAdd ((SigmaB1.ofSigmaB0 θ).bound.evalClosed n) (Fin.castAdd _ i)) := by
      funext i
      rw [eval_wiring_apply]
      have hL : (⟨(Fin.castAdd (totalLen (([] : List (SigmaB1 L)).map SigmaB1.bound) n) i).val,
          by
            have hi := i.isLt
            change i.val < (0 + (φ.bound.evalClosed n + 0)) + totalLen L n
            omega⟩ : Fin (totalLen ([SigmaB1.ofSigmaB0 θ, φ].map SigmaB1.bound) n +
              totalLen L n)) =
          Fin.castAdd (totalLen L n)
            (Fin.natAdd ((SigmaB1.ofSigmaB0 θ).bound.evalClosed n)
              (Fin.castAdd (totalLen (([] : List (SigmaB1 L)).map SigmaB1.bound) n) i)) :=
        Fin.ext (by change i.val = 0 + i.val; omega)
      rw [hL, Fin.append_left]
    simp only [SigmaB0.eval, Bool.and_eq_true, SigmaB0.eval_weakenHead]
    rw [hYeq]
    exact ⟨hθ, hΓ.2.1⟩

/-- **Constructive `Σ^B_1` witnessing theorem for bounded arithmetic**: every derivation of a
`Σ^B_1` sequent `Γ ⊢ Δ` at level `k` in `VNC¹` (`allowLogInd = false`, `k = 1`) or `D¹₂`
(`allowLogInd = true`, arbitrary `k`) yields a polynomial-time uniform `O((log n + 1)^k)`-depth
Boolean circuit family mapping antecedent witnesses for `Γ` and context strings `L` to valid
succedent witnesses for `Δ`. -/
theorem Derivation.witnessing {allowLogInd : Bool} {k : ℕ} {L : List (NumTerm 0)}
    {Γ Δ : List (SigmaB1 L)} (d : Derivation allowLogInd k Γ Δ) :
    SequentWitness k Γ Δ := by
  induction d with
  | ax φ => exact witness_ax φ
  | weakL φ _ ih => exact witness_weakL φ ih
  | weakR φ _ ih => exact witness_weakR φ ih
  | exchangeL φ ψ _ ih => exact witness_exchangeL φ ψ ih
  | exchangeR φ ψ _ ih => exact witness_exchangeR φ ψ ih
  | contractL φ _ ih => exact witness_contractL φ ih
  | contractR φ _ ih => exact witness_contractR φ ih
  | cut φ _ _ ih₁ ih₂ => exact witness_cut φ ih₁ ih₂
  | sigmaB0Valid ψ hvalid => exact witness_sigmaB0Valid ψ hvalid
  | sigmaB0Cases θ _ _ ih₁ ih₂ => exact witness_sigmaB0Cases θ ih₁ ih₂
  | sigmaB1Implies φ ψ hb himp => exact witness_sigmaB1Implies φ ψ hb himp
  | sigmaB0Import θ φ => exact witness_sigmaB0Import θ φ
  | existsL φ _ ih => exact witness_existsL φ ih
  | comp b ψ => exact witness_comp b ψ
  | mfv mTerm g₀ g₁ inp => exact witness_mfv mTerm g₀ g₁ inp
  | logInd b s Φ _ _ ih₀ ih₁ => exact witness_logInd b s Φ ih₀ ih₁

private theorem bitString_ofList_ofFn {m : ℕ} (v : BitString m) :
    BitString.ofList m (List.ofFn v) = v := by
  funext i
  simp [BitString.ofList]

private theorem eval_ofList_ofFn_eq {out : ℕ → ℕ}
    (C : ∀ n, Circuit Boolean.signature n (out n)) {n : ℕ} (x : BitString n) :
    List.ofFn ((C (List.ofFn x).length).eval Boolean.interpretation
      (BitString.ofList (List.ofFn x).length (List.ofFn x))) =
    List.ofFn ((C n).eval Boolean.interpretation x) := by
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  generalize hy : List.ofFn x = y at hlen ⊢
  cases hlen
  have hx : BitString.ofList y.length y = x := by
    funext i
    change y.getD i.val false = x i
    have hget : y.getD i.val false = (List.ofFn x).getD i.val false :=
      congrArg (fun l : List Bool => l.getD i.val false) hy.symm
    rw [hget, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [i.isLt]
  rw [hx]

/-- **General `Σ^B_1` witnessing theorem**: from any `D¹₂` (or `VNC¹`) derivation of a closed
single-string `Σ^B_1` sentence `⊢ ∃ Y (|Y| = b), φ(Y, X)` at level `k`, extract a total
polynomial-time uniform `FNC^k` bitstring function `f` producing a valid witness `f x` of length
`b(|x|)` for every input `x : List Bool`. -/
theorem Derivation.witnessing_FNC {allowLogInd : Bool} {k : ℕ}
    (φ : SigmaB1 [NumTerm.len]) (d : Derivation allowLogInd k [] [φ]) :
    ∃ f : List Bool → List Bool,
      InPUniformFNC k f ∧
      ∀ x : List Bool,
        (f x).length = φ.bound.evalClosed x.length ∧
        φ.matrix.eval x.length Fin.elim0
          (Fin.append (BitString.ofList (φ.bound.evalClosed x.length) (f x))
            (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true := by
  obtain ⟨c, C0, hU0, hd0, hsat0⟩ := d.witnessing
  let inW (n : ℕ) : Circuit Boolean.signature n
      (totalLen (([] : List (SigmaB1 [NumTerm.len])).map SigmaB1.bound) n +
        totalLen [NumTerm.len] n) :=
    Circuit.wiring Boolean.signature fun i =>
      ⟨i.val, by
        have := i.isLt
        change i.val < 0 + (n + 0) at this
        omega⟩
  let outW (n : ℕ) : Circuit Boolean.signature
      (totalLen ([φ].map SigmaB1.bound) n) (φ.bound.evalClosed n) :=
    Circuit.wiring Boolean.signature fun i => Fin.castAdd 0 i
  let C (n : ℕ) : Circuit Boolean.signature n (φ.bound.evalClosed n) :=
    (outW n).comp ((C0 n).comp (inW n))
  let f (x : List Bool) : List Bool :=
    List.ofFn ((C x.length).eval Boolean.interpretation (BitString.ofList x.length x))
  have hinWU : ComputableInPolyTime (fun n => (inW n).code) encUnary Boolean.encCode :=
    Circuit.computableInPolyTime_code_wiring
      (computableInPolyTime_sequentInLen_unary (L := [NumTerm.len]) [])
      (Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn :=
          Circuit.encWithFinUnary encUnary
            (fun n => totalLen (([] : List (SigmaB1 [NumTerm.len])).map SigmaB1.bound) n +
              totalLen [NumTerm.len] n))))
  have houtWU : ComputableInPolyTime (fun n => (outW n).code) encUnary Boolean.encCode :=
    Circuit.computableInPolyTime_code_wiring φ.bound.computableInPolyTime_evalClosed
      (Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn :=
          Circuit.encWithFinUnary encUnary (fun n => φ.bound.evalClosed n))))
  have hU : IsPolyTimeUniform Boolean.encOp C :=
    Circuit.computableInPolyTime_code_comp computableInPolyTime_unaryToNat houtWU
      (Circuit.computableInPolyTime_code_comp computableInPolyTime_unaryToNat hU0 hinWU)
  have hcomp : ComputesFamily Boolean.interpretation C f := fun n x =>
    eval_ofList_ofFn_eq C x
  have hFNC : InPUniformFNC k f :=
    ⟨fun n => φ.bound.evalClosed n, c, C, hU, hcomp, fun n => by
      have h1 := Circuit.depth_comp_le (outW n) ((C0 n).comp (inW n))
      have h2 := Circuit.depth_comp_le (C0 n) (inW n)
      simp only [outW, inW, Circuit.depth_wiring, Nat.zero_add, Nat.add_zero] at h1 h2
      exact (h1.trans h2).trans (hd0 n)⟩
  refine ⟨f, hFNC, fun x => ⟨hcomp.length_eq x, ?_⟩⟩
  have hX : (inW x.length).eval Boolean.interpretation (BitString.ofList x.length x) =
      Fin.append (Fin.elim0 : BitString (totalLen (([] : List (SigmaB1 [NumTerm.len])).map
        SigmaB1.bound) x.length))
        (BitString.ofList (totalLen [NumTerm.len] x.length) x) := by
    funext i
    rw [eval_wiring_apply]
    refine Fin.addCases (fun a => a.elim0) (fun b => ?_) i
    have hR : Fin.append (Fin.elim0 : BitString (totalLen (([] : List (SigmaB1 [NumTerm.len])).map
        SigmaB1.bound) x.length))
        (BitString.ofList (totalLen [NumTerm.len] x.length) x)
        (Fin.natAdd (totalLen (([] : List (SigmaB1 [NumTerm.len])).map SigmaB1.bound) x.length) b) =
        BitString.ofList (totalLen [NumTerm.len] x.length) x b :=
      Fin.append_right _ _ b
    rw [hR]
    simp [BitString.ofList]
  have hY : BitString.ofList (φ.bound.evalClosed x.length) (f x) =
      fun i => (C0 x.length).eval Boolean.interpretation
        (Fin.append (Fin.elim0 : BitString (totalLen (([] : List (SigmaB1 [NumTerm.len])).map
          SigmaB1.bound) x.length))
          (BitString.ofList (totalLen [NumTerm.len] x.length) x))
        (Fin.castAdd (totalLen (([] : List (SigmaB1 [NumTerm.len])).map SigmaB1.bound) x.length)
          i) := by
    dsimp only [f]
    rw [bitString_ofList_ofFn]
    funext i
    dsimp only [C]
    rw [Circuit.eval_comp, Circuit.eval_comp, hX, eval_wiring_apply]
    rfl
  rw [hY]
  have hsat := hsat0 x.length (Fin.elim0 : BitString _)
    (BitString.ofList (totalLen [NumTerm.len] x.length) x) trivial
  rcases hsat with hsat | hbot
  · exact hsat
  · exact False.elim hbot

/-- **`VNC¹` witnessing theorem**: every `Σ^B_1`-definable total function provable in `VNC¹` is
witnessed by a polynomial-time uniform `FNC¹` circuit family. -/
theorem VNC1_witnessing (φ : SigmaB1 [NumTerm.len]) (d : Derivation false 1 [] [φ]) :
    ∃ f : List Bool → List Bool,
      InPUniformFNC 1 f ∧
      ∀ x : List Bool,
        (f x).length = φ.bound.evalClosed x.length ∧
        φ.matrix.eval x.length Fin.elim0
          (Fin.append (BitString.ofList (φ.bound.evalClosed x.length) (f x))
            (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true :=
  d.witnessing_FNC φ

/-- **`D¹₂` level-`k` witnessing theorem**: every `Σ^B_1`-definable total function provable in
`D¹₂` with induction nesting level `k` is witnessed by a polynomial-time uniform `FNC^k` circuit
family. -/
theorem D12_witnessing {k : ℕ} (φ : SigmaB1 [NumTerm.len]) (d : Derivation true k [] [φ]) :
    ∃ f : List Bool → List Bool,
      InPUniformFNC k f ∧
      ∀ x : List Bool,
        (f x).length = φ.bound.evalClosed x.length ∧
        φ.matrix.eval x.length Fin.elim0
          (Fin.append (BitString.ofList (φ.bound.evalClosed x.length) (f x))
            (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true :=
  d.witnessing_FNC φ

/-- **`D¹₂` witnessing theorem into uniform `FNC`**: every `Σ^B_1`-definable total function
provable in `D¹₂` is witnessed by a polynomial-time uniform `FNC` circuit family. -/
theorem D12_witnessing_FNC {k : ℕ} (φ : SigmaB1 [NumTerm.len]) (d : Derivation true k [] [φ]) :
    ∃ f : List Bool → List Bool,
      InPUniformFNCUnion f ∧
      ∀ x : List Bool,
        (f x).length = φ.bound.evalClosed x.length ∧
        φ.matrix.eval x.length Fin.elim0
          (Fin.append (BitString.ofList (φ.bound.evalClosed x.length) (f x))
            (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true := by
  obtain ⟨f, hf, hspec⟩ := D12_witnessing φ d
  exact ⟨f, ⟨k, hf⟩, hspec⟩

/-- **Characteristic language extraction from bounded arithmetic witnessing**: if a `Σ^B_1`
formula `φ` provable at level `k` together with a `Σ^B_0` output readout `outBit` uniquely
characterizes membership in a language `L`, then `L ∈ PUniformNC (max k 1)`. -/
theorem Derivation.deltaB1_mem_PUniformNC {allowLogInd : Bool} {k : ℕ}
    (L : Language Bool) (φ : SigmaB1 [NumTerm.len])
    (outBit : SigmaB0 (φ.bound :: [NumTerm.len]) 0)
    (d : Derivation allowLogInd k [] [φ])
    (hchar : ∀ (x : List Bool) (y : BitString (φ.bound.evalClosed x.length)),
      φ.matrix.eval x.length Fin.elim0
        (Fin.append y (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true →
      (outBit.eval x.length Fin.elim0
        (Fin.append y (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true ↔
        x ∈ L)) :
    L ∈ PUniformNC (max k 1) := by
  obtain ⟨f, ⟨out, c, C, hU, hcomp, hd⟩, hspec⟩ := d.witnessing_FNC φ
  have hout : ∀ n, out n = φ.bound.evalClosed n := fun n => by
    have h1 := hcomp.length_eq (List.replicate n false)
    have h2 := (hspec (List.replicate n false)).1
    simp only [List.length_replicate] at h1 h2
    omega
  let C' (n : ℕ) : Circuit Boolean.signature n (φ.bound.evalClosed n) :=
    castCircuitOutputs (hout n) (C n)
  let padX (n : ℕ) : Circuit Boolean.signature n (totalLen [NumTerm.len] n) :=
    Circuit.wiring Boolean.signature fun i =>
      ⟨i.val, by
        have := i.isLt
        change i.val < n + 0 at this
        omega⟩
  let dec (n : ℕ) : Circuit Boolean.signature n 1 :=
    (outBit.toCircuit n Fin.elim0).comp ((C' n).append (padX n))
  have hdecU : IsPolyTimeUniform Boolean.encOp dec := by
    have houtC : ComputableInPolyTime (fun n => (outBit.toCircuit n Fin.elim0).code)
        encUnary Boolean.encCode :=
      computableInPolyTime_congr_fun
        (outBit.computableInPolyTime_code_toCircuit (α := ℕ) (enc := encUnary)
          (n := id) (ρ := Fin.elim0) ComputableInPolyTime.id' (fun i => i.elim0))
        fun n => by congr 2; funext i; exact i.elim0
    have hC'U : ComputableInPolyTime (fun n => (C' n).code) encUnary Boolean.encCode :=
      computableInPolyTime_congr_fun hU fun n => code_castCircuitOutputs _ _
    have hpadU : ComputableInPolyTime (fun n => (padX n).code) encUnary Boolean.encCode :=
      Circuit.computableInPolyTime_code_wiring (computableInPolyTime_totalLen [NumTerm.len])
        (Circuit.computableInPolyTime_withFinUnary_val_binary
          (ComputableInPolyTime.id' (encIn :=
            Circuit.encWithFinUnary encUnary (totalLen [NumTerm.len]))))
    exact Circuit.computableInPolyTime_code_comp computableInPolyTime_unaryToNat houtC
      (Circuit.computableInPolyTime_code_append computableInPolyTime_unaryToNat hC'U hpadU)
  obtain ⟨co, hco⟩ := outBit.depth_toCircuit_le (B := fun _ => 0) (PolynomiallyBounded.const 0)
  refine ⟨co + c, dec, hdecU, fun n => ⟨?_, ?_⟩⟩
  · intro x
    funext o
    rw [Subsingleton.elim o 0]
    have hlen : (List.ofFn x).length = n := List.length_ofFn
    have h0 := (hspec (List.ofFn x)).2
    have hiff := hchar (List.ofFn x) (BitString.ofList _ (f (List.ofFn x))) h0
    have hev : (dec n).eval Boolean.interpretation x 0 =
        outBit.eval (List.ofFn x).length Fin.elim0
          (Fin.append
            (BitString.ofList (φ.bound.evalClosed (List.ofFn x).length) (f (List.ofFn x)))
            (BitString.ofList (totalLen [NumTerm.len] (List.ofFn x).length) (List.ofFn x))) := by
      have heval_eq : ∀ (l : List Bool) (hl : l.length = n),
          l = List.ofFn x →
          (dec n).eval Boolean.interpretation x 0 =
            outBit.eval l.length Fin.elim0
              (Fin.append (BitString.ofList (φ.bound.evalClosed l.length) (f l))
                (BitString.ofList (totalLen [NumTerm.len] l.length) l)) := by
        intro l hl hEq
        subst hl
        dsimp only [dec]
        rw [Circuit.eval_comp, SigmaB0.eval_toCircuit, Circuit.eval_append]
        congr 1
        · have hY : (C' l.length).eval Boolean.interpretation x =
              BitString.ofList (φ.bound.evalClosed l.length) (f l) := by
            funext i
            change (C' l.length).eval Boolean.interpretation x i = (f l).getD i.val false
            have hfl : (f l).getD i.val false = (f (List.ofFn x)).getD i.val false :=
              congrArg (fun u : List Bool => (f u).getD i.val false) hEq
            rw [hfl, hcomp l.length x, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
            simp only [C', eval_castCircuitOutputs]
            have hlt : i.val < out l.length := by rw [hout l.length]; exact i.isLt
            simp only [hlt, ↓reduceDIte, Option.getD_some]
            rfl
          have hX : (padX l.length).eval Boolean.interpretation x =
              BitString.ofList (totalLen [NumTerm.len] l.length) l := by
            funext i
            rw [eval_wiring_apply]
            change x ⟨i.val, _⟩ = l.getD i.val false
            have hgl : l.getD i.val false = (List.ofFn x).getD i.val false :=
              congrArg (fun u : List Bool => u.getD i.val false) hEq
            rw [hgl, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
            have hlt : i.val < l.length := by
              have := i.isLt; change i.val < l.length + 0 at this; omega
            simp [hlt]
          rw [hY, hX]
      exact heval_eq (List.ofFn x) hlen rfl
    rw [hev]
    apply Bool.eq_iff_iff.mpr
    simpa [single, Language.slice] using hiff
  · have h1 := Circuit.depth_comp_le (outBit.toCircuit n Fin.elim0) ((C' n).append (padX n))
    have h2 := Circuit.depth_append_le (C' n) (padX n)
    have hpad : (padX n).depth = 0 := Circuit.depth_wiring _
    rw [hpad, max_eq_left (Nat.zero_le _)] at h2
    have hC' : (C' n).depth = (C n).depth := depth_castCircuitOutputs (hout n) (C n)
    have ho := hco n Fin.elim0 (fun i => i.elim0)
    have hlog : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ max k 1 := by
      simpa only [pow_one] using pow_log_mono (n := n) (le_max_right k 1)
    have hC_le : (C n).depth ≤ c * (Nat.log 2 n + 1) ^ max k 1 :=
      (hd n).trans (Nat.mul_le_mul_left c (pow_log_mono (le_max_left k 1)))
    have ho_le : (outBit.toCircuit n Fin.elim0).depth ≤ co * (Nat.log 2 n + 1) ^ max k 1 :=
      ho.trans (Nat.mul_le_mul_left co hlog)
    nlinarith

/-- Every `Δ^B_1`-definable language of `VNC¹` belongs to `PUniformNC 1`. -/
theorem VNC1_deltaB1_mem_PUniformNC_one (L : Language Bool) (φ : SigmaB1 [NumTerm.len])
    (outBit : SigmaB0 (φ.bound :: [NumTerm.len]) 0)
    (d : Derivation false 1 [] [φ])
    (hchar : ∀ (x : List Bool) (y : BitString (φ.bound.evalClosed x.length)),
      φ.matrix.eval x.length Fin.elim0
        (Fin.append y (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true →
      (outBit.eval x.length Fin.elim0
        (Fin.append y (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true ↔
        x ∈ L)) :
    L ∈ PUniformNC 1 :=
  d.deltaB1_mem_PUniformNC L φ outBit hchar

/-- Every `Δ^B_1`-definable language of `D¹₂` belongs to `PUniformNCUnion`. -/
theorem D12_deltaB1_mem_PUniformNCUnion {k : ℕ} (L : Language Bool) (φ : SigmaB1 [NumTerm.len])
    (outBit : SigmaB0 (φ.bound :: [NumTerm.len]) 0)
    (d : Derivation true k [] [φ])
    (hchar : ∀ (x : List Bool) (y : BitString (φ.bound.evalClosed x.length)),
      φ.matrix.eval x.length Fin.elim0
        (Fin.append y (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true →
      (outBit.eval x.length Fin.elim0
        (Fin.append y (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true ↔
        x ∈ L)) :
    L ∈ PUniformNCUnion :=
  Set.mem_iUnion.mpr ⟨max k 1, d.deltaB1_mem_PUniformNC L φ outBit hchar⟩

/-- Every `Δ^B_1`-definable language of `D¹₂` is decidable in deterministic polynomial time. -/
theorem D12_deltaB1_mem_P {k : ℕ} (L : Language Bool) (φ : SigmaB1 [NumTerm.len])
    (outBit : SigmaB0 (φ.bound :: [NumTerm.len]) 0)
    (d : Derivation true k [] [φ])
    (hchar : ∀ (x : List Bool) (y : BitString (φ.bound.evalClosed x.length)),
      φ.matrix.eval x.length Fin.elim0
        (Fin.append y (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true →
      (outBit.eval x.length Fin.elim0
        (Fin.append y (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true ↔
        x ∈ L)) :
    L ∈ P encBits :=
  PUniformNCUnion_subset_P (D12_deltaB1_mem_PUniformNCUnion L φ outBit d hchar)

end Witnessing

/-! ### Concrete non-vacuity derivations in `VNC¹` and `D¹₂` -/

section Examples

/-! #### 1. Bitwise complement via `Σ^B_0`-Comprehension in `V⁰ ⊆ VNC¹` -/

/-- `Σ^B_0` formula defining the `i`-th bit of bitwise complement: `¬X(i)`. -/
def bitwiseNotFormula : SigmaB0 [NumTerm.len] 1 :=
  .not (.bit ⟨0, Nat.succ_pos _⟩ (.var 0))

/-- `Σ^B_1` specification of bitwise complement on single-string inputs. -/
def bitwiseNotSigmaB1 : SigmaB1 [NumTerm.len] :=
  compSigmaB1 NumTerm.len bitwiseNotFormula

/-- Explicit `VNC¹` derivation of bitwise complement via `Σ^B_0`-Comprehension. -/
def bitwiseNot_VNC1_derivation : Derivation false 1 [] [bitwiseNotSigmaB1] :=
  Derivation.comp NumTerm.len bitwiseNotFormula

/-- **Extracted `FNC¹` witness for bitwise complement**: applying `VNC1_witnessing` to
`bitwiseNot_VNC1_derivation` proves `List.map (!·) ∈ InPUniformFNC 1`. -/
theorem bitwiseNot_VNC1_witness : InPUniformFNC 1 (List.map (!·)) := by
  obtain ⟨f, hf, hspec⟩ := VNC1_witnessing bitwiseNotSigmaB1 bitwiseNot_VNC1_derivation
  have hfeq : f = List.map (!·) := by
    funext x
    obtain ⟨hlen, hmat⟩ := hspec x
    have hlen' : (f x).length = x.length := by
      simpa [bitwiseNotSigmaB1, compSigmaB1, NumTerm.evalClosed, NumTerm.eval] using hlen
    refine List.ext_getElem (by simp [hlen']) fun i h₁ h₂ => ?_
    simp only [bitwiseNotSigmaB1, compSigmaB1, bitwiseNotFormula, SigmaB0.eval,
      decide_eq_true_eq] at hmat
    have hi : i < NumTerm.len.eval x.length Fin.elim0 := by
      simpa [NumTerm.eval] using h₂
    have hbit := hmat ⟨i, hi⟩
    simp only [SigmaB0.eval_iff, SigmaB0.eval, SigmaB0.eval_weakenHead, NumTerm.eval,
      Fin.cons_zero, strBit_cons_zero] at hbit
    have hi' : i < NumTerm.len.evalClosed x.length := hi
    rw [dite_eq_left hi'] at hbit
    have hL : BitString.ofList (NumTerm.len.evalClosed x.length) (f x) ⟨i, hi'⟩ = (f x)[i] := by
      simp [BitString.ofList, List.getD_eq_getElem?_getD, h₁]
    have hx : i < x.length := by simpa using h₂
    have hstr : strBit [NumTerm.len] (BitString.ofList (totalLen [NumTerm.len] x.length) x)
        ⟨0, Nat.succ_pos _⟩ i = x[i] := by
      simp only [strBit, List.getElem_cons_zero, dite_eq_left hi']
      simp [BitString.ofList, strOffset, List.getD_eq_getElem?_getD, hx]
    rw [hL, hstr] at hbit
    simp only [beq_iff_eq] at hbit
    rw [List.getElem_map]
    exact hbit
  rwa [← hfeq]

/-! #### 2. Parity via `MFV` in `VNC¹` (strictly beyond `AC⁰`) -/

/-- `Σ^B_1` specification of the `2n`-bit XOR balanced binary tree trace for parity on `X`. -/
def parityTraceSigmaB1 : SigmaB1 [NumTerm.len] :=
  mfvSigmaB1 NumTerm.len .tt .tt (.bit ⟨0, Nat.succ_pos _⟩ (.var 0))

/-- Single-bit `Σ^B_0` readout extracting the root value `T(1)` of the XOR balanced binary tree. -/
def parityReadout : SigmaB0 (parityTraceSigmaB1.bound :: [NumTerm.len]) 0 :=
  SigmaB0.bit ⟨0, Nat.succ_pos _⟩ (.const 1)

/-- Explicit `VNC¹` derivation of the XOR balanced binary tree trace via `MFV`. -/
def parity_VNC1_derivation : Derivation false 1 [] [parityTraceSigmaB1] :=
  Derivation.mfv (L := [NumTerm.len]) NumTerm.len .tt .tt (.bit ⟨0, Nat.succ_pos _⟩ (.var 0))

private def mfvHeapLeaves (m v : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => ∃ d ≤ m, (m + j.val) / 2 ^ d = v

private theorem mfvHeapLeaves_leaf {m v : ℕ} (hm : 2 ≤ m) (hmv : m ≤ v) (hvm : v ≤ 2 * m - 1) :
    mfvHeapLeaves m v = {⟨v - m, by omega⟩} := by
  ext j
  simp only [mfvHeapLeaves, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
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

private theorem mfvHeapLeaves_internal {m v : ℕ} (hm : 2 ≤ m) (hv1 : 1 ≤ v) (hvm : v < m) :
    Disjoint (mfvHeapLeaves m (2 * v)) (mfvHeapLeaves m (2 * v + 1)) ∧
      mfvHeapLeaves m v = mfvHeapLeaves m (2 * v) ∪ mfvHeapLeaves m (2 * v + 1) := by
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
    simp only [mfvHeapLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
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
    simp only [mfvHeapLeaves, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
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

private theorem mfvHeapLeaves_root {m : ℕ} (hm : 2 ≤ m) :
    mfvHeapLeaves m 1 = Finset.univ := by
  ext j
  simp only [mfvHeapLeaves, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have h1 : 2 ^ Nat.log 2 (m + j.val) ≤ m + j.val := Nat.pow_log_le_self 2 (by omega)
  have h2 : m + j.val < 2 ^ (Nat.log 2 (m + j.val) + 1) :=
    Nat.lt_pow_succ_log_self one_lt_two (m + j.val)
  rw [pow_succ] at h2
  have hpos : 0 < 2 ^ Nat.log 2 (m + j.val) := Nat.two_pow_pos _
  have hdiv : (m + j.val) / 2 ^ Nat.log 2 (m + j.val) = 1 :=
    Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).2 (by omega)))
      ((Nat.le_div_iff_mul_le hpos).2 (by omega))
  have hlt : Nat.log 2 (m + j.val) < m := by
    have h2m : 2 * m ≤ 2 ^ m := by
      clear j h1 h2 hpos hdiv
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ n hn ih => rw [pow_succ]; omega
    exact Nat.log_lt_of_lt_pow (by omega) (by omega)
  exact ⟨Nat.log 2 (m + j.val), hlt.le, hdiv⟩

/-- Every valid witness `T` for `parityTraceSigmaB1` has root bit `T(1)` equal to `parity`. -/
theorem parityTrace_readout_iff (x : List Bool)
    (T : BitString (parityTraceSigmaB1.bound.evalClosed x.length))
    (hT : parityTraceSigmaB1.matrix.eval x.length Fin.elim0
      (Fin.append T (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true) :
    parityReadout.eval x.length Fin.elim0
      (Fin.append T (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true ↔
    x ∈ Language.ofSlices parity := by
  have hmem_iff : x ∈ Language.ofSlices parity ↔
      parity x.length (BitString.ofList x.length x) = true := by
    have h1 : List.ofFn (BitString.ofList x.length x) = x := by
      rw [BitString.ofFn_ofList_eq_take]; simp
    have h2 := Language.slice_eq_true_iff (L := Language.ofSlices parity)
      (x := BitString.ofList x.length x)
    rw [Language.slice_ofSlices, h1] at h2
    exact h2.symm
  rw [hmem_iff]
  dsimp only [parityReadout, parityTraceSigmaB1, mfvSigmaB1] at T hT ⊢
  simp only [SigmaB0.eval, Bool.and_eq_true, Bool.not_eq_true', NumTerm.eval] at hT
  obtain ⟨-, hleaf, hint⟩ := hT
  replace hleaf := of_decide_eq_true hleaf
  replace hint := of_decide_eq_true hint
  have hleaf' : ∀ (j : ℕ) (hj : j < x.length),
      T ⟨x.length + j, by change x.length + j < 2 * x.length; omega⟩ =
        BitString.ofList x.length x ⟨j, hj⟩ := by
    intro j hj
    have h := hleaf ⟨j, hj⟩
    have hlt : NumTerm.len.evalClosed x.length + j <
        (NumTerm.mul (NumTerm.const 2) NumTerm.len).evalClosed x.length := by
      change x.length + j < 2 * x.length; omega
    simp only [SigmaB0.eval_iff, SigmaB0.eval, SigmaB0.eval_weakenHead, NumTerm.eval,
      NumTerm.eval_ofClosed, Fin.cons_zero, strBit_cons_zero, dite_eq_left hlt, beq_iff_eq] at h
    have hstrX : strBit [NumTerm.len] (BitString.ofList (totalLen [NumTerm.len] x.length) x)
        ⟨0, Nat.succ_pos _⟩ j = BitString.ofList x.length x ⟨j, hj⟩ := by
      simp [strBit, strOffset, NumTerm.evalClosed, NumTerm.eval, BitString.ofList, hj]
    exact h.trans hstrX
  have hint' : ∀ (v : ℕ) (hv0 : 0 < v) (hvm : v < x.length),
      T ⟨v, by change v < 2 * x.length; omega⟩ =
        (T ⟨2 * v, by change 2 * v < 2 * x.length; omega⟩ ^^
          T ⟨2 * v + 1, by change 2 * v + 1 < 2 * x.length; omega⟩) := by
    intro v hv0 hvm
    have h := hint ⟨v, hvm⟩
    simp only [SigmaB0.eval_imp, SigmaB0.eval_iff, eval_mfvOpSigmaB0, SigmaB0.eval,
      Bool.or_eq_true, Bool.not_eq_true', NumTerm.eval, Fin.cons_zero] at h
    have hpos : ¬ decide (0 < v) = false := by simp [hv0]
    have hiff := h.resolve_left hpos
    have hv_lt : v < (NumTerm.mul (NumTerm.const 2) NumTerm.len).evalClosed x.length := by
      change v < 2 * x.length; omega
    have h2v_lt : 2 * v < (NumTerm.mul (NumTerm.const 2) NumTerm.len).evalClosed x.length := by
      change 2 * v < 2 * x.length; omega
    have h2v1_lt : 2 * v + 1 < (NumTerm.mul (NumTerm.const 2) NumTerm.len).evalClosed x.length := by
      change 2 * v + 1 < 2 * x.length; omega
    have hst : ∀ (k : ℕ) (hk : k < (NumTerm.mul (NumTerm.const 2) NumTerm.len).evalClosed x.length),
        strBit ((NumTerm.const 2).mul NumTerm.len :: [NumTerm.len])
          (Fin.append T (BitString.ofList (totalLen [NumTerm.len] x.length) x))
          ⟨0, Nat.succ_pos _⟩ k = T ⟨k, hk⟩ := fun k hk => by
      rw [strBit_cons_zero]
      exact dite_eq_left hk
    rw [hst v hv_lt, hst (2 * v) h2v_lt, hst (2 * v + 1) h2v1_lt] at hiff
    have hg : (SigmaB0.weakenHead ((NumTerm.const 2).mul NumTerm.len) SigmaB0.tt).eval
        x.length (Fin.cons v Fin.elim0)
        (Fin.append T (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true := rfl
    rw [hg, beq_iff_eq] at hiff
    exact hiff
  by_cases h0 : x.length = 0
  · simp only [SigmaB0.eval, NumTerm.eval]
    rw [strBit_cons_zero]
    have hnot : ¬ 1 < (NumTerm.mul (NumTerm.const 2) NumTerm.len).evalClosed x.length := by
      change ¬ 1 < 2 * x.length; omega
    rw [dite_eq_right hnot]
    have hpar : parity x.length (BitString.ofList x.length x) = false := by
      rw [h0]
      simp [parity, parityOn]
    rw [hpar]
  · have h1lt : 1 < (NumTerm.mul (NumTerm.const 2) NumTerm.len).evalClosed x.length := by
      change 1 < 2 * x.length; omega
    simp only [SigmaB0.eval, NumTerm.eval]
    rw [strBit_cons_zero, dite_eq_left h1lt]
    by_cases h1 : x.length = 1
    · have hT1 := hleaf' 0 (by omega)
      have hT1' : T ⟨1, h1lt⟩ = BitString.ofList x.length x ⟨0, by omega⟩ := by
        have hidx : (⟨1, h1lt⟩ : Fin (((NumTerm.const 2).mul NumTerm.len).evalClosed x.length)) =
            ⟨x.length + 0, by change x.length + 0 < 2 * x.length; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, hT1]
      have hpar : parity x.length (BitString.ofList x.length x) =
          BitString.ofList x.length x ⟨0, by omega⟩ := by
        have huniv : (Finset.univ : Finset (Fin x.length)) = {⟨0, by omega⟩} := by
          ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (by have := j.isLt; omega)
        rw [parity, huniv, parityOn_singleton]
      rw [hT1', hpar]
    · have hm : 2 ≤ x.length := by omega
      have hnode : ∀ (k : ℕ) (v : ℕ) (hv1 : 1 ≤ v) (hvm : v < 2 * x.length),
          2 * x.length - v ≤ k →
          T ⟨v, hvm⟩ = parityOn (mfvHeapLeaves x.length v) (BitString.ofList x.length x) := by
        intro k
        induction k with
        | zero => intro v _ hvm hk; omega
        | succ k ih =>
          intro v hv1 hvm hk
          by_cases hge : x.length ≤ v
          · have hsub : v - x.length < x.length := by omega
            have hTleaf := hleaf' (v - x.length) hsub
            have hidx : (⟨v, hvm⟩ :
                Fin (((NumTerm.const 2).mul NumTerm.len).evalClosed x.length)) =
                ⟨x.length + (v - x.length),
                  by change x.length + (v - x.length) < 2 * x.length; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx, hTleaf, mfvHeapLeaves_leaf hm hge (by omega), parityOn_singleton]
          · have hlt : v < x.length := by omega
            rw [hint' v (by omega) hlt]
            have hl := ih (2 * v) (by omega) (by omega) (by omega)
            have hr := ih (2 * v + 1) (by omega) (by omega) (by omega)
            have hdisj := mfvHeapLeaves_internal hm hv1 hlt
            rw [hl, hr, hdisj.2, parityOn_union hdisj.1]
      have hroot := hnode (2 * x.length) 1 (by omega) h1lt (by omega)
      rw [hroot, mfvHeapLeaves_root hm]
      rfl

/-- **Parity in `PUniformNC 1` via `VNC¹` witnessing**: applying `VNC1_deltaB1_mem_PUniformNC_one`
to `parity_VNC1_derivation` places `parity` in polynomial-time uniform `NC¹`. -/
theorem parity_mem_PUniformNC_one_of_VNC1 : Language.ofSlices parity ∈ PUniformNC 1 :=
  VNC1_deltaB1_mem_PUniformNC_one (Language.ofSlices parity) parityTraceSigmaB1 parityReadout
    parity_VNC1_derivation parityTrace_readout_iff

/-- **Extracted `FNC¹` witness for the XOR tree of parity**: direct application of
`VNC1_witnessing` to `parity_VNC1_derivation`. -/
theorem parity_VNC1_witness :
    ∃ f : List Bool → List Bool,
      InPUniformFNC 1 f ∧
      ∀ x : List Bool,
        (f x).length = 2 * x.length ∧
        ((f x).getD 1 false = true ↔ x ∈ Language.ofSlices parity) := by
  obtain ⟨f, hf, hspec⟩ := VNC1_witnessing parityTraceSigmaB1 parity_VNC1_derivation
  refine ⟨f, hf, fun x => ?_⟩
  obtain ⟨hlen, hmat⟩ := hspec x
  have hiff := parityTrace_readout_iff x (BitString.ofList _ (f x)) hmat
  refine ⟨hlen, ?_⟩
  have hread : parityReadout.eval x.length Fin.elim0
      (Fin.append (BitString.ofList (parityTraceSigmaB1.bound.evalClosed x.length) (f x))
        (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = (f x).getD 1 false := by
    simp only [parityReadout, SigmaB0.eval, NumTerm.eval]
    rw [strBit_cons_zero]
    by_cases h1 : 1 < parityTraceSigmaB1.bound.evalClosed x.length
    · rw [dite_eq_left h1]
      rfl
    · rw [dite_eq_right h1]
      have hle : (f x).length ≤ 1 := by
        have : ¬ 1 < 2 * x.length := h1
        change (f x).length = 2 * x.length at hlen
        omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
  rwa [← hread]

/-- **`VNC¹` witnesses languages strictly outside `AC⁰`**: `parity` is `Δ^B_1`-definable in
`VNC¹` (with a constructive `VNC¹` derivation) yet lies outside nonuniform `AC⁰`. -/
theorem VNC1_deltaB1_not_subset_AC0 :
    ∃ (L : Language Bool) (φ : SigmaB1 [NumTerm.len])
      (outBit : SigmaB0 (φ.bound :: [NumTerm.len]) 0),
      Nonempty (Derivation false 1 [] [φ]) ∧
      (∀ (x : List Bool) (y : BitString (φ.bound.evalClosed x.length)),
        φ.matrix.eval x.length Fin.elim0
          (Fin.append y (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true →
        (outBit.eval x.length Fin.elim0
          (Fin.append y (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true ↔
          x ∈ L)) ∧
      L ∉ AC0 :=
  ⟨Language.ofSlices parity, parityTraceSigmaB1, parityReadout, ⟨parity_VNC1_derivation⟩,
    parityTrace_readout_iff, parity_notMem_AC0⟩

/-! #### 3. Logarithmic sliding-window OR via `Σ^B_1`-`LIND` in `D¹₂` -/

/-- Logarithmic sliding-window OR function: output bit `i < |x|` is `true` iff some bit within
distance `≤ Nat.size |x|` to the right of `i` in `x` is `true`. -/
def logWindowOr (x : List Bool) : List Bool :=
  List.ofFn fun i : Fin x.length =>
    decide (∃ d ≤ Nat.size x.length, x.getD (i.val + d) false = true)

/-- `Σ^B_0` induction invariant for logarithmic sliding-window OR over strings `(S, U, X)`:
`∀ i < n, S(i) ↔ X(i) ∨ ∃ j < |n|, U(j) ∧ X(i + j + 1)`. -/
def logWindowOrInv : SigmaB0 [NumTerm.len, NumTerm.bitLen NumTerm.len, NumTerm.len] 0 :=
  let uLen : NumTerm 0 := NumTerm.bitLen NumTerm.len
  let sBit (p : NumTerm 1) : SigmaB0 [NumTerm.len, uLen, NumTerm.len] 1 :=
    .bit ⟨0, Nat.succ_pos _⟩ p
  let xBit1 (p : NumTerm 1) : SigmaB0 [NumTerm.len, uLen, NumTerm.len] 1 :=
    .bit (Fin.succ (Fin.succ ⟨0, Nat.succ_pos _⟩)) p
  let uBit2 (p : NumTerm 2) : SigmaB0 [NumTerm.len, uLen, NumTerm.len] 2 :=
    .bit (Fin.succ ⟨0, Nat.succ_pos _⟩) p
  let xBit2 (p : NumTerm 2) : SigmaB0 [NumTerm.len, uLen, NumTerm.len] 2 :=
    .bit (Fin.succ (Fin.succ ⟨0, Nat.succ_pos _⟩)) p
  SigmaB0.bAll NumTerm.len
    ((sBit (.var 0)).iff
      (.or (xBit1 (.var 0))
        (SigmaB0.bEx (.bitLen .len)
          (.and (uBit2 (.var 0))
            (xBit2 (.add (.add (.var 1) (.var 0)) (.const 1)))))))

/-- `Σ^B_1` specification of `logWindowOr` obtained at counter `U = 1^|n|`. -/
def logWindowOrSigmaB1 : SigmaB1 [NumTerm.len] :=
  ⟨NumTerm.len, substCounterTrue NumTerm.len (NumTerm.bitLen NumTerm.len) logWindowOrInv⟩

/-- Base case (`U = 0^|n|`) of the `D¹₂` logarithmic induction for `logWindowOr`. -/
def logWindowOr_base :
    Derivation true 1 []
      [⟨NumTerm.len, substCounterFalse NumTerm.len (NumTerm.bitLen NumTerm.len) logWindowOrInv⟩] :=
  let copyF : SigmaB0 [NumTerm.len] 1 := .bit ⟨0, Nat.succ_pos _⟩ (.var 0)
  let φCopy : SigmaB1 [NumTerm.len] := compSigmaB1 NumTerm.len copyF
  let ψBase : SigmaB1 [NumTerm.len] :=
    ⟨NumTerm.len, substCounterFalse NumTerm.len (NumTerm.bitLen NumTerm.len) logWindowOrInv⟩
  have h1 : Derivation true 1 [] [φCopy, ψBase] :=
    Derivation.exchangeR ψBase φCopy (Derivation.weakR ψBase (Derivation.comp NumTerm.len copyF))
  have h2 : Derivation true 1 [φCopy] [ψBase] :=
    Derivation.sigmaB1Implies φCopy ψBase rfl fun n Y X hY => by
      dsimp only [φCopy, ψBase, compSigmaB1, copyF] at Y hY ⊢
      have hcastY : (fun j : Fin (NumTerm.len.evalClosed n) => Y (Fin.cast rfl j)) = Y := rfl
      rw [hcastY, eval_substCounterFalse]
      simp only [SigmaB0.eval, decide_eq_true_eq] at hY
      simp only [logWindowOrInv, SigmaB0.eval, decide_eq_true_eq]
      intro i
      have hi : i.val < NumTerm.len.evalClosed n := i.isLt
      have hcopy := hY i
      simp only [SigmaB0.eval_iff, SigmaB0.eval, SigmaB0.eval_weakenHead, NumTerm.eval,
        Fin.cons_zero, strBit_cons_zero, dite_eq_left hi, beq_iff_eq] at hcopy
      simp only [SigmaB0.eval_iff, SigmaB0.eval, NumTerm.eval, Fin.cons_zero,
        strBit_cons_zero, strBit_cons_succ, dite_eq_left hi]
      rw [hcopy]
      have hfalse : ∀ j : Fin (Nat.size n),
          (if h : j.val < (NumTerm.bitLen NumTerm.len).evalClosed n then
            unaryCounter ((NumTerm.bitLen NumTerm.len).evalClosed n) 0 ⟨j.val, h⟩
          else false) = false := fun j => by
        have hjlt : j.val < (NumTerm.bitLen NumTerm.len).evalClosed n := j.isLt
        rw [dite_eq_left hjlt]
        simp [unaryCounter]
      simp [hfalse]
  Derivation.cut φCopy h1 h2

/-- Inductive step (`U ↦ 1 :: U`) of the `D¹₂` logarithmic induction for `logWindowOr`. -/
def logWindowOr_step :
    Derivation true 1
      (SigmaB1.ofSigmaB0 (isValidStepCounter (L := [NumTerm.len]) (NumTerm.bitLen NumTerm.len)) ::
        ⟨NumTerm.len, logWindowOrInv⟩ ::
        ([].map (SigmaB1.weakenHead (NumTerm.bitLen NumTerm.len))))
      [⟨NumTerm.len, shiftCounter NumTerm.len (NumTerm.bitLen NumTerm.len) logWindowOrInv⟩] := by
  let uLen : NumTerm 0 := NumTerm.bitLen NumTerm.len
  let L₁ : List (NumTerm 0) := [uLen, NumTerm.len]
  let L₂ : List (NumTerm 0) := [NumTerm.len, uLen, NumTerm.len]
  let validU : SigmaB0 L₁ 0 := isValidStepCounter (L := [NumTerm.len]) uLen
  let φInv : SigmaB1 L₁ := ⟨NumTerm.len, logWindowOrInv⟩
  let ψShift : SigmaB1 L₁ := ⟨NumTerm.len, shiftCounter NumTerm.len uLen logWindowOrInv⟩
  refine Derivation.exchangeL φInv (SigmaB1.ofSigmaB0 validU) ?_
  refine Derivation.existsL φInv ?_
  -- In context `L₂ = [len, uLen, len]`, strings are `(S, U, X)`.
  let validW : SigmaB0 L₂ 0 := validU.weakenHead NumTerm.len
  let stepF : SigmaB0 L₂ 1 :=
    .or (.bit (Fin.succ (Fin.succ ⟨0, Nat.succ_pos _⟩)) (.var 0))
      (.bit ⟨0, Nat.succ_pos _⟩ (.add (.var 0) (.const 1)))
  let φComp : SigmaB1 L₂ := compSigmaB1 NumTerm.len stepF
  let φ₁ : SigmaB1 L₂ := ⟨NumTerm.len, .and (validW.weakenHead NumTerm.len) φComp.matrix⟩
  let φ₂ : SigmaB1 L₂ := ⟨NumTerm.len, .and (logWindowOrInv.weakenHead NumTerm.len) φ₁.matrix⟩
  let ψGoal : SigmaB1 L₂ := ψShift.weakenHead NumTerm.len
  have hvalidCast : Derivation true 1 [(SigmaB1.ofSigmaB0 validU).weakenHead NumTerm.len]
      [SigmaB1.ofSigmaB0 validW] :=
    Derivation.sigmaB1Implies _ _ rfl fun n Y Z hZ => by
      let Z₁ : BitString (NumTerm.len.evalClosed n) := fun i => Z (Fin.castAdd (totalLen L₁ n) i)
      let Z₂ : BitString (totalLen L₁ n) := fun i => Z (Fin.natAdd (NumTerm.len.evalClosed n) i)
      have hZeq : Z = Fin.append Z₁ Z₂ := by
        funext i
        refine Fin.addCases (fun a => (Fin.append_left Z₁ Z₂ a).symm)
          (fun b => (Fin.append_right Z₁ Z₂ b).symm) i
      rw [hZeq] at hZ ⊢
      have h1 := SigmaB0.eval_weakenSecond (NumTerm.const 0) NumTerm.len
        (validU.weakenHead (NumTerm.const 0)) (n := n) Fin.elim0 Y Z₁ Z₂
      have h2 := SigmaB0.eval_weakenHead (NumTerm.const 0) validU (n := n) Fin.elim0 Y Z₂
      have h3 := SigmaB0.eval_weakenHead (NumTerm.const 0) validW (n := n) Fin.elim0
        (fun i => Y (Fin.cast rfl i)) (Fin.append Z₁ Z₂)
      have h4 := SigmaB0.eval_weakenHead NumTerm.len validU (n := n) Fin.elim0 Z₁ Z₂
      have hval : validU.eval n Fin.elim0 Z₂ = true := h2.symm.trans (h1.symm.trans hZ)
      exact h3.trans (h4.trans hval)
  have hcomp_v : Derivation true 1 [SigmaB1.ofSigmaB0 validW] [φ₁] :=
    Derivation.cut φComp
      (Derivation.exchangeR φ₁ φComp
        (Derivation.weakR φ₁ (Derivation.weakL (SigmaB1.ofSigmaB0 validW)
          (Derivation.comp NumTerm.len stepF))))
      (Derivation.exchangeL (SigmaB1.ofSigmaB0 validW) φComp
        (Derivation.sigmaB0Import validW φComp))
  have hvw_φ₁ : Derivation true 1 [(SigmaB1.ofSigmaB0 validU).weakenHead NumTerm.len] [φ₁] :=
    Derivation.cut (SigmaB1.ofSigmaB0 validW)
      (Derivation.exchangeR φ₁ (SigmaB1.ofSigmaB0 validW) (Derivation.weakR φ₁ hvalidCast))
      (Derivation.exchangeL _ _
        (Derivation.weakL ((SigmaB1.ofSigmaB0 validU).weakenHead NumTerm.len) hcomp_v))
  have hφ₂_goal : Derivation true 1 [φ₂] [ψGoal] :=
    Derivation.sigmaB1Implies φ₂ ψGoal rfl fun n S' Z hZ => by
      dsimp only [φ₂, φ₁, φComp, compSigmaB1, ψGoal, ψShift, SigmaB1.weakenHead] at S' hZ ⊢
      let S : BitString (NumTerm.len.evalClosed n) := fun i => Z (Fin.castAdd (totalLen L₁ n) i)
      let UX : BitString (totalLen L₁ n) := fun i => Z (Fin.natAdd (NumTerm.len.evalClosed n) i)
      let U : BitString (uLen.evalClosed n) :=
        fun i => UX (Fin.castAdd (totalLen [NumTerm.len] n) i)
      let X : BitString (totalLen [NumTerm.len] n) := fun i => UX (Fin.natAdd (uLen.evalClosed n) i)
      have hUX : UX = Fin.append U X := by
        funext i
        refine Fin.addCases (fun a => (Fin.append_left U X a).symm)
          (fun b => (Fin.append_right U X b).symm) i
      have hZeq : Z = Fin.append S (Fin.append U X) := by
        rw [← hUX]
        funext i
        refine Fin.addCases (fun a => (Fin.append_left S UX a).symm)
          (fun b => (Fin.append_right S UX b).symm) i
      rw [hZeq] at hZ ⊢
      have hcastS' : (fun i : Fin (NumTerm.len.evalClosed n) => S' (Fin.cast rfl i)) = S' := rfl
      rw [hcastS']
      simp only [validW, validU, stepF, SigmaB0.eval, Bool.and_eq_true,
        SigmaB0.eval_weakenHead, decide_eq_true_eq] at hZ
      obtain ⟨hInv, hValid, hStep⟩ := hZ
      have hInv' : ∀ (i : ℕ) (hi : i < NumTerm.len.evalClosed n),
          S ⟨i, hi⟩ = (strBit [NumTerm.len] X ⟨0, Nat.succ_pos _⟩ i ||
            decide (∃ j : Fin (Nat.size n),
              (U ⟨j.val, j.isLt⟩ &&
                strBit [NumTerm.len] X ⟨0, Nat.succ_pos _⟩ (i + j.val + 1)) = true)) := by
        intro i hi
        simp only [logWindowOrInv, SigmaB0.eval, decide_eq_true_eq] at hInv
        have h := hInv ⟨i, hi⟩
        simp only [SigmaB0.eval_iff, SigmaB0.eval, NumTerm.eval, Fin.cons_zero,
          strBit_cons_zero, strBit_cons_succ, dite_eq_left hi, beq_iff_eq] at h
        rw [h]
        congr 2
        apply propext
        refine exists_congr fun j => ?_
        have hj : j.val < uLen.evalClosed n := j.isLt
        have h1 : (Fin.cons j.val (Fin.cons i (Fin.elim0 : Fin 0 → ℕ)) : Fin 2 → ℕ) 1 = i := rfl
        rw [dite_eq_left hj, h1]
      have hNotFull : ∀ hpos : 0 < Nat.size n,
          U ⟨Nat.size n - 1, by change Nat.size n - 1 < Nat.size n; omega⟩ = false := by
        intro hpos
        simp only [isValidStepCounter, uLen, SigmaB0.eval, Bool.and_eq_true, SigmaB0.eval_imp,
          Bool.or_eq_true, Bool.not_eq_true', NumTerm.eval] at hValid
        have hnf := hValid.2.resolve_left (by simp [hpos])
        rw [strBit_cons_zero] at hnf
        have hsub : Nat.size n - 1 < uLen.evalClosed n := by
          change Nat.size n - 1 < Nat.size n; omega
        rw [dite_eq_left hsub] at hnf
        exact hnf
      have hStep' : ∀ (i : ℕ) (hi : i < NumTerm.len.evalClosed n),
          S' ⟨i, hi⟩ = (strBit [NumTerm.len] X ⟨0, Nat.succ_pos _⟩ i ||
            (if h1 : i + 1 < NumTerm.len.evalClosed n then S ⟨i + 1, h1⟩ else false)) := by
        intro i hi
        have h := hStep ⟨i, hi⟩
        simp only [L₂, SigmaB0.eval_iff, SigmaB0.eval, SigmaB0.eval_weakenHead, NumTerm.eval,
          Fin.cons_zero, strBit_cons_zero, strBit_cons_succ, dite_eq_left hi, beq_iff_eq] at h
        exact h
      rw [SigmaB0.eval_weakenSecond]
      have hshIff : ∀ {r} (a b : SigmaB0 (NumTerm.len :: uLen :: [NumTerm.len]) r),
          shiftCounter NumTerm.len uLen (a.iff b) =
            (shiftCounter NumTerm.len uLen a).iff (shiftCounter NumTerm.len uLen b) :=
        fun _ _ => rfl
      simp only [shiftCounter, logWindowOrInv, SigmaB0.eval, NumTerm.eval]
      apply decide_eq_true
      intro i
      have hi : i.val < NumTerm.len.evalClosed n := i.isLt
      simp only [hshIff, shiftCounter, Fin.val_succ, Nat.zero_add, Nat.reduceAdd, Nat.reduceEqDiff,
        ↓reduceIte]
      rw [SigmaB0.eval_iff, beq_iff_eq]
      change strBit [NumTerm.len, uLen, NumTerm.len] (Fin.append S' (Fin.append U X))
          ⟨0, Nat.succ_pos _⟩ i.val =
        (strBit [NumTerm.len, uLen, NumTerm.len] (Fin.append S' (Fin.append U X))
            (Fin.succ (Fin.succ ⟨0, Nat.succ_pos _⟩)) i.val ||
          (SigmaB0.bEx (L := [NumTerm.len, uLen, NumTerm.len]) (.bitLen .len) _).eval n
            (Fin.cons i.val Fin.elim0) (Fin.append S' (Fin.append U X)))
      rw [strBit_cons_zero, dite_eq_left hi, strBit_cons_succ, strBit_cons_succ, hStep' i.val hi]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [SigmaB0.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      simp only [NumTerm.eval_ofClosed, NumTerm.eval, Fin.cons_zero, strBit_cons_succ,
        strBit_cons_zero]
      have hnpos : 0 < Nat.size n := Nat.size_pos.mpr (by have : i.val < n := hi; omega)
      constructor
      · intro hS1
        split_ifs at hS1 with hi1
        rw [hInv' (i.val + 1) hi1] at hS1
        rcases Bool.or_eq_true_iff.mp hS1 with hX1 | hEx
        · refine ⟨⟨0, hnpos⟩, ⟨⟨hnpos, Or.inl rfl⟩, ?_⟩⟩
          have h1 : (Fin.cons 0 (Fin.cons i.val (Fin.elim0 : Fin 0 → ℕ)) : Fin 2 → ℕ) 1 =
              i.val := rfl
          rw [h1]
          simpa [Nat.add_zero] using hX1
        · rw [decide_eq_true_eq] at hEx
          obtain ⟨j, hj⟩ := hEx
          rw [Bool.and_eq_true] at hj
          have hj1 : j.val + 1 < Nat.size n := by
            by_contra hge
            have hlast : j.val = Nat.size n - 1 := by have := j.isLt; omega
            have hfalse := hNotFull hnpos
            have heq : (⟨j.val, j.isLt⟩ : Fin (uLen.evalClosed n)) =
                ⟨Nat.size n - 1, by change Nat.size n - 1 < Nat.size n; omega⟩ := Fin.ext hlast
            rw [heq, hfalse] at hj
            cases hj.1
          refine ⟨⟨j.val + 1, hj1⟩, ⟨⟨hj1, Or.inr ?_⟩, ?_⟩⟩
          · have hsub : j.val + 1 - 1 < uLen.evalClosed n := by
              change j.val + 1 - 1 < Nat.size n; omega
            rw [dite_eq_left hsub]
            simpa using hj.1
          · have h1 : (Fin.cons (j.val + 1) (Fin.cons i.val (Fin.elim0 : Fin 0 → ℕ)) :
                Fin 2 → ℕ) 1 = i.val := rfl
            rw [h1]
            have hadd : i.val + (j.val + 1) + 1 = i.val + 1 + j.val + 1 := by omega
            rw [hadd]
            exact hj.2
      · rintro ⟨j, ⟨⟨-, hjU⟩, hXj⟩⟩
        have h1 : (Fin.cons j.val (Fin.cons i.val (Fin.elim0 : Fin 0 → ℕ)) : Fin 2 → ℕ) 1 =
            i.val := rfl
        rw [h1] at hXj
        have hi1 : i.val + 1 < NumTerm.len.evalClosed n := by
          by_contra hge
          have hout : strBit [NumTerm.len] X ⟨0, Nat.succ_pos _⟩ (i.val + j.val + 1) = false := by
            have hnot : ¬ (i.val + j.val + 1 < n) := by change ¬ i.val + 1 < n at hge; omega
            simp [strBit, NumTerm.evalClosed, NumTerm.eval, hnot]
          rw [hout] at hXj
          cases hXj
        rw [dite_eq_left hi1, hInv' (i.val + 1) hi1, Bool.or_eq_true]
        by_cases hj0' : j.val = 0
        · left
          simpa [hj0'] using hXj
        · right
          rw [decide_eq_true_eq]
          rcases hjU with hj0 | hjprev
          · exact absurd hj0 hj0'
          · refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, ?_⟩
            rw [Bool.and_eq_true]
            constructor
            · have hsub : j.val - 1 < uLen.evalClosed n := by
                have := j.isLt; change j.val - 1 < Nat.size n; omega
              rw [dite_eq_left hsub] at hjprev
              exact hjprev
            · have hadd : i.val + 1 + (j.val - 1) + 1 = i.val + j.val + 1 := by omega
              rw [hadd]
              exact hXj
  have hinv_φ₁ : Derivation true 1 [SigmaB1.ofSigmaB0 logWindowOrInv, φ₁] [ψGoal] :=
    Derivation.cut φ₂
      (Derivation.exchangeR ψGoal φ₂
        (Derivation.weakR ψGoal (Derivation.sigmaB0Import logWindowOrInv φ₁)))
      (Derivation.exchangeL _ _
        (Derivation.weakL (SigmaB1.ofSigmaB0 logWindowOrInv)
          (Derivation.exchangeL _ _ (Derivation.weakL φ₁ hφ₂_goal))))
  refine Derivation.exchangeL ((SigmaB1.ofSigmaB0 validU).weakenHead NumTerm.len)
    (SigmaB1.ofSigmaB0 logWindowOrInv) ?_
  exact Derivation.cut φ₁
    (Derivation.exchangeR ψGoal φ₁
      (Derivation.weakR ψGoal
        (Derivation.exchangeL (SigmaB1.ofSigmaB0 logWindowOrInv)
          ((SigmaB1.ofSigmaB0 validU).weakenHead NumTerm.len)
          (Derivation.weakL (SigmaB1.ofSigmaB0 logWindowOrInv) hvw_φ₁))))
    (Derivation.exchangeL ((SigmaB1.ofSigmaB0 validU).weakenHead NumTerm.len) φ₁
      (Derivation.weakL ((SigmaB1.ofSigmaB0 validU).weakenHead NumTerm.len)
        (Derivation.exchangeL (SigmaB1.ofSigmaB0 logWindowOrInv) φ₁ hinv_φ₁)))

/-- Explicit `D¹₂` derivation (level `2`) of `logWindowOrSigmaB1` via logarithmic `Σ^B_1`-Induction
`Derivation.logInd`. -/
def logWindowOr_D12_derivation : Derivation true 2 [] [logWindowOrSigmaB1] :=
  Derivation.logInd NumTerm.len NumTerm.len logWindowOrInv logWindowOr_base logWindowOr_step

/-- **Extracted `FNC²` witness for logarithmic sliding-window OR**: applying `D12_witnessing` to
`logWindowOr_D12_derivation` proves `logWindowOr ∈ InPUniformFNC 2`. -/
theorem logWindowOr_D12_witness : InPUniformFNC 2 logWindowOr := by
  obtain ⟨f, hf, hspec⟩ := D12_witnessing logWindowOrSigmaB1 logWindowOr_D12_derivation
  have hfeq : f = logWindowOr := by
    funext x
    obtain ⟨hlen, hmat⟩ := hspec x
    have hlen' : (f x).length = x.length := by
      simpa [logWindowOrSigmaB1, NumTerm.evalClosed, NumTerm.eval] using hlen
    refine List.ext_getElem (by simp [logWindowOr, hlen']) fun i h₁ h₂ => ?_
    have hi : i < NumTerm.len.evalClosed x.length := by
      simpa [logWindowOr, NumTerm.evalClosed, NumTerm.eval] using h₂
    change (substCounterTrue NumTerm.len (NumTerm.bitLen NumTerm.len) logWindowOrInv).eval
      x.length Fin.elim0
      (Fin.append (BitString.ofList (NumTerm.len.evalClosed x.length) (f x))
        (BitString.ofList (totalLen [NumTerm.len] x.length) x)) = true at hmat
    rw [eval_substCounterTrue] at hmat
    simp only [logWindowOrInv, SigmaB0.eval, decide_eq_true_eq] at hmat
    have hbit := hmat ⟨i, hi⟩
    simp only [SigmaB0.eval_iff, SigmaB0.eval, NumTerm.eval, Fin.cons_zero,
      strBit_cons_zero, strBit_cons_succ, dite_eq_left hi, beq_iff_eq] at hbit
    have hL : BitString.ofList (NumTerm.len.evalClosed x.length) (f x) ⟨i, hi⟩ = (f x)[i] := by
      simp [BitString.ofList, List.getD_eq_getElem?_getD, h₁]
    rw [hL] at hbit
    rw [hbit]
    simp only [logWindowOr, List.getElem_ofFn]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    have hXstr : ∀ k, strBit [NumTerm.len] (BitString.ofList (totalLen [NumTerm.len] x.length) x)
        ⟨0, Nat.succ_pos _⟩ k = x.getD k false := fun k => by
      by_cases hk : k < x.length
      · simp [strBit, strOffset, NumTerm.evalClosed, NumTerm.eval, BitString.ofList,
          List.getD_eq_getElem?_getD, hk]
      · simp [strBit, NumTerm.evalClosed, NumTerm.eval, List.getD_eq_getElem?_getD, hk]
    rw [hXstr i]
    constructor
    · rintro (h0 | ⟨j, ⟨-, hXj⟩⟩)
      · exact ⟨0, Nat.zero_le _, by simpa using h0⟩
      · have h1 : (Fin.cons j.val (Fin.cons i (Fin.elim0 : Fin 0 → ℕ)) : Fin 2 → ℕ) 1 = i := rfl
        rw [h1, hXstr] at hXj
        exact ⟨j.val + 1, by have := j.isLt; omega, by simpa [Nat.add_assoc] using hXj⟩
    · rintro ⟨d, hd, hXd⟩
      cases d with
      | zero => exact Or.inl (by simpa using hXd)
      | succ j =>
        right
        have hj : j < Nat.size x.length := by omega
        refine ⟨⟨j, hj⟩, ⟨?_, ?_⟩⟩
        · have hj' : j < (NumTerm.bitLen NumTerm.len).evalClosed x.length := hj
          rw [dite_eq_left hj']
          simp [unaryCounter, hj']
        · have h1 : (Fin.cons j (Fin.cons i (Fin.elim0 : Fin 0 → ℕ)) : Fin 2 → ℕ) 1 = i := rfl
          rw [h1, hXstr]
          simpa [Nat.add_assoc] using hXd
  rwa [← hfeq]

/-- `logWindowOr` lies in polynomial-time uniform `FNC` via `D¹₂` witnessing. -/
theorem logWindowOr_in_PUniformFNCUnion : InPUniformFNCUnion logWindowOr :=
  ⟨2, logWindowOr_D12_witness⟩

end Examples

end Cslib.Logic.BoundedArithmetic
