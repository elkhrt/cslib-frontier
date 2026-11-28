/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.BitVec

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Size Bitwise Bit-Vector Logic: Syntax, Slice Semantics, and Model Checking in `P`

This module formalizes quantifier-free fixed-size bit-vector logic restricted to bitwise Boolean
operators (`~`, `&`, `|`), equality (`=`), negation (`¬`), and conjunction (`∧`) over `Std`'s
canonical `BitVec width` carrier, with binary-encoded bit-widths and binary-encoded constants.
Under standard Lean axioms, we establish the correspondence between `BitVec width` evaluation and
bit-slice evaluation, construct injective postorder token encodings `encBVTerm` and `encBVFormula`
with a polynomial-time stack evaluator across slice lists, and prove that bit-vector model checking
belongs to `P` (`modelChecking_mem_P`).

The `NP`-completeness of `BVSAT` and the polynomial-time succinct NFA construction for bit-vector
formulas are proved in the companion modules
`CslibFrontier.Computability.Complexity.Problems.BitVectorSAT` and
`CslibFrontier.Computability.Automata.BitVectorAutomata`.

## Main definitions

* `CslibFrontier.BitVectorLogic.BVTerm`, `CslibFrontier.BitVectorLogic.BVFormula`: syntax of bitwise
  bit-vector terms and formulas, together with `eval` over `BitVec width` and `evalBit` on slices.
* `CslibFrontier.BitVectorLogic.encBVTerm`, `CslibFrontier.BitVectorLogic.encBVFormula`: canonical
  postorder
  token encodings in binary.
* `CslibFrontier.BitVectorLogic.BVModelCheckInstance`,
  `CslibFrontier.BitVectorLogic.BVModelChecking`:
  the model-checking decision problem.
* `CslibFrontier.BitVectorLogic.BVSATInstance`, `CslibFrontier.BitVectorLogic.BVSAT`:
  satisfiability of
  well-formed bitwise bit-vector formulas with binary-encoded bit-width `width ≥ 1`.

## Main results

* `CslibFrontier.BitVectorLogic.BVTerm.eval_eq_iff_forall_bit`: `BitVec width` term equality iff
  slice
  agreement at every `j < width`.
* `CslibFrontier.BitVectorLogic.BVTerm.evalBit_eq_of_ge_maxConstSize`: bit-index invariance of slice
  evaluation beyond `maxConstSize`.
* `CslibFrontier.BitVectorLogic.evalFormulaOnSlices_eq`,
  `CslibFrontier.BitVectorLogic.modelChecking_mem_P`:
  `BVModelChecking ∈ P`.
* `CslibFrontier.BitVectorLogic.wellFormed_iff_maxConstSize_le`: characterization of
  well-formedness via
  constant bit-size.
-/

public section

namespace CslibFrontier

namespace BitVectorLogic

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Syntax and `BitVec` semantics -/

/-- Terms in bitwise fixed-size bit-vector logic: variables `x_i`, natural constants `c`, bitwise
complement `~t`, bitwise conjunction `t₁ & t₂`, and bitwise disjunction `t₁ | t₂`. -/
inductive BVTerm where
  | var (idx : ℕ)
  | const (val : ℕ)
  | bitNot (t : BVTerm)
  | bitAnd (t₁ t₂ : BVTerm)
  | bitOr (t₁ t₂ : BVTerm)
  deriving DecidableEq, Repr, Inhabited

/-- Quantifier-free formulas in bitwise bit-vector logic: term equality `t₁ = t₂`, negation `¬φ`,
and conjunction `φ₁ ∧ φ₂`. -/
inductive BVFormula where
  | eq (t₁ t₂ : BVTerm)
  | not (φ : BVFormula)
  | and (φ₁ φ₂ : BVFormula)
  deriving DecidableEq, Repr, Inhabited

/-- Derived disjunction `φ₁ ∨ φ₂ := ¬(¬φ₁ ∧ ¬φ₂)`. -/
@[expose] def BVFormula.or (φ₁ φ₂ : BVFormula) : BVFormula :=
  .not (.and (.not φ₁) (.not φ₂))

/-- Derived inequality `t₁ ≠ t₂ := ¬(t₁ = t₂)`. -/
@[expose] def BVFormula.neq (t₁ t₂ : BVTerm) : BVFormula :=
  .not (.eq t₁ t₂)

/-- Evaluate a `BVTerm` at bit-width `width` under assignment `σ : ℕ → BitVec width`. -/
@[expose] def BVTerm.eval (width : ℕ) (σ : ℕ → BitVec width) : BVTerm → BitVec width
  | .var idx => σ idx
  | .const val => BitVec.ofNat width val
  | .bitNot t => ~~~(t.eval width σ)
  | .bitAnd t₁ t₂ => t₁.eval width σ &&& t₂.eval width σ
  | .bitOr t₁ t₂ => t₁.eval width σ ||| t₂.eval width σ

/-- Evaluate a `BVFormula` at bit-width `width` under assignment `σ : ℕ → BitVec width`. -/
@[expose] def BVFormula.eval (width : ℕ) (σ : ℕ → BitVec width) : BVFormula → Bool
  | .eq t₁ t₂ => decide (t₁.eval width σ = t₂.eval width σ)
  | .not φ => !(φ.eval width σ)
  | .and φ₁ φ₂ => φ₁.eval width σ && φ₂.eval width σ

@[simp]
theorem BVFormula.eval_or (width : ℕ) (σ : ℕ → BitVec width) (φ₁ φ₂ : BVFormula) :
    (BVFormula.or φ₁ φ₂).eval width σ = (φ₁.eval width σ || φ₂.eval width σ) := by
  simp [BVFormula.or, BVFormula.eval]

/-- Satisfiability of `φ` at bit-width `width`. -/
@[expose] def BVFormula.Satisfiable (width : ℕ) (φ : BVFormula) : Prop :=
  ∃ σ : ℕ → BitVec width, φ.eval width σ = true

/-- All constant literals in `t` are strictly below `bound`. -/
@[expose] def BVTerm.ConstantsBelow (bound : ℕ) : BVTerm → Prop
  | .var _ => True
  | .const c => c < bound
  | .bitNot t => t.ConstantsBelow bound
  | .bitAnd t₁ t₂ => t₁.ConstantsBelow bound ∧ t₂.ConstantsBelow bound
  | .bitOr t₁ t₂ => t₁.ConstantsBelow bound ∧ t₂.ConstantsBelow bound

/-- All constant literals in `φ` are strictly below `bound`. -/
@[expose] def BVFormula.ConstantsBelow (bound : ℕ) : BVFormula → Prop
  | .eq t₁ t₂ => t₁.ConstantsBelow bound ∧ t₂.ConstantsBelow bound
  | .not φ => φ.ConstantsBelow bound
  | .and φ₁ φ₂ => φ₁.ConstantsBelow bound ∧ φ₂.ConstantsBelow bound

/-! ### Bit-slice semantics and correspondence with `BitVec width` -/

/-- Evaluate a single bit-slice `j` of a `BVTerm` given the variable slice `s : ℕ → Bool`. -/
@[expose] def BVTerm.evalBit (s : ℕ → Bool) (j : ℕ) : BVTerm → Bool
  | .var idx => s idx
  | .const val => val.testBit j
  | .bitNot t => !(t.evalBit s j)
  | .bitAnd t₁ t₂ => t₁.evalBit s j && t₂.evalBit s j
  | .bitOr t₁ t₂ => t₁.evalBit s j || t₂.evalBit s j

/-- Bit `j < width` of `t.eval width σ` depends only on the `j`-th bit-slice of `σ` and bit `j` of
the constants in `t`. -/
theorem BVTerm.getLsbD_eval {width j : ℕ} (hj : j < width) (σ : ℕ → BitVec width) (t : BVTerm) :
    (t.eval width σ).getLsbD j = t.evalBit (fun v ↦ (σ v).getLsbD j) j := by
  induction t with
  | var idx => rfl
  | const val =>
    rw [BVTerm.eval, BVTerm.evalBit, BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and]
  | bitNot t ih =>
    rw [BVTerm.eval, BVTerm.evalBit, BitVec.getLsbD_not, decide_eq_true hj, Bool.true_and, ih]
  | bitAnd t₁ t₂ ih₁ ih₂ => simp [BVTerm.eval, BVTerm.evalBit, ih₁, ih₂]
  | bitOr t₁ t₂ ih₁ ih₂ => simp [BVTerm.eval, BVTerm.evalBit, ih₁, ih₂]

/-- Equality of two `BVTerm`s at width `width` holds iff they agree on every bit-slice
`j < width`. -/
theorem BVTerm.eval_eq_iff_forall_bit {width : ℕ} (σ : ℕ → BitVec width) (t₁ t₂ : BVTerm) :
    t₁.eval width σ = t₂.eval width σ ↔
      ∀ j < width,
        t₁.evalBit (fun v ↦ (σ v).getLsbD j) j = t₂.evalBit (fun v ↦ (σ v).getLsbD j) j := by
  constructor
  · intro h j hj
    rw [← BVTerm.getLsbD_eval hj, ← BVTerm.getLsbD_eval hj, h]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BVTerm.getLsbD_eval hj, BVTerm.getLsbD_eval hj]
    exact h j hj

/-- Maximum binary bit-size `Nat.size c` among all constants `c` occurring in `t`. -/
@[expose] def BVTerm.maxConstSize : BVTerm → ℕ
  | .var _ => 0
  | .const c => c.size
  | .bitNot t => t.maxConstSize
  | .bitAnd t₁ t₂ => max t₁.maxConstSize t₂.maxConstSize
  | .bitOr t₁ t₂ => max t₁.maxConstSize t₂.maxConstSize

/-- Maximum binary bit-size `Nat.size c` among all constants `c` occurring in `φ`. -/
@[expose] def BVFormula.maxConstSize : BVFormula → ℕ
  | .eq t₁ t₂ => max t₁.maxConstSize t₂.maxConstSize
  | .not φ => φ.maxConstSize
  | .and φ₁ φ₂ => max φ₁.maxConstSize φ₂.maxConstSize

theorem BVTerm.ConstantsBelow.mono {a b : ℕ} (hab : a ≤ b) {t : BVTerm}
    (ht : t.ConstantsBelow a) : t.ConstantsBelow b := by
  induction t with
  | var _ => trivial
  | const _ => exact lt_of_lt_of_le ht hab
  | bitNot _ ih => exact ih ht
  | bitAnd _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | bitOr _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩

theorem BVTerm.constantsBelow_two_pow_maxConstSize (t : BVTerm) :
    t.ConstantsBelow (2 ^ t.maxConstSize) := by
  induction t with
  | var _ => trivial
  | const c => exact Nat.lt_size_self c
  | bitNot t ih => exact ih
  | bitAnd t₁ t₂ ih₁ ih₂ =>
    exact ⟨ih₁.mono (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)),
      ih₂.mono (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))⟩
  | bitOr t₁ t₂ ih₁ ih₂ =>
    exact ⟨ih₁.mono (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)),
      ih₂.mono (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))⟩

/-- Beyond `t.maxConstSize`, `t.evalBit s j` is independent of `j`. -/
theorem BVTerm.evalBit_eq_of_ge_maxConstSize {t : BVTerm} (s : ℕ → Bool) {j₁ j₂ : ℕ}
    (hj₁ : t.maxConstSize ≤ j₁) (hj₂ : t.maxConstSize ≤ j₂) :
    t.evalBit s j₁ = t.evalBit s j₂ := by
  induction t with
  | var _ => rfl
  | const c =>
    simp only [BVTerm.maxConstSize] at hj₁ hj₂
    have hc₁ : c < 2 ^ j₁ := (Nat.lt_size_self c).trans_le (Nat.pow_le_pow_right (by norm_num) hj₁)
    have hc₂ : c < 2 ^ j₂ := (Nat.lt_size_self c).trans_le (Nat.pow_le_pow_right (by norm_num) hj₂)
    simp [BVTerm.evalBit, Nat.testBit_lt_two_pow hc₁, Nat.testBit_lt_two_pow hc₂]
  | bitNot t ih =>
    simp only [BVTerm.maxConstSize] at hj₁ hj₂
    simp [BVTerm.evalBit, ih hj₁ hj₂]
  | bitAnd t₁ t₂ ih₁ ih₂ =>
    simp only [BVTerm.maxConstSize, max_le_iff] at hj₁ hj₂
    simp [BVTerm.evalBit, ih₁ hj₁.1 hj₂.1, ih₂ hj₁.2 hj₂.2]
  | bitOr t₁ t₂ ih₁ ih₂ =>
    simp only [BVTerm.maxConstSize, max_le_iff] at hj₁ hj₂
    simp [BVTerm.evalBit, ih₁ hj₁.1 hj₂.1, ih₂ hj₁.2 hj₂.2]

/-! ### Postorder token encoding and polynomial-time stack evaluation -/

/-- Postorder token tags for `BVTerm` and `BVFormula`. -/
inductive TokenTag where
  | var
  | const
  | bitNot
  | bitAnd
  | bitOr
  | eq
  | lnot
  | land
  deriving DecidableEq, Repr, Inhabited

instance instFinEnumTokenTag : FinEnum TokenTag :=
  FinEnum.ofList [.var, .const, .bitNot, .bitAnd, .bitOr, .eq, .lnot, .land]
    (by intro x; cases x <;> decide)

/-- A single postorder syntax token `(tag, arg)` where `arg` holds the variable index or constant
literal (and `0` for operator nodes). -/
@[ext]
structure Token where
  /-- Operator or leaf tag. -/
  tag : TokenTag
  /-- Variable index or constant value (`0` on non-leaf operators). -/
  arg : ℕ
  deriving DecidableEq, Inhabited

/-- Binary encoding of a syntax `Token`. -/
enc_structure encToken : Token where
  tag : (encFinEnum TokenTag),
  arg : encNat

/-- Postorder token stream of a `BVTerm`. -/
@[expose] def BVTerm.tokens : BVTerm → List Token
  | .var idx => [⟨.var, idx⟩]
  | .const val => [⟨.const, val⟩]
  | .bitNot t => t.tokens ++ [⟨.bitNot, 0⟩]
  | .bitAnd t₁ t₂ => t₁.tokens ++ t₂.tokens ++ [⟨.bitAnd, 0⟩]
  | .bitOr t₁ t₂ => t₁.tokens ++ t₂.tokens ++ [⟨.bitOr, 0⟩]

/-- Postorder token stream of a `BVFormula`. -/
@[expose] def BVFormula.tokens : BVFormula → List Token
  | .eq t₁ t₂ => t₁.tokens ++ t₂.tokens ++ [⟨.eq, 0⟩]
  | .not φ => φ.tokens ++ [⟨.lnot, 0⟩]
  | .and φ₁ φ₂ => φ₁.tokens ++ φ₂.tokens ++ [⟨.land, 0⟩]

private def parseStep (st : List BVTerm × List BVFormula) (tok : Token) :
    List BVTerm × List BVFormula :=
  match tok.tag with
  | .var => (.var tok.arg :: st.1, st.2)
  | .const => (.const tok.arg :: st.1, st.2)
  | .bitNot =>
    match st.1 with
    | t :: ts => (.bitNot t :: ts, st.2)
    | _ => st
  | .bitAnd =>
    match st.1 with
    | t₂ :: t₁ :: ts => (.bitAnd t₁ t₂ :: ts, st.2)
    | _ => st
  | .bitOr =>
    match st.1 with
    | t₂ :: t₁ :: ts => (.bitOr t₁ t₂ :: ts, st.2)
    | _ => st
  | .eq =>
    match st.1 with
    | t₂ :: t₁ :: ts => (ts, .eq t₁ t₂ :: st.2)
    | _ => st
  | .lnot =>
    match st.2 with
    | φ :: fs => (st.1, .not φ :: fs)
    | _ => st
  | .land =>
    match st.2 with
    | φ₂ :: φ₁ :: fs => (st.1, .and φ₁ φ₂ :: fs)
    | _ => st

private lemma foldl_parseStep_term (t : BVTerm) (ts : List BVTerm) (fs : List BVFormula) :
    t.tokens.foldl parseStep (ts, fs) = (t :: ts, fs) := by
  induction t generalizing ts fs with
  | var idx => rfl
  | const val => rfl
  | bitNot t ih => simp [BVTerm.tokens, List.foldl_append, ih, parseStep]
  | bitAnd t₁ t₂ ih₁ ih₂ => simp [BVTerm.tokens, List.foldl_append, ih₁, ih₂, parseStep]
  | bitOr t₁ t₂ ih₁ ih₂ => simp [BVTerm.tokens, List.foldl_append, ih₁, ih₂, parseStep]

private lemma foldl_parseStep_formula (φ : BVFormula) (ts : List BVTerm) (fs : List BVFormula) :
    φ.tokens.foldl parseStep (ts, fs) = (ts, φ :: fs) := by
  induction φ generalizing ts fs with
  | eq t₁ t₂ => simp [BVFormula.tokens, List.foldl_append, foldl_parseStep_term, parseStep]
  | not φ ih => simp [BVFormula.tokens, List.foldl_append, ih, parseStep]
  | and φ₁ φ₂ ih₁ ih₂ => simp [BVFormula.tokens, List.foldl_append, ih₁, ih₂, parseStep]

theorem BVTerm.tokens_injective : Function.Injective BVTerm.tokens := by
  intro t₁ t₂ h
  have hp := congrArg (fun l ↦ l.foldl parseStep ([], [])) h
  simpa [foldl_parseStep_term] using hp

theorem BVFormula.tokens_injective : Function.Injective BVFormula.tokens := by
  intro φ₁ φ₂ h
  have hp := congrArg (fun l ↦ l.foldl parseStep ([], [])) h
  simpa [foldl_parseStep_formula] using hp

/-- Canonical binary encoding of `BVTerm` via its postorder token stream. -/
@[expose] def encBVTerm : BVTerm ↪ List Bool :=
  ⟨fun t ↦ encList encToken t.tokens, fun _ _ h ↦
    BVTerm.tokens_injective ((encList encToken).injective h)⟩

/-- Canonical binary encoding of `BVFormula` via its postorder token stream. -/
@[expose] def encBVFormula : BVFormula ↪ List Bool :=
  ⟨fun φ ↦ encList encToken φ.tokens, fun _ _ h ↦
    BVFormula.tokens_injective ((encList encToken).injective h)⟩

@[fun_prop]
theorem computableInPolyTime_termTokens :
    ComputableInPolyTime BVTerm.tokens encBVTerm (encList encToken) :=
  of_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_formulaTokens :
    ComputableInPolyTime BVFormula.tokens encBVFormula (encList encToken) :=
  of_eq fun _ ↦ rfl

/-- Polynomial-time testBit `Nat.testBit c j` when BOTH `c` and `j` are given in binary (`encNat`).
When `j < c.bits.length`, reads bit `j` (capped in unary by `c.bits.length`); otherwise `false`. -/
@[expose] def binaryTestBit (c j : ℕ) : Bool :=
  if j < c.bits.length then c.bits.getD (min c.bits.length j) false else false

theorem binaryTestBit_eq_testBit (c j : ℕ) : binaryTestBit c j = c.testBit j := by
  unfold binaryTestBit
  split_ifs with hj
  · rw [Nat.min_eq_right hj.le, BinarySub.bits_getD]
  · have hsz : c.size ≤ j := by rw [← Nat.size_eq_bits_len]; omega
    have hlt : c < 2 ^ j :=
      (Nat.lt_size_self c).trans_le (Nat.pow_le_pow_right (by norm_num) hsz)
    exact (Nat.testBit_lt_two_pow hlt).symm

@[fun_prop]
theorem computableInPolyTime_binaryTestBit {α : Type} {input : α ↪ List Bool}
    {c j : α → ℕ} (hc : ComputableInPolyTime c input encNat)
    (hj : ComputableInPolyTime j input encNat) :
    ComputableInPolyTime (fun x ↦ binaryTestBit (c x) (j x)) input encBool := by
  unfold binaryTestBit
  have hbits : ComputableInPolyTime (fun x ↦ (c x).bits) input encBits := natBits.comp hc
  have hlen : ComputableInPolyTime (fun x ↦ (c x).bits.length) input encUnary :=
    length_bits.comp hbits
  have hcap : ComputableInPolyTime (fun x ↦ min (c x).bits.length (j x)) input encUnary :=
    binary_min_unary' hlen hj
  have hcond : ComputableInPolyTime (fun x ↦ decide (j x < (c x).bits.length)) input encBool :=
    binary_lt' hj (unary_to_binary.comp hlen)
  have hget : ComputableInPolyTime
      (fun x ↦ ((c x).bits[min (c x).bits.length (j x)]?).getD false) input encBool := by
    fun_prop
  refine (ite' hcond hget (const false)).of_enc_eq fun x ↦ ?_
  by_cases h : j x < (c x).bits.length <;> simp [h, List.getD_eq_getElem?_getD]

/-- Evaluate a token stream on a finite list of bit-slices `slices : List (List Bool × ℕ)`, where
each `(varSlice, bitIdx)` gives the variable assignment at bit `bitIdx` and the bit index `bitIdx`.
Returns `(termStack, eqAtoms, formStack)`, recording both the evaluated atomic equalities in order
and the overall Boolean formula stack. -/
@[expose] def evalTokenStep (slices : List (List Bool × ℕ))
    (st : List (List Bool) × List Bool × List Bool) (tok : Token) :
    List (List Bool) × List Bool × List Bool :=
  match tok.tag with
  | .var =>
    ((slices.map fun s ↦ s.1.getD tok.arg false) :: st.1, st.2.1, st.2.2)
  | .const =>
    ((slices.map fun s ↦ binaryTestBit tok.arg s.2) :: st.1, st.2.1, st.2.2)
  | .bitNot =>
    ((st.1.headD []).map (!·) :: st.1.tail, st.2.1, st.2.2)
  | .bitAnd =>
    let u₂ := st.1.headD []
    let u₁ := st.1.tail.headD []
    (u₁.zipWith (· && ·) u₂ :: st.1.tail.tail, st.2.1, st.2.2)
  | .bitOr =>
    let u₂ := st.1.headD []
    let u₁ := st.1.tail.headD []
    (u₁.zipWith (· || ·) u₂ :: st.1.tail.tail, st.2.1, st.2.2)
  | .eq =>
    let u₂ := st.1.headD []
    let u₁ := st.1.tail.headD []
    let eqVal := u₁ == u₂
    (st.1.tail.tail, st.2.1 ++ [eqVal], eqVal :: st.2.2)
  | .lnot =>
    (st.1, st.2.1, (!(st.2.2.headD false)) :: st.2.2.tail)
  | .land =>
    let b₂ := st.2.2.headD false
    let b₁ := st.2.2.tail.headD false
    (st.1, st.2.1, (b₁ && b₂) :: st.2.2.tail.tail)

/-- Run `evalTokenStep` across `φ.tokens` and return whether `φ` holds across `slices`. -/
@[expose] def evalFormulaOnSlices (φ : BVFormula) (slices : List (List Bool × ℕ)) : Bool :=
  (φ.tokens.foldl (evalTokenStep slices) ([], [], [])).2.2.headD false

theorem foldl_evalTokenStep_term (slices : List (List Bool × ℕ)) (t : BVTerm)
    (ts : List (List Bool)) (atoms fs : List Bool) :
    t.tokens.foldl (evalTokenStep slices) (ts, atoms, fs) =
      ((slices.map fun s ↦ t.evalBit (fun v ↦ s.1.getD v false) s.2) :: ts, atoms, fs) := by
  induction t generalizing ts atoms fs with
  | var idx => rfl
  | const val =>
    simp only [BVTerm.tokens, List.foldl_cons, List.foldl_nil, evalTokenStep, BVTerm.evalBit,
      binaryTestBit_eq_testBit]
  | bitNot t ih =>
    simp only [BVTerm.tokens, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      evalTokenStep, List.headD_cons, List.tail_cons, List.map_map, Function.comp_def,
      BVTerm.evalBit]
  | bitAnd t₁ t₂ ih₁ ih₂ =>
    simp only [BVTerm.tokens, List.foldl_append, ih₁, ih₂, List.foldl_cons, List.foldl_nil,
      evalTokenStep, List.headD_cons, List.tail_cons, BVTerm.evalBit]
    congr 2
    apply List.ext_getElem (by simp)
    intro i h₁ h₂; simp
  | bitOr t₁ t₂ ih₁ ih₂ =>
    simp only [BVTerm.tokens, List.foldl_append, ih₁, ih₂, List.foldl_cons, List.foldl_nil,
      evalTokenStep, List.headD_cons, List.tail_cons, BVTerm.evalBit]
    congr 2
    apply List.ext_getElem (by simp)
    intro i h₁ h₂; simp

/-- Evaluate `φ` with each atomic equality `t₁ = t₂` interpreted as agreement across all `(s, j)`
in `slices`. -/
@[expose] def BVFormula.evalSlices (slices : List (List Bool × ℕ)) : BVFormula → Bool
  | .eq t₁ t₂ =>
    decide (∀ p ∈ slices,
      t₁.evalBit (fun v ↦ p.1.getD v false) p.2 = t₂.evalBit (fun v ↦ p.1.getD v false) p.2)
  | .not φ => !(φ.evalSlices slices)
  | .and φ₁ φ₂ => φ₁.evalSlices slices && φ₂.evalSlices slices

private lemma map_eq_iff_forall_mem {α β : Type*} [DecidableEq β] (l : List α) (f g : α → β) :
    (l.map f == l.map g) = decide (∀ x ∈ l, f x = g x) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem foldl_evalTokenStep_formula (slices : List (List Bool × ℕ)) (φ : BVFormula)
    (ts : List (List Bool)) (atoms fs : List Bool) :
    ∃ atoms',
      φ.tokens.foldl (evalTokenStep slices) (ts, atoms, fs) =
        (ts, atoms ++ atoms', φ.evalSlices slices :: fs) := by
  induction φ generalizing ts atoms fs with
  | eq t₁ t₂ =>
    let eqVal : Bool :=
      (slices.map fun s ↦ t₁.evalBit (fun v ↦ s.1.getD v false) s.2) ==
        (slices.map fun s ↦ t₂.evalBit (fun v ↦ s.1.getD v false) s.2)
    refine ⟨[eqVal], ?_⟩
    simp only [BVFormula.tokens, List.foldl_append, foldl_evalTokenStep_term, List.foldl_cons,
      List.foldl_nil, evalTokenStep, List.headD_cons, List.tail_cons, BVFormula.evalSlices, eqVal,
      map_eq_iff_forall_mem]
  | not φ ih =>
    obtain ⟨a₁, h₁⟩ := ih ts atoms fs
    refine ⟨a₁, ?_⟩
    simp [BVFormula.tokens, List.foldl_append, h₁, evalTokenStep, BVFormula.evalSlices]
  | and φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨a₁, h₁⟩ := ih₁ ts atoms fs
    obtain ⟨a₂, h₂⟩ := ih₂ ts (atoms ++ a₁) (φ₁.evalSlices slices :: fs)
    refine ⟨a₁ ++ a₂, ?_⟩
    simp [BVFormula.tokens, List.foldl_append, h₁, h₂, evalTokenStep, BVFormula.evalSlices,
      List.append_assoc]

/-- `evalFormulaOnSlices φ slices` computes `φ.evalSlices slices`. -/
theorem evalFormulaOnSlices_eq (φ : BVFormula) (slices : List (List Bool × ℕ)) :
    evalFormulaOnSlices φ slices = φ.evalSlices slices := by
  obtain ⟨_, h⟩ := foldl_evalTokenStep_formula slices φ [] [] []
  simp [evalFormulaOnSlices, h]

theorem computableInPolyTime_foldlEvalTokenStep {α : Type} {input : α ↪ List Bool}
    {φ : α → BVFormula} {slices : α → List (List Bool × ℕ)}
    (hφ : ComputableInPolyTime φ input encBVFormula)
    (hslices : ComputableInPolyTime slices input (encList (encPair encBits encNat))) :
    ComputableInPolyTime
      (fun x ↦ (φ x).tokens.foldl (evalTokenStep (slices x)) ([], [], []))
      input (encPair (encList encBits) (encPair encBits encBits)) := by
  let encSt := encPair (encList encBits) (encPair encBits encBits)
  have hstep : ComputableInPolyTime
      (fun q : (List (List Bool × ℕ) × (List (List Bool) × List Bool × List Bool)) × Token ↦
        evalTokenStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encList (encPair encBits encNat)) encSt) encToken) encSt := by
    have htag : ComputableInPolyTime
        (fun q : (List (List Bool × ℕ) × (List (List Bool) × List Bool × List Bool)) × Token ↦
          q.2.tag)
        (encPair (encPair (encList (encPair encBits encNat)) encSt) encToken)
        (encFinEnum TokenTag) := by fun_prop
    refine finite_cases (branch := fun choice
        (q : (List (List Bool × ℕ) × (List (List Bool) × List Bool × List Bool)) × Token) ↦
      match choice with
      | .var =>
        ((q.1.1.map fun (s : List Bool × ℕ) ↦ s.1.getD q.2.arg false) :: q.1.2.1,
          q.1.2.2.1, q.1.2.2.2)
      | .const =>
        ((q.1.1.map fun (s : List Bool × ℕ) ↦ binaryTestBit q.2.arg s.2) :: q.1.2.1,
          q.1.2.2.1, q.1.2.2.2)
      | .bitNot => ((q.1.2.1.headD []).map (!·) :: q.1.2.1.tail, q.1.2.2.1, q.1.2.2.2)
      | .bitAnd =>
        ((q.1.2.1.tail.headD []).zipWith (· && ·) (q.1.2.1.headD []) :: q.1.2.1.tail.tail,
          q.1.2.2.1, q.1.2.2.2)
      | .bitOr =>
        ((q.1.2.1.tail.headD []).zipWith (· || ·) (q.1.2.1.headD []) :: q.1.2.1.tail.tail,
          q.1.2.2.1, q.1.2.2.2)
      | .eq =>
        let eqVal := q.1.2.1.tail.headD [] == q.1.2.1.headD []
        (q.1.2.1.tail.tail, q.1.2.2.1 ++ [eqVal], eqVal :: q.1.2.2.2)
      | .lnot => (q.1.2.1, q.1.2.2.1, (!(q.1.2.2.2.headD false)) :: q.1.2.2.2.tail)
      | .land =>
        (q.1.2.1, q.1.2.2.1,
          (q.1.2.2.2.tail.headD false && q.1.2.2.2.headD false) :: q.1.2.2.2.tail.tail))
      htag fun choice ↦ ?_
    let encPair1 := encPair (encList (encPair encBits encNat)) encSt
    let encAll := encPair encPair1 encToken
    have hsl : ComputableInPolyTime
        (fun q : (List (List Bool × ℕ) × (List (List Bool) × List Bool × List Bool)) × Token ↦
          q.1.1) encAll (encList (encPair encBits encNat)) := (fst encPair1 encToken).fst'
    have hts : ComputableInPolyTime
        (fun q : (List (List Bool × ℕ) × (List (List Bool) × List Bool × List Bool)) × Token ↦
          q.1.2.1) encAll (encList encBits) := (fst encPair1 encToken).snd'.fst'
    have hatoms : ComputableInPolyTime
        (fun q : (List (List Bool × ℕ) × (List (List Bool) × List Bool × List Bool)) × Token ↦
          q.1.2.2.1) encAll encBits := (fst encPair1 encToken).snd'.snd'.fst'
    have hfs : ComputableInPolyTime
        (fun q : (List (List Bool × ℕ) × (List (List Bool) × List Bool × List Bool)) × Token ↦
          q.1.2.2.2) encAll encBits := (fst encPair1 encToken).snd'.snd'.snd'
    have harg : ComputableInPolyTime
        (fun q : (List (List Bool × ℕ) × (List (List Bool) × List Bool × List Bool)) × Token ↦
          q.2.arg) encAll encNat := by fun_prop
    have hts_hd : ComputableInPolyTime _ encAll encBits :=
      (headD (encA := encBits) []).comp hts
    have hts_tl : ComputableInPolyTime _ encAll (encList encBits) :=
      (listTail encBits).comp hts
    have hts_hd2 : ComputableInPolyTime _ encAll encBits :=
      (headD (encA := encBits) []).comp hts_tl
    have hts_tl2 : ComputableInPolyTime _ encAll (encList encBits) :=
      (listTail encBits).comp hts_tl
    have hfs_hd : ComputableInPolyTime _ encAll encBool :=
      (headD (encA := encBool) false).comp hfs
    have hfs_tl : ComputableInPolyTime _ encAll encBits :=
      bitsTail.comp hfs
    have hfs_hd2 : ComputableInPolyTime _ encAll encBool :=
      (headD (encA := encBool) false).comp hfs_tl
    have hfs_tl2 : ComputableInPolyTime _ encAll encBits :=
      bitsTail.comp hfs_tl
    cases choice <;> dsimp only
    · have hnew : ComputableInPolyTime
          (fun q : (List (List Bool × ℕ) × (List (List Bool) × List Bool × List Bool)) × Token ↦
            q.1.1.map fun s ↦ s.1.getD q.2.arg false) encAll encBits := by
        refine mapToBitsWithInput hsl ?_
        let encSlice := encPair encBits encNat
        have hbits_s : ComputableInPolyTime
            (fun r : ((List (List Bool × ℕ) × (List (List Bool) × List Bool × List Bool)) × Token) ×
              (List Bool × ℕ) ↦ r.2.1) (encPair encAll encSlice) encBits :=
          (snd encAll encSlice).fst'
        have hlen_s : ComputableInPolyTime _ (encPair encAll encSlice) encUnary :=
          length_bits.comp hbits_s
        have harg_r : ComputableInPolyTime _ (encPair encAll encSlice) encNat :=
          harg.comp (fst encAll encSlice)
        refine (bitsGetDWithInput hbits_s (binary_min_unary' hlen_s harg_r) false).of_enc_eq
          fun r ↦ ?_
        dsimp only [Function.comp_apply]
        by_cases h : r.1.2.arg < r.2.1.length
        · simp [Nat.min_eq_right h.le]
        · rw [Nat.min_eq_left (not_lt.mp h), List.getD_eq_default _ _ le_rfl,
            List.getD_eq_default _ _ (not_lt.mp h)]
      exact (cons' hnew hts).prod (hatoms.prod hfs)
    · have hnew : ComputableInPolyTime
          (fun q : (List (List Bool × ℕ) × (List (List Bool) × List Bool × List Bool)) × Token ↦
            q.1.1.map fun s ↦ binaryTestBit q.2.arg s.2) encAll encBits := by
        refine mapToBitsWithInput hsl ?_
        let encSlice := encPair encBits encNat
        exact computableInPolyTime_binaryTestBit
          (harg.comp (fst encAll encSlice)) (snd encAll encSlice).snd'
      exact (cons' hnew hts).prod (hatoms.prod hfs)
    · exact (cons' (bitsMapWithInput hts_hd (bool_not.comp (snd encAll encBool))) hts_tl).prod
        (hatoms.prod hfs)
    · exact (cons' (bitsZipWithInput (· && ·) hts_hd2 hts_hd) hts_tl2).prod (hatoms.prod hfs)
    · exact (cons' (bitsZipWithInput (· || ·) hts_hd2 hts_hd) hts_tl2).prod (hatoms.prod hfs)
    · have heqVal := hts_hd2.beq hts_hd
      exact hts_tl2.prod
        ((bitsAppend hatoms (bitsCons heqVal (const []))).prod (bitsCons heqVal hfs))
    · exact hts.prod (hatoms.prod (bitsCons (bool_not.comp hfs_hd) hfs_tl))
    · exact hts.prod (hatoms.prod (bitsCons (bool_and' hfs_hd2 hfs_hd) hfs_tl2))
  refine foldlWith_of_bounded_growth (encA := encToken) (encL := encList encToken)
    (encB := encSt) (par := slices) (list := fun x ↦ (φ x).tokens)
    (step := evalTokenStep) hslices (computableInPolyTime_formulaTokens.comp hφ)
    (const ([], [], [])) hstep
    (growth := fun x ↦ 4 * (slices x).length + 10)
    (by
      have hsl_len : PolyBounded (fun x ↦ (input x).length)
          (fun x ↦ (encList (encPair encBits encNat) (slices x)).length) :=
        hslices.polyBounded_length
      refine ((PolyBounded.const 4).mul hsl_len |>.add (PolyBounded.const 10)).mono fun x ↦ ?_
      have := length_le_length_encList (encPair encBits encNat) (slices x)
      omega)
    (fun x st tok _ ↦ ?_)
  rcases st with ⟨ts, atoms, fs⟩
  cases h : tok.tag
  · simp [evalTokenStep, h, encSt, encBits_apply, encList_cons, length_frame]; omega
  · simp [evalTokenStep, h, encSt, encBits_apply, encList_cons, length_frame]; omega
  · rcases ts with _ | ⟨u, us⟩ <;>
      simp [evalTokenStep, h, encSt, encBits_apply, encList_nil, encList_cons,
        length_frame]
  · rcases ts with _ | ⟨u₂, _ | ⟨u₁, us⟩⟩ <;>
      simp [evalTokenStep, h, encSt, encBits_apply, encList_nil, encList_cons,
        length_frame] <;> omega
  · rcases ts with _ | ⟨u₂, _ | ⟨u₁, us⟩⟩ <;>
      simp [evalTokenStep, h, encSt, encBits_apply, encList_nil, encList_cons,
        length_frame] <;> omega
  · rcases ts with _ | ⟨u₂, _ | ⟨u₁, us⟩⟩ <;>
      simp [evalTokenStep, h, encSt, encBits_apply, encList_nil, encList_cons,
        length_frame] <;> omega
  · rcases fs with _ | ⟨b, bs⟩ <;>
      simp [evalTokenStep, h, encSt, encBits_apply, length_frame]; omega
  · rcases fs with _ | ⟨b₂, _ | ⟨b₁, bs⟩⟩ <;>
      simp [evalTokenStep, h, encSt, encBits_apply, length_frame] <;> omega

/-- Polynomial-time computability of `evalFormulaOnSlices`. -/
@[fun_prop]
theorem computableInPolyTime_evalFormulaOnSlices {α : Type} {input : α ↪ List Bool}
    {φ : α → BVFormula} {slices : α → List (List Bool × ℕ)}
    (hφ : ComputableInPolyTime φ input encBVFormula)
    (hslices : ComputableInPolyTime slices input (encList (encPair encBits encNat))) :
    ComputableInPolyTime (fun x ↦ evalFormulaOnSlices (φ x) (slices x)) input encBool :=
  (headD (encA := encBool) (encL := encBits) false).comp
    (computableInPolyTime_foldlEvalTokenStep hφ hslices).snd'.snd'

/-! ### Model checking in `P` -/

/-- Instance of bit-vector model checking: bit-width `width`, variable interpretation `vals` as a
list of `width`-bit little-endian words (`vals[v][j]` is bit `j` of variable `x_v`), and formula
`φ`. -/
@[ext]
structure BVModelCheckInstance where
  /-- Bit-width `width` (encoded in unary). -/
  width : ℕ
  /-- Variable assignments as bit lists (missing variables or bits read as `false`). -/
  vals : List (List Bool)
  /-- Formula to evaluate. -/
  formula : BVFormula
  deriving DecidableEq, Inhabited

/-- Binary encoding of `BVModelCheckInstance`. -/
enc_structure encBVModelCheckInstance : BVModelCheckInstance where
  width : encUnary,
  vals : (encList encBits),
  formula : encBVFormula

/-- `BitVec width` interpretation associated with `I : BVModelCheckInstance`. -/
@[expose] def BVModelCheckInstance.assignment (I : BVModelCheckInstance) (v : ℕ) :
    BitVec I.width :=
  BitString.equivBitVec fun j : Fin I.width ↦ (I.vals.getD v []).getD j.1 false

/-- **Bit-vector model checking**: the instances `(width, vals, φ)` where `φ` evaluates to `true`
under `I.assignment`. -/
@[expose] def BVModelChecking : Set BVModelCheckInstance :=
  {I | I.formula.eval I.width I.assignment = true}

private def modelSlices (I : BVModelCheckInstance) : List (List Bool × ℕ) :=
  (List.range I.width).map fun j ↦ (I.vals.map fun w ↦ w.getD j false, j)

private lemma eval_eq_evalSlices_modelSlices (I : BVModelCheckInstance) :
    I.formula.eval I.width I.assignment = I.formula.evalSlices (modelSlices I) := by
  have hget (v j : ℕ) (hj : j < I.width) :
      (I.assignment v).getLsbD j = ((I.vals.map fun w ↦ w.getD j false).getD v false) := by
    rw [BVModelCheckInstance.assignment, BitString.getLsbD_equivBitVec _ ⟨j, hj⟩]
    by_cases hv : v < I.vals.length
    · rw [List.getD_eq_getElem (I.vals.map _) false (by simp [hv]), List.getElem_map,
        List.getD_eq_getElem I.vals [] hv]
    · rw [List.getD_eq_default (I.vals.map _) false (by simp; omega),
        List.getD_eq_default I.vals [] (not_lt.mp hv)]
      rfl
  have haux : ∀ φ : BVFormula,
      φ.eval I.width I.assignment = φ.evalSlices (modelSlices I) := by
    intro φ
    induction φ with
    | eq t₁ t₂ =>
      simp only [BVFormula.eval, BVFormula.evalSlices]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, BVTerm.eval_eq_iff_forall_bit]
      simp only [modelSlices, List.mem_map, List.mem_range]
      constructor
      · rintro h _ ⟨j, hj, rfl⟩
        simpa only [fun v ↦ hget v j hj] using h j hj
      · intro h j hj
        simpa only [fun v ↦ hget v j hj] using
          h (I.vals.map fun w ↦ w.getD j false, j) ⟨j, hj, rfl⟩
    | not φ ih => simp [BVFormula.eval, BVFormula.evalSlices, ih]
    | and φ₁ φ₂ ih₁ ih₂ => simp [BVFormula.eval, BVFormula.evalSlices, ih₁, ih₂]
  exact haux I.formula

/-- **Bit-vector model checking belongs to `P`.** -/
theorem modelChecking_mem_P : BVModelChecking ∈ P encBVModelCheckInstance := by
  let decider (I : BVModelCheckInstance) : Bool :=
    evalFormulaOnSlices I.formula (modelSlices I)
  have hms : ComputableInPolyTime modelSlices encBVModelCheckInstance
      (encList (encPair encBits encNat)) := by
    unfold modelSlices
    refine mapWithInput (range.comp (by fun_prop)) ?_
    have hj_u : ComputableInPolyTime (fun p : BVModelCheckInstance × ℕ ↦ p.2)
        (encPair encBVModelCheckInstance encUnary) encUnary := snd _ _
    have hslice : ComputableInPolyTime
        (fun p : BVModelCheckInstance × ℕ ↦ p.1.vals.map fun w ↦ w.getD p.2 false)
        (encPair encBVModelCheckInstance encUnary) encBits := by
      refine mapToBitsWithInput (by fun_prop) ?_
      have hget : ComputableInPolyTime
          (fun q : (BVModelCheckInstance × ℕ) × List Bool ↦ (q.2[q.1.2]?).getD false)
          (encPair (encPair encBVModelCheckInstance encUnary) encBits) encBool := by fun_prop
      exact hget.of_enc_eq fun q ↦ by rw [List.getD_eq_getElem?_getD]
    exact hslice.prod (unary_to_binary.comp hj_u)
  refine ⟨decider, computableInPolyTime_evalFormulaOnSlices (by fun_prop) hms, fun I ↦ ?_⟩
  simp only [BVModelChecking, Set.mem_ofPred_eq, decider, evalFormulaOnSlices_eq,
    eval_eq_evalSlices_modelSlices]

/-! ### Slice-compression small-model theorem and `NP`-completeness of `BVSAT` -/

/-- Instance of fixed-size bitwise bit-vector satisfiability (`BVSAT`), with binary-encoded
bit-width `width` (`encNat`) and formula `formula`. -/
@[ext]
structure BVSATInstance where
  /-- Bit-width `ℓ` (encoded in binary). -/
  width : ℕ
  /-- Bit-vector formula `φ`. -/
  formula : BVFormula
  deriving DecidableEq, Inhabited

/-- Binary encoding of `BVSATInstance`: bit-width in **binary** (`encNat`) and formula via
`encBVFormula`. -/
enc_structure encBVSATInstance : BVSATInstance where
  width : encNat,
  formula : encBVFormula

/-- Well-formedness of a `BVSATInstance`: positive bit-width `1 ≤ width` and all constants strictly
below `2 ^ width`. -/
@[expose] def BVSATInstance.WellFormed (I : BVSATInstance) : Prop :=
  1 ≤ I.width ∧ I.formula.ConstantsBelow (2 ^ I.width)

/-- **Fixed-size bitwise bit-vector satisfiability (`BVSAT`)**:
well-formed instances `(width, φ)` (with binary-encoded `width ≥ 1` and constants `< 2 ^ width`)
that have a satisfying `BitVec width` assignment.
-/
@[expose] def BVSAT : Set BVSATInstance :=
  {I | I.WellFormed ∧ I.formula.Satisfiable I.width}

/-- Maximum variable index `+ 1` occurring in `t`. -/
@[expose] def BVTerm.varBound : BVTerm → ℕ
  | .var idx => idx + 1
  | .const _ => 0
  | .bitNot t => t.varBound
  | .bitAnd t₁ t₂ => max t₁.varBound t₂.varBound
  | .bitOr t₁ t₂ => max t₁.varBound t₂.varBound

/-- Maximum variable index `+ 1` occurring in `φ`. -/
@[expose] def BVFormula.varBound : BVFormula → ℕ
  | .eq t₁ t₂ => max t₁.varBound t₂.varBound
  | .not φ => φ.varBound
  | .and φ₁ φ₂ => max φ₁.varBound φ₂.varBound

theorem evalBit_congr_vars {t : BVTerm} {s₁ s₂ : ℕ → Bool} (j : ℕ)
    (h : ∀ v < t.varBound, s₁ v = s₂ v) :
    t.evalBit s₁ j = t.evalBit s₂ j := by
  induction t with
  | var idx => exact h idx (Nat.lt_succ_self idx)
  | const _ => rfl
  | bitNot t ih => simp [BVTerm.evalBit, ih h]
  | bitAnd t₁ t₂ ih₁ ih₂ =>
    simp only [BVTerm.varBound] at h
    simp [BVTerm.evalBit, ih₁ fun v hv ↦ h v (lt_of_lt_of_le hv (le_max_left _ _)),
      ih₂ fun v hv ↦ h v (lt_of_lt_of_le hv (le_max_right _ _))]
  | bitOr t₁ t₂ ih₁ ih₂ =>
    simp only [BVTerm.varBound] at h
    simp [BVTerm.evalBit, ih₁ fun v hv ↦ h v (lt_of_lt_of_le hv (le_max_left _ _)),
      ih₂ fun v hv ↦ h v (lt_of_lt_of_le hv (le_max_right _ _))]

/-- List of atomic equality pairs `(t₁, t₂)` occurring in `φ`. -/
@[expose] def BVFormula.eqAtoms : BVFormula → List (BVTerm × BVTerm)
  | .eq t₁ t₂ => [(t₁, t₂)]
  | .not φ => φ.eqAtoms
  | .and φ₁ φ₂ => φ₁.eqAtoms ++ φ₂.eqAtoms

theorem length_eqAtoms_le_tokens (φ : BVFormula) :
    φ.eqAtoms.length ≤ φ.tokens.length := by
  induction φ with
  | eq t₁ t₂ =>
    simp only [BVFormula.eqAtoms, BVFormula.tokens, List.length_append, List.length_singleton]
    omega
  | not φ ih => simp only [BVFormula.eqAtoms, BVFormula.tokens, List.length_append]; omega
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [BVFormula.eqAtoms, BVFormula.tokens, List.length_append]; omega

private lemma maxConstSize_term_le_enc {φ : BVFormula} {t : BVTerm}
    (ht : ∀ tok ∈ t.tokens, tok ∈ φ.tokens) :
    t.maxConstSize ≤ (encBVFormula φ).length := by
  induction t with
  | var _ => exact Nat.zero_le _
  | const c =>
    have hmem : (⟨.const, c⟩ : Token) ∈ φ.tokens := ht _ (by simp [BVTerm.tokens])
    have htok : (encToken ⟨.const, c⟩).length ≤ (encBVFormula φ).length :=
      length_le_encList_of_mem encToken hmem
    have harg : (encNat c).length ≤ (encToken ⟨.const, c⟩).length :=
      encToken_arg_length_le ⟨.const, c⟩
    rw [encNat_apply, Nat.size_eq_bits_len] at harg
    exact harg.trans htok
  | bitNot t ih =>
    exact ih fun tok htok ↦ ht tok (by simp [BVTerm.tokens, htok])
  | bitAnd t₁ t₂ ih₁ ih₂ =>
    exact max_le (ih₁ fun tok htok ↦ ht tok (by simp [BVTerm.tokens, htok]))
      (ih₂ fun tok htok ↦ ht tok (by simp [BVTerm.tokens, htok]))
  | bitOr t₁ t₂ ih₁ ih₂ =>
    exact max_le (ih₁ fun tok htok ↦ ht tok (by simp [BVTerm.tokens, htok]))
      (ih₂ fun tok htok ↦ ht tok (by simp [BVTerm.tokens, htok]))

theorem maxConstSize_le_length_encBVFormula (φ : BVFormula) :
    φ.maxConstSize ≤ (encBVFormula φ).length := by
  have haux : ∀ ψ : BVFormula, (∀ tok ∈ ψ.tokens, tok ∈ φ.tokens) →
      ψ.maxConstSize ≤ (encBVFormula φ).length := by
    intro ψ
    induction ψ with
    | eq t₁ t₂ =>
      intro hψ
      exact max_le
        (maxConstSize_term_le_enc fun tok htok ↦ hψ tok (by simp [BVFormula.tokens, htok]))
        (maxConstSize_term_le_enc fun tok htok ↦ hψ tok (by simp [BVFormula.tokens, htok]))
    | not ψ ih =>
      intro hψ
      exact ih fun tok htok ↦ hψ tok (by simp [BVFormula.tokens, htok])
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      intro hψ
      exact max_le
        (ih₁ fun tok htok ↦ hψ tok (by simp [BVFormula.tokens, htok]))
        (ih₂ fun tok htok ↦ hψ tok (by simp [BVFormula.tokens, htok]))
  exact haux φ fun _ h ↦ h

/-- **Well-formedness characterization via `maxConstSize`**: since `c < 2 ^ width ↔ c.size ≤ width`
(`Nat.size_le`), `I.WellFormed` holds iff `1 ≤ I.width` and `I.formula.maxConstSize ≤ I.width`! -/
theorem wellFormed_iff_maxConstSize_le (I : BVSATInstance) :
    I.WellFormed ↔ 1 ≤ I.width ∧ I.formula.maxConstSize ≤ I.width := by
  have hterm : ∀ (t : BVTerm) (w : ℕ), t.ConstantsBelow (2 ^ w) ↔ t.maxConstSize ≤ w := by
    intro t w
    induction t with
    | var _ => simp [BVTerm.ConstantsBelow, BVTerm.maxConstSize]
    | const c => simp [BVTerm.ConstantsBelow, BVTerm.maxConstSize, Nat.size_le]
    | bitNot t ih => exact ih
    | bitAnd t₁ t₂ ih₁ ih₂ => simp [BVTerm.ConstantsBelow, BVTerm.maxConstSize, ih₁, ih₂]
    | bitOr t₁ t₂ ih₁ ih₂ => simp [BVTerm.ConstantsBelow, BVTerm.maxConstSize, ih₁, ih₂]
  have hform : ∀ (φ : BVFormula) (w : ℕ), φ.ConstantsBelow (2 ^ w) ↔ φ.maxConstSize ≤ w := by
    intro φ w
    induction φ with
    | eq t₁ t₂ => simp [BVFormula.ConstantsBelow, BVFormula.maxConstSize, hterm]
    | not φ ih => exact ih
    | and φ₁ φ₂ ih₁ ih₂ => simp [BVFormula.ConstantsBelow, BVFormula.maxConstSize, ih₁, ih₂]
  simp [BVSATInstance.WellFormed, hform]

/-! ### Semantic constructor equations and characterization lemmas -/

theorem BVFormula.or_eq (φ₁ φ₂ : BVFormula) :
    BVFormula.or φ₁ φ₂ = .not (.and (.not φ₁) (.not φ₂)) := rfl

theorem BVFormula.neq_eq (t₁ t₂ : BVTerm) : BVFormula.neq t₁ t₂ = .not (.eq t₁ t₂) := rfl

@[simp] theorem BVTerm.eval_var (w : ℕ) (σ : ℕ → BitVec w) (i : ℕ) :
    (BVTerm.var i).eval w σ = σ i := rfl
@[simp] theorem BVTerm.eval_const (w : ℕ) (σ : ℕ → BitVec w) (c : ℕ) :
    (BVTerm.const c).eval w σ = BitVec.ofNat w c := rfl
@[simp] theorem BVTerm.eval_bitNot (w : ℕ) (σ : ℕ → BitVec w) (t : BVTerm) :
    (BVTerm.bitNot t).eval w σ = ~~~(t.eval w σ) := rfl
@[simp] theorem BVTerm.eval_bitAnd (w : ℕ) (σ : ℕ → BitVec w) (t₁ t₂ : BVTerm) :
    (BVTerm.bitAnd t₁ t₂).eval w σ = (t₁.eval w σ &&& t₂.eval w σ) := rfl
@[simp] theorem BVTerm.eval_bitOr (w : ℕ) (σ : ℕ → BitVec w) (t₁ t₂ : BVTerm) :
    (BVTerm.bitOr t₁ t₂).eval w σ = (t₁.eval w σ ||| t₂.eval w σ) := rfl

@[simp] theorem BVFormula.eval_eq (w : ℕ) (σ : ℕ → BitVec w) (t₁ t₂ : BVTerm) :
    (BVFormula.eq t₁ t₂).eval w σ = decide (t₁.eval w σ = t₂.eval w σ) := rfl
@[simp] theorem BVFormula.eval_not (w : ℕ) (σ : ℕ → BitVec w) (φ : BVFormula) :
    (BVFormula.not φ).eval w σ = !(φ.eval w σ) := rfl
@[simp] theorem BVFormula.eval_and (w : ℕ) (σ : ℕ → BitVec w) (φ₁ φ₂ : BVFormula) :
    (BVFormula.and φ₁ φ₂).eval w σ = (φ₁.eval w σ && φ₂.eval w σ) := rfl
@[simp] theorem BVFormula.eval_neq (w : ℕ) (σ : ℕ → BitVec w) (t₁ t₂ : BVTerm) :
    (BVFormula.neq t₁ t₂).eval w σ = !(decide (t₁.eval w σ = t₂.eval w σ)) := rfl

@[simp] theorem BVTerm.constantsBelow_var (b i : ℕ) :
    (BVTerm.var i).ConstantsBelow b ↔ True := Iff.rfl
@[simp] theorem BVTerm.constantsBelow_const (b c : ℕ) :
    (BVTerm.const c).ConstantsBelow b ↔ c < b := Iff.rfl
@[simp] theorem BVTerm.constantsBelow_bitNot (b : ℕ) (t : BVTerm) :
    (BVTerm.bitNot t).ConstantsBelow b ↔ t.ConstantsBelow b := Iff.rfl
theorem BVTerm.constantsBelow_bitAnd_iff (b : ℕ) (t₁ t₂ : BVTerm) :
    (BVTerm.bitAnd t₁ t₂).ConstantsBelow b ↔ t₁.ConstantsBelow b ∧ t₂.ConstantsBelow b := Iff.rfl
theorem BVTerm.constantsBelow_bitOr_iff (b : ℕ) (t₁ t₂ : BVTerm) :
    (BVTerm.bitOr t₁ t₂).ConstantsBelow b ↔ t₁.ConstantsBelow b ∧ t₂.ConstantsBelow b := Iff.rfl

theorem BVFormula.constantsBelow_eq_iff (b : ℕ) (t₁ t₂ : BVTerm) :
    (BVFormula.eq t₁ t₂).ConstantsBelow b ↔ t₁.ConstantsBelow b ∧ t₂.ConstantsBelow b := Iff.rfl
@[simp] theorem BVFormula.constantsBelow_not (b : ℕ) (φ : BVFormula) :
    (BVFormula.not φ).ConstantsBelow b ↔ φ.ConstantsBelow b := Iff.rfl
theorem BVFormula.constantsBelow_and_iff (b : ℕ) (φ₁ φ₂ : BVFormula) :
    (BVFormula.and φ₁ φ₂).ConstantsBelow b ↔ φ₁.ConstantsBelow b ∧ φ₂.ConstantsBelow b := Iff.rfl

@[simp] theorem BVTerm.evalBit_var (s : ℕ → Bool) (j i : ℕ) :
    (BVTerm.var i).evalBit s j = s i := rfl
@[simp] theorem BVTerm.evalBit_const (s : ℕ → Bool) (j c : ℕ) :
    (BVTerm.const c).evalBit s j = c.testBit j := rfl
@[simp] theorem BVTerm.evalBit_bitNot (s : ℕ → Bool) (j : ℕ) (t : BVTerm) :
    (BVTerm.bitNot t).evalBit s j = !(t.evalBit s j) := rfl
@[simp] theorem BVTerm.evalBit_bitAnd (s : ℕ → Bool) (j : ℕ) (t₁ t₂ : BVTerm) :
    (BVTerm.bitAnd t₁ t₂).evalBit s j = (t₁.evalBit s j && t₂.evalBit s j) := rfl
@[simp] theorem BVTerm.evalBit_bitOr (s : ℕ → Bool) (j : ℕ) (t₁ t₂ : BVTerm) :
    (BVTerm.bitOr t₁ t₂).evalBit s j = (t₁.evalBit s j || t₂.evalBit s j) := rfl

@[simp] theorem BVTerm.maxConstSize_var (i : ℕ) : (BVTerm.var i).maxConstSize = 0 := rfl
@[simp] theorem BVTerm.maxConstSize_const (c : ℕ) : (BVTerm.const c).maxConstSize = c.size := rfl
@[simp] theorem BVTerm.maxConstSize_bitNot (t : BVTerm) :
    (BVTerm.bitNot t).maxConstSize = t.maxConstSize := rfl
@[simp] theorem BVTerm.maxConstSize_bitAnd (t₁ t₂ : BVTerm) :
    (BVTerm.bitAnd t₁ t₂).maxConstSize = max t₁.maxConstSize t₂.maxConstSize := rfl
@[simp] theorem BVTerm.maxConstSize_bitOr (t₁ t₂ : BVTerm) :
    (BVTerm.bitOr t₁ t₂).maxConstSize = max t₁.maxConstSize t₂.maxConstSize := rfl

@[simp] theorem BVFormula.maxConstSize_eq (t₁ t₂ : BVTerm) :
    (BVFormula.eq t₁ t₂).maxConstSize = max t₁.maxConstSize t₂.maxConstSize := rfl
@[simp] theorem BVFormula.maxConstSize_not (φ : BVFormula) :
    (BVFormula.not φ).maxConstSize = φ.maxConstSize := rfl
@[simp] theorem BVFormula.maxConstSize_and (φ₁ φ₂ : BVFormula) :
    (BVFormula.and φ₁ φ₂).maxConstSize = max φ₁.maxConstSize φ₂.maxConstSize := rfl

@[simp] theorem BVTerm.tokens_var (i : ℕ) : (BVTerm.var i).tokens = [⟨.var, i⟩] := rfl
@[simp] theorem BVTerm.tokens_const (c : ℕ) : (BVTerm.const c).tokens = [⟨.const, c⟩] := rfl
@[simp] theorem BVTerm.tokens_bitNot (t : BVTerm) :
    (BVTerm.bitNot t).tokens = t.tokens ++ [⟨.bitNot, 0⟩] := rfl
@[simp] theorem BVTerm.tokens_bitAnd (t₁ t₂ : BVTerm) :
    (BVTerm.bitAnd t₁ t₂).tokens = t₁.tokens ++ t₂.tokens ++ [⟨.bitAnd, 0⟩] := rfl
@[simp] theorem BVTerm.tokens_bitOr (t₁ t₂ : BVTerm) :
    (BVTerm.bitOr t₁ t₂).tokens = t₁.tokens ++ t₂.tokens ++ [⟨.bitOr, 0⟩] := rfl

@[simp] theorem BVFormula.tokens_eq (t₁ t₂ : BVTerm) :
    (BVFormula.eq t₁ t₂).tokens = t₁.tokens ++ t₂.tokens ++ [⟨.eq, 0⟩] := rfl
@[simp] theorem BVFormula.tokens_not (φ : BVFormula) :
    (BVFormula.not φ).tokens = φ.tokens ++ [⟨.lnot, 0⟩] := rfl
@[simp] theorem BVFormula.tokens_and (φ₁ φ₂ : BVFormula) :
    (BVFormula.and φ₁ φ₂).tokens = φ₁.tokens ++ φ₂.tokens ++ [⟨.land, 0⟩] := rfl

@[simp] theorem evalTokenStep_eq (slices : List (List Bool × ℕ))
    (st : List (List Bool) × List Bool × List Bool) (a : ℕ) :
    evalTokenStep slices st ⟨.eq, a⟩ =
      (st.1.tail.tail, st.2.1 ++ [st.1.tail.headD [] == st.1.headD []],
        (st.1.tail.headD [] == st.1.headD []) :: st.2.2) := rfl
@[simp] theorem evalTokenStep_lnot (slices : List (List Bool × ℕ))
    (st : List (List Bool) × List Bool × List Bool) (a : ℕ) :
    evalTokenStep slices st ⟨.lnot, a⟩ =
      (st.1, st.2.1, (!(st.2.2.headD false)) :: st.2.2.tail) := rfl
@[simp] theorem evalTokenStep_land (slices : List (List Bool × ℕ))
    (st : List (List Bool) × List Bool × List Bool) (a : ℕ) :
    evalTokenStep slices st ⟨.land, a⟩ =
      (st.1, st.2.1, (st.2.2.tail.headD false && st.2.2.headD false) :: st.2.2.tail.tail) := rfl

@[simp] theorem BVFormula.evalSlices_eq (slices : List (List Bool × ℕ)) (t₁ t₂ : BVTerm) :
    (BVFormula.eq t₁ t₂).evalSlices slices =
      decide (∀ p ∈ slices,
        t₁.evalBit (fun v ↦ p.1.getD v false) p.2 =
          t₂.evalBit (fun v ↦ p.1.getD v false) p.2) := rfl
@[simp] theorem BVFormula.evalSlices_not (slices : List (List Bool × ℕ)) (φ : BVFormula) :
    (BVFormula.not φ).evalSlices slices = !(φ.evalSlices slices) := rfl
@[simp] theorem BVFormula.evalSlices_and (slices : List (List Bool × ℕ)) (φ₁ φ₂ : BVFormula) :
    (BVFormula.and φ₁ φ₂).evalSlices slices =
      (φ₁.evalSlices slices && φ₂.evalSlices slices) := rfl

@[simp] theorem BVTerm.varBound_var (i : ℕ) : (BVTerm.var i).varBound = i + 1 := rfl
@[simp] theorem BVTerm.varBound_const (c : ℕ) : (BVTerm.const c).varBound = 0 := rfl
@[simp] theorem BVTerm.varBound_bitNot (t : BVTerm) :
    (BVTerm.bitNot t).varBound = t.varBound := rfl
@[simp] theorem BVTerm.varBound_bitAnd (t₁ t₂ : BVTerm) :
    (BVTerm.bitAnd t₁ t₂).varBound = max t₁.varBound t₂.varBound := rfl
@[simp] theorem BVTerm.varBound_bitOr (t₁ t₂ : BVTerm) :
    (BVTerm.bitOr t₁ t₂).varBound = max t₁.varBound t₂.varBound := rfl

@[simp] theorem BVFormula.varBound_eq (t₁ t₂ : BVTerm) :
    (BVFormula.eq t₁ t₂).varBound = max t₁.varBound t₂.varBound := rfl
@[simp] theorem BVFormula.varBound_not (φ : BVFormula) :
    (BVFormula.not φ).varBound = φ.varBound := rfl
@[simp] theorem BVFormula.varBound_and (φ₁ φ₂ : BVFormula) :
    (BVFormula.and φ₁ φ₂).varBound = max φ₁.varBound φ₂.varBound := rfl

@[simp] theorem BVFormula.eqAtoms_eq (t₁ t₂ : BVTerm) :
    (BVFormula.eq t₁ t₂).eqAtoms = [(t₁, t₂)] := rfl
@[simp] theorem BVFormula.eqAtoms_not (φ : BVFormula) :
    (BVFormula.not φ).eqAtoms = φ.eqAtoms := rfl
@[simp] theorem BVFormula.eqAtoms_and (φ₁ φ₂ : BVFormula) :
    (BVFormula.and φ₁ φ₂).eqAtoms = φ₁.eqAtoms ++ φ₂.eqAtoms := rfl

theorem BVSATInstance.wellFormed_iff (I : BVSATInstance) :
    I.WellFormed ↔ 1 ≤ I.width ∧ I.formula.ConstantsBelow (2 ^ I.width) := Iff.rfl

theorem mem_bvsat_iff (I : BVSATInstance) :
    I ∈ BVSAT ↔ I.WellFormed ∧ I.formula.Satisfiable I.width := Iff.rfl

-- Non-vacuity witness: concrete 4-bit model-checking instance in `BVModelChecking`.
example :
    (⟨4, [[true, false, true, false]], .eq (.bitAnd (.var 0) (.const 5)) (.const 5)⟩ :
      BVModelCheckInstance) ∈ BVModelChecking := by
  change BVFormula.eval 4 _ _ = true
  decide

end BitVectorLogic

end CslibFrontier
