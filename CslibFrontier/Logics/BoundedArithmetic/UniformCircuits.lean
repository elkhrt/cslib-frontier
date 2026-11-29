/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Circuit.Boolean.FanInTwo
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.CompositionDepth
public import CslibFrontier.Computability.Circuit.Encoding.MapOp
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Computability.Circuit.SimulationDepth
import CslibFrontier.Computability.Languages.Slice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.Log

/-!
# Uniform Boolean circuit families (`NC`, `AC`, `FNC`)

This module defines polynomial-time and logarithmic-space uniformity predicates for families of
Boolean circuits over arbitrary signatures and bases, establishes the uniform circuit language
classes `PUniformNC`, `LUniformNC`, `PUniformAC`, `LUniformAC` and their unions, defines the
multi-output uniform function classes `InPUniformFNC` and `InLUniformFNC`, and proves their core
structural properties:

* every log-space uniform family is polynomial-time uniform and has polynomially bounded gate count
  and output arity;
* uniform `FNC^k` is closed under sequential composition (`InPUniformFNC.comp`), parallel pairing
  (`InPUniformFNC.append`), uniform 2-to-1 multiplexing (`InPUniformFNC.ite`), and pure wirings;
* uniform `NC^k` is closed under preimages by uniform `FNC^j` functions and under Boolean
  operations;
* uniform bounded fan-in simulation embeds `LUniformNC k ⊆ LUniformAC k`,
  `PUniformNC k ⊆ PUniformAC k`, and `PUniformAC k ⊆ PUniformNC (k + 1)` via an explicit
  heap-indexed balanced binary tree expansion, yielding equality of the uniform unions
  `PUniformNCUnion = PUniformACUnion`;
* every polynomial-time (and hence every log-space) uniform `NC^k` language lies in `P`.

## Main definitions

* `Cslib.Logic.BoundedArithmetic.IsLogSpaceUniform`,
  `Cslib.Logic.BoundedArithmetic.IsPolyTimeUniform`: uniformity predicates on circuit families.
* `Cslib.Logic.BoundedArithmetic.PUniformDepthClass`,
  `Cslib.Logic.BoundedArithmetic.LUniformDepthClass`: uniform depth-bounded circuit classes.
* `Cslib.Logic.BoundedArithmetic.PUniformNC`, `Cslib.Logic.BoundedArithmetic.LUniformNC`,
  `Cslib.Logic.BoundedArithmetic.PUniformNCUnion`, `Cslib.Logic.BoundedArithmetic.LUniformNCUnion`:
  uniform `NC^k` and `NC`.
* `Cslib.Logic.BoundedArithmetic.PUniformAC`, `Cslib.Logic.BoundedArithmetic.LUniformAC`,
  `Cslib.Logic.BoundedArithmetic.PUniformACUnion`, `Cslib.Logic.BoundedArithmetic.LUniformACUnion`:
  uniform `AC^k` and `AC`.
* `Cslib.Logic.BoundedArithmetic.ComputesFamily`,
  `Cslib.Logic.BoundedArithmetic.InPUniformFNC`, `Cslib.Logic.BoundedArithmetic.InLUniformFNC`,
  `Cslib.Logic.BoundedArithmetic.InPUniformFNCUnion`: multi-output uniform `FNC` function classes.
* `Cslib.Logic.BoundedArithmetic.muxCircuit`: depth-3 De Morgan 2-to-1 multiplexer circuit.
* `Cslib.Logic.BoundedArithmetic.heapTreeCircuit`: heap-indexed balanced fan-in-2 tree circuit
  simulating an `m`-ary conjunction or disjunction in depth `≤ ⌈log₂ m⌉`.

## Main results

* `Cslib.Logic.BoundedArithmetic.IsLogSpaceUniform.isPolyTimeUniform`: log-space uniformity implies
  polynomial-time uniformity.
* `Cslib.Logic.BoundedArithmetic.IsPolyTimeUniform.polynomiallyBounded_size`: polynomial-time
  uniform families have polynomially bounded gate count.
* `Cslib.Logic.BoundedArithmetic.InPUniformFNC.comp`, `InPUniformFNC.append`,
  `InPUniformFNC.ite`: closure of uniform `FNC` under composition, pairing, and branching.
* `Cslib.Logic.BoundedArithmetic.PUniformNC_subset_PUniformAC`,
  `Cslib.Logic.BoundedArithmetic.LUniformNC_subset_LUniformAC`,
  `Cslib.Logic.BoundedArithmetic.PUniformAC_subset_PUniformNC_succ`,
  `Cslib.Logic.BoundedArithmetic.PUniformNCUnion_eq_PUniformACUnion`: uniform bounded fan-in
  simulation and equality of uniform `NC` and `AC`.
* `Cslib.Logic.BoundedArithmetic.PUniformNC_subset_P`,
  `Cslib.Logic.BoundedArithmetic.LUniformNC_subset_P`: uniform `NC^k ⊆ P`.
-/

@[expose] public section

namespace Cslib.Logic.BoundedArithmetic

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM

/-! ### Small encoding conversion helpers -/

/-- Converting a unary natural number to binary is computable in polynomial time. -/
theorem computableInPolyTime_unaryToNat :
    ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
  (ComputableInLogSpace.unaryToBinary ComputableInLogSpace.id).computableInPolyTime

/-- Replacing a polynomial-time function by a pointwisely equal one preserves polynomial-time
computability. -/
theorem computableInPolyTime_congr_fun {α β : Type*} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f g : α → β} (hf : ComputableInPolyTime f encIn encOut)
    (h : ∀ a, g a = f a) : ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-! ### Uniformity predicates for circuit families -/

section Uniformity

variable {σ : Signature}

/-- A circuit family `C : ∀ n, Circuit σ n (out n)` is **log-space uniform** with respect to the
operation encoding `encOp` when the map sending `n` in unary (`1ⁿ`) to the serialized circuit code
`(C n).code` is computable in deterministic logarithmic space. -/
def IsLogSpaceUniform (encOp : σ.Op ↪ List Bool) {out : ℕ → ℕ}
    (C : ∀ n, Circuit σ n (out n)) : Prop :=
  ComputableInLogSpace (fun n => (C n).code) encUnary (Circuit.encCode encOp)

/-- A circuit family `C : ∀ n, Circuit σ n (out n)` is **polynomial-time uniform** with respect to
the operation encoding `encOp` when the map sending `n` in unary (`1ⁿ`) to the serialized circuit
code `(C n).code` is computable in deterministic polynomial time. -/
def IsPolyTimeUniform (encOp : σ.Op ↪ List Bool) {out : ℕ → ℕ}
    (C : ∀ n, Circuit σ n (out n)) : Prop :=
  ComputableInPolyTime (fun n => (C n).code) encUnary (Circuit.encCode encOp)

/-- Every log-space uniform circuit family is polynomial-time uniform. -/
theorem IsLogSpaceUniform.isPolyTimeUniform {encOp : σ.Op ↪ List Bool} {out : ℕ → ℕ}
    {C : ∀ n, Circuit σ n (out n)} (h : IsLogSpaceUniform encOp C) :
    IsPolyTimeUniform encOp C :=
  ComputableInLogSpace.computableInPolyTime h

/-- For constant output arity `m`, log-space uniformity of `(C n).code` is equivalent to log-space
computability of the dependent pair `⟨n, C n⟩` under `Circuit.encCircuit encOp m`. -/
theorem isLogSpaceUniform_iff_encCircuit (encOp : σ.Op ↪ List Bool) {m : ℕ}
    (C : ∀ n, Circuit σ n m) :
    IsLogSpaceUniform encOp C ↔
      ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ n m)) encUnary
        (Circuit.encCircuit encOp m) := by
  constructor
  · intro h
    exact ComputableInLogSpace.congr (ComputableInLogSpace.pair ComputableInLogSpace.id h)
      fun _ => rfl
  · intro h
    have hpair : ComputableInLogSpace (fun n => (n, (C n).code)) encUnary
        (encPair encUnary (Circuit.encCode encOp)) :=
      ComputableInLogSpace.congr h fun _ => rfl
    exact ComputableInLogSpace.comp (ComputableInLogSpace.snd encUnary (Circuit.encCode encOp))
      hpair

/-- For constant output arity `m`, polynomial-time uniformity of `(C n).code` is equivalent to
polynomial-time computability of `⟨n, C n⟩` under `Circuit.encCircuit encOp m`. -/
theorem isPolyTimeUniform_iff_encCircuit (encOp : σ.Op ↪ List Bool) {m : ℕ}
    (C : ∀ n, Circuit σ n m) :
    IsPolyTimeUniform encOp C ↔
      ComputableInPolyTime (fun n => (⟨n, C n⟩ : Σ n, Circuit σ n m)) encUnary
        (Circuit.encCircuit encOp m) := by
  constructor
  · intro h
    have hpair : ComputableInPolyTime (fun n => (n, (C n).code)) encUnary
        (encPair encUnary (Circuit.encCode encOp)) :=
      ComputableInPolyTime.pair (ComputableInPolyTime.id' (encIn := encUnary)) h
    exact hpair.of_enc_eq fun _ => rfl
  · intro h
    have hpair : ComputableInPolyTime (fun n => (n, (C n).code)) encUnary
        (encPair encUnary (Circuit.encCode encOp)) :=
      h.of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.snd encUnary (Circuit.encCode encOp)).comp hpair

/-- The serialized length of a circuit code bounds its gate count. -/
theorem size_le_length_encCode (encOp : σ.Op ↪ List Bool) {n m : ℕ} (c : Circuit σ n m) :
    c.size ≤ (Circuit.encCode encOp c.code).length := by
  have h1 : c.code.1.length ≤ (encList (Circuit.encGate encOp) c.code.1).length :=
    SizedListEncoding.length_le (encA := Circuit.encGate encOp)
      (encL := encList (Circuit.encGate encOp)) _
  rw [Circuit.length_code_fst] at h1
  rw [Circuit.encCode, length_encPair]
  omega

/-- The serialized length of a circuit code bounds its number of outputs. -/
theorem out_le_length_encCode (encOp : σ.Op ↪ List Bool) {n m : ℕ} (c : Circuit σ n m) :
    m ≤ (Circuit.encCode encOp c.code).length := by
  have h1 : c.code.2.length ≤ (encList encNat c.code.2).length :=
    SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _
  have hlen : c.code.2.length = m := by simp [Circuit.code]
  rw [hlen] at h1
  rw [Circuit.encCode, length_encPair]
  omega

/-- Every polynomial-time uniform circuit family has polynomially bounded encoded code length. -/
theorem IsPolyTimeUniform.polynomiallyBounded_encCode_length {encOp : σ.Op ↪ List Bool}
    {out : ℕ → ℕ} {C : ∀ n, Circuit σ n (out n)} (h : IsPolyTimeUniform encOp C) :
    PolynomiallyBounded fun n => (Circuit.encCode encOp (C n).code).length := by
  obtain ⟨t, s, ht, -, htm⟩ := h
  refine ht.mono_of_le fun n => ?_
  obtain ⟨k, Q, -, tm, hrun⟩ := htm
  have hlen := (hrun n).length_output_le
  simpa [encUnary_apply] using hlen

/-- Every polynomial-time uniform circuit family has polynomially bounded gate count. -/
theorem IsPolyTimeUniform.polynomiallyBounded_size {encOp : σ.Op ↪ List Bool} {out : ℕ → ℕ}
    {C : ∀ n, Circuit σ n (out n)} (h : IsPolyTimeUniform encOp C) :
    PolynomiallyBounded fun n => (C n).size :=
  h.polynomiallyBounded_encCode_length.mono_of_le fun n => size_le_length_encCode encOp (C n)

/-- Every polynomial-time uniform circuit family has polynomially bounded output arity. -/
theorem IsPolyTimeUniform.polynomiallyBounded_out {encOp : σ.Op ↪ List Bool} {out : ℕ → ℕ}
    {C : ∀ n, Circuit σ n (out n)} (h : IsPolyTimeUniform encOp C) :
    PolynomiallyBounded out :=
  h.polynomiallyBounded_encCode_length.mono_of_le fun n => out_le_length_encCode encOp (C n)

/-- Every log-space uniform circuit family has polynomially bounded gate count. -/
theorem IsLogSpaceUniform.polynomiallyBounded_size {encOp : σ.Op ↪ List Bool} {out : ℕ → ℕ}
    {C : ∀ n, Circuit σ n (out n)} (h : IsLogSpaceUniform encOp C) :
    PolynomiallyBounded fun n => (C n).size :=
  h.isPolyTimeUniform.polynomiallyBounded_size

/-- Every log-space uniform circuit family has polynomially bounded output arity. -/
theorem IsLogSpaceUniform.polynomiallyBounded_out {encOp : σ.Op ↪ List Bool} {out : ℕ → ℕ}
    {C : ∀ n, Circuit σ n (out n)} (h : IsLogSpaceUniform encOp C) :
    PolynomiallyBounded out :=
  h.isPolyTimeUniform.polynomiallyBounded_out

end Uniformity

/-! ### Uniform circuit language classes (`NC^k`, `NC`, `AC^k`, `AC`) -/

section UniformClasses

variable {σ : Signature}

/-- Languages decided by a polynomial-time uniform circuit family over `I` of depth `O(D n)`.
Polynomial gate size follows automatically from polynomial-time uniformity. -/
def PUniformDepthClass (encOp : σ.Op ↪ List Bool) (I : Interpretation σ Bool) (D : ℕ → ℕ) :
    Set (Language Bool) :=
  {L | ∃ (c : ℕ) (C : ∀ n, Circuit σ n 1), IsPolyTimeUniform encOp C ∧
    ∀ n, (C n).Computes I (single (L.slice n)) ∧ (C n).depth ≤ c * D n}

/-- Languages decided by a log-space uniform circuit family over `I` of depth `O(D n)`.
Polynomial gate size follows automatically from log-space uniformity. -/
def LUniformDepthClass (encOp : σ.Op ↪ List Bool) (I : Interpretation σ Bool) (D : ℕ → ℕ) :
    Set (Language Bool) :=
  {L | ∃ (c : ℕ) (C : ∀ n, Circuit σ n 1), IsLogSpaceUniform encOp C ∧
    ∀ n, (C n).Computes I (single (L.slice n)) ∧ (C n).depth ≤ c * D n}

/-- Log-space uniform depth classes are contained in polynomial-time uniform depth classes. -/
theorem LUniformDepthClass_subset_PUniformDepthClass (encOp : σ.Op ↪ List Bool)
    (I : Interpretation σ Bool) (D : ℕ → ℕ) :
    LUniformDepthClass encOp I D ⊆ PUniformDepthClass encOp I D := by
  rintro L ⟨c, C, hU, hC⟩
  exact ⟨c, C, hU.isPolyTimeUniform, hC⟩

/-- Forgetting polynomial-time uniformity embeds into the nonuniform depth class `DepthClass`. -/
theorem PUniformDepthClass_subset_DepthClass (encOp : σ.Op ↪ List Bool)
    (I : Interpretation σ Bool) (D : ℕ → ℕ) :
    PUniformDepthClass encOp I D ⊆ DepthClass I D := by
  rintro L ⟨c, C, hU, hC⟩
  exact ⟨c, fun n => (C n).size, hU.polynomiallyBounded_size,
    fun n => ⟨C n, (hC n).1, (hC n).2, le_rfl⟩⟩

/-- Monotonicity of `PUniformDepthClass` in the depth envelope. -/
theorem PUniformDepthClass_mono_depth (encOp : σ.Op ↪ List Bool) (I : Interpretation σ Bool)
    {D D' : ℕ → ℕ} (hD : ∀ n, D n ≤ D' n) :
    PUniformDepthClass encOp I D ⊆ PUniformDepthClass encOp I D' := by
  rintro L ⟨c, C, hU, hC⟩
  exact ⟨c, C, hU, fun n => ⟨(hC n).1, (hC n).2.trans (Nat.mul_le_mul_left c (hD n))⟩⟩

/-- Monotonicity of `LUniformDepthClass` in the depth envelope. -/
theorem LUniformDepthClass_mono_depth (encOp : σ.Op ↪ List Bool) (I : Interpretation σ Bool)
    {D D' : ℕ → ℕ} (hD : ∀ n, D n ≤ D' n) :
    LUniformDepthClass encOp I D ⊆ LUniformDepthClass encOp I D' := by
  rintro L ⟨c, C, hU, hC⟩
  exact ⟨c, C, hU, fun n => ⟨(hC n).1, (hC n).2.trans (Nat.mul_le_mul_left c (hD n))⟩⟩

/-- **Polynomial-time uniform `NC^k`**: languages decided by `P`-uniform fan-in-2 De Morgan circuits
of depth `O((⌊log₂ n⌋ + 1) ^ k)`. -/
def PUniformNC (k : ℕ) : Set (Language Bool) :=
  PUniformDepthClass Boolean.encOp Boolean.interpretation fun n => (Nat.log 2 n + 1) ^ k

/-- **Log-space uniform `NC^k`**: languages decided by `L`-uniform fan-in-2 De Morgan circuits of
depth `O((⌊log₂ n⌋ + 1) ^ k)`. -/
def LUniformNC (k : ℕ) : Set (Language Bool) :=
  LUniformDepthClass Boolean.encOp Boolean.interpretation fun n => (Nat.log 2 n + 1) ^ k

/-- **Polynomial-time uniform `NC`**: the union `⋃ k, PUniformNC k`. -/
def PUniformNCUnion : Set (Language Bool) :=
  ⋃ k, PUniformNC k

/-- **Log-space uniform `NC`**: the union `⋃ k, LUniformNC k`. -/
def LUniformNCUnion : Set (Language Bool) :=
  ⋃ k, LUniformNC k

/-- **Polynomial-time uniform `AC^k`**: languages decided by `P`-uniform unbounded fan-in Boolean
circuits of depth `O((⌊log₂ n⌋ + 1) ^ k)`. -/
def PUniformAC (k : ℕ) : Set (Language Bool) :=
  PUniformDepthClass Unbounded.encOp Unbounded.interpretation fun n => (Nat.log 2 n + 1) ^ k

/-- **Log-space uniform `AC^k`**: languages decided by `L`-uniform unbounded fan-in Boolean circuits
of depth `O((⌊log₂ n⌋ + 1) ^ k)`. -/
def LUniformAC (k : ℕ) : Set (Language Bool) :=
  LUniformDepthClass Unbounded.encOp Unbounded.interpretation fun n => (Nat.log 2 n + 1) ^ k

/-- **Polynomial-time uniform `AC`**: the union `⋃ k, PUniformAC k`. -/
def PUniformACUnion : Set (Language Bool) :=
  ⋃ k, PUniformAC k

/-- **Log-space uniform `AC`**: the union `⋃ k, LUniformAC k`. -/
def LUniformACUnion : Set (Language Bool) :=
  ⋃ k, LUniformAC k

/-- `L`-uniform `NC^k` is contained in `P`-uniform `NC^k`. -/
theorem LUniformNC_subset_PUniformNC (k : ℕ) : LUniformNC k ⊆ PUniformNC k :=
  LUniformDepthClass_subset_PUniformDepthClass _ _ _

/-- `P`-uniform `NC^k` is contained in nonuniform `NC^k`. -/
theorem PUniformNC_subset_NC (k : ℕ) : PUniformNC k ⊆ NC k :=
  PUniformDepthClass_subset_DepthClass _ _ _

/-- `L`-uniform `NC^k` is contained in nonuniform `NC^k`. -/
theorem LUniformNC_subset_NC (k : ℕ) : LUniformNC k ⊆ NC k :=
  (LUniformNC_subset_PUniformNC k).trans (PUniformNC_subset_NC k)

/-- `L`-uniform `AC^k` is contained in `P`-uniform `AC^k`. -/
theorem LUniformAC_subset_PUniformAC (k : ℕ) : LUniformAC k ⊆ PUniformAC k :=
  LUniformDepthClass_subset_PUniformDepthClass _ _ _

/-- `P`-uniform `AC^k` is contained in nonuniform `AC^k`. -/
theorem PUniformAC_subset_AC (k : ℕ) : PUniformAC k ⊆ AC k :=
  PUniformDepthClass_subset_DepthClass _ _ _

/-- `PUniformNC` is monotone in the depth exponent. -/
theorem PUniformNC_mono {j k : ℕ} (hjk : j ≤ k) : PUniformNC j ⊆ PUniformNC k :=
  PUniformDepthClass_mono_depth _ _ fun _ => Nat.pow_le_pow_right (by omega) hjk

/-- `LUniformNC` is monotone in the depth exponent. -/
theorem LUniformNC_mono {j k : ℕ} (hjk : j ≤ k) : LUniformNC j ⊆ LUniformNC k :=
  LUniformDepthClass_mono_depth _ _ fun _ => Nat.pow_le_pow_right (by omega) hjk

/-- `PUniformAC` is monotone in the depth exponent. -/
theorem PUniformAC_mono {j k : ℕ} (hjk : j ≤ k) : PUniformAC j ⊆ PUniformAC k :=
  PUniformDepthClass_mono_depth _ _ fun _ => Nat.pow_le_pow_right (by omega) hjk

/-- `LUniformAC` is monotone in the depth exponent. -/
theorem LUniformAC_mono {j k : ℕ} (hjk : j ≤ k) : LUniformAC j ⊆ LUniformAC k :=
  LUniformDepthClass_mono_depth _ _ fun _ => Nat.pow_le_pow_right (by omega) hjk

/-- **Polynomial-time uniform `NC^k ⊆ P`**: evaluating a polynomial-time uniform De Morgan circuit
family on an input bit string `x` runs in polynomial time. -/
theorem PUniformNC_subset_P (k : ℕ) : PUniformNC k ⊆ P encBits := by
  rintro L ⟨c, C, hU, hC⟩
  have hcode : ComputableInPolyTime (fun x : List Bool => (C x.length).code) encBits
      Boolean.encCode :=
    hU.comp ComputableInLogSpace.bitsLength.computableInPolyTime
  have hg : ComputableInPolyTime (fun x : List Bool => (C x.length).code.1) encBits
      (encList Boolean.encGate) := hcode.fst'
  have ho : ComputableInPolyTime (fun x : List Bool => (C x.length).code.2.getD 0 0) encBits
      encNat :=
    ComputableInPolyTime.listGetD_binary 0 hcode.snd' (ComputableInPolyTime.const 0)
  have heval : ComputableInPolyTime
      (fun x : List Bool => Boolean.evalOutput x (C x.length).code.1 ((C x.length).code.2.getD 0 0))
      encBits encBool :=
    Boolean.computableInPolyTime_evalOutput ComputableInPolyTime.id' hg ho
  refine ⟨_, heval, fun x => ?_⟩
  have hx : List.ofFn (BitString.ofList x.length x) = x := by
    rw [BitString.ofFn_ofList_eq_take]
    simp
  have h1 := (hC x.length).1 (BitString.ofList x.length x)
  have h2 := congrFun h1 0
  rw [Circuit.eval_eq_evalOutput, hx] at h2
  have hout : ((C x.length).outputs 0).toNat = (C x.length).code.2.getD 0 0 := by
    simp [Circuit.code, List.getD_eq_getElem?_getD]
  rw [hout] at h2
  rw [h2, single, Language.slice_eq_true_iff, hx]
  exact Iff.rfl

/-- **Log-space uniform `NC^k ⊆ P`**. -/
theorem LUniformNC_subset_P (k : ℕ) : LUniformNC k ⊆ P encBits :=
  (LUniformNC_subset_PUniformNC k).trans (PUniformNC_subset_P k)

/-- **Polynomial-time uniform `NC ⊆ P`**. -/
theorem PUniformNCUnion_subset_P : PUniformNCUnion ⊆ P encBits :=
  Set.iUnion_subset PUniformNC_subset_P

/-- **Log-space uniform `NC ⊆ P`**. -/
theorem LUniformNCUnion_subset_P : LUniformNCUnion ⊆ P encBits :=
  Set.iUnion_subset LUniformNC_subset_P

end UniformClasses

/-! ### Uniform multi-output function classes (`FNC^k`, `FNC`) and composition closure -/

section UniformFNC

/-- A circuit family `C : ∀ n, Circuit σ n (out n)` computes the length-regular bitstring function
`f : List Bool → List Bool` when `f (List.ofFn x) = List.ofFn ((C n).eval I x)` for every `n` and
`x : BitString n`. -/
def ComputesFamily {σ : Signature} (I : Interpretation σ Bool) {out : ℕ → ℕ}
    (C : ∀ n, Circuit σ n (out n)) (f : List Bool → List Bool) : Prop :=
  ∀ (n : ℕ) (x : BitString n), f (List.ofFn x) = List.ofFn ((C n).eval I x)

/-- If a circuit family computes `f`, then `(f x).length = out x.length` for every `x`. -/
theorem ComputesFamily.length_eq {σ : Signature} {I : Interpretation σ Bool} {out : ℕ → ℕ}
    {C : ∀ n, Circuit σ n (out n)} {f : List Bool → List Bool}
    (h : ComputesFamily I C f) (x : List Bool) : (f x).length = out x.length := by
  have hx : List.ofFn (BitString.ofList x.length x) = x := by
    rw [BitString.ofFn_ofList_eq_take]; simp
  have hf := h x.length (BitString.ofList x.length x)
  rw [hx] at hf
  rw [hf, List.length_ofFn]

/-- Evaluating a circuit family computing `f` on `BitString.ofList x.length x` reproduces `f x`. -/
theorem ComputesFamily.eval_ofList {σ : Signature} {I : Interpretation σ Bool} {out : ℕ → ℕ}
    {C : ∀ n, Circuit σ n (out n)} {f : List Bool → List Bool}
    (h : ComputesFamily I C f) (x : List Bool) :
    List.ofFn ((C x.length).eval I (BitString.ofList x.length x)) = f x := by
  have hx : List.ofFn (BitString.ofList x.length x) = x := by
    rw [BitString.ofFn_ofList_eq_take]; simp
  simpa [hx] using (h x.length (BitString.ofList x.length x)).symm

/-- **Polynomial-time uniform `FNC^k`**: total bitstring functions computed by a `P`-uniform
De Morgan circuit family of depth `O((⌊log₂ n⌋ + 1) ^ k)`. -/
def InPUniformFNC (k : ℕ) (f : List Bool → List Bool) : Prop :=
  ∃ (out : ℕ → ℕ) (c : ℕ) (C : ∀ n, Circuit Boolean.signature n (out n)),
    IsPolyTimeUniform Boolean.encOp C ∧
    ComputesFamily Boolean.interpretation C f ∧
    ∀ n, (C n).depth ≤ c * (Nat.log 2 n + 1) ^ k

/-- **Log-space uniform `FNC^k`**: total bitstring functions computed by an `L`-uniform De Morgan
circuit family of depth `O((⌊log₂ n⌋ + 1) ^ k)`. -/
def InLUniformFNC (k : ℕ) (f : List Bool → List Bool) : Prop :=
  ∃ (out : ℕ → ℕ) (c : ℕ) (C : ∀ n, Circuit Boolean.signature n (out n)),
    IsLogSpaceUniform Boolean.encOp C ∧
    ComputesFamily Boolean.interpretation C f ∧
    ∀ n, (C n).depth ≤ c * (Nat.log 2 n + 1) ^ k

/-- **Polynomial-time uniform `FNC`**: functions in `InPUniformFNC k` for some `k`. -/
def InPUniformFNCUnion (f : List Bool → List Bool) : Prop :=
  ∃ k, InPUniformFNC k f

/-- **Log-space uniform `FNC`**: functions in `InLUniformFNC k` for some `k`. -/
def InLUniformFNCUnion (f : List Bool → List Bool) : Prop :=
  ∃ k, InLUniformFNC k f

/-- `InLUniformFNC k` implies `InPUniformFNC k`. -/
theorem InLUniformFNC.isPUniform {k : ℕ} {f : List Bool → List Bool} (h : InLUniformFNC k f) :
    InPUniformFNC k f := by
  obtain ⟨out, c, C, hU, hf, hd⟩ := h
  exact ⟨out, c, C, hU.isPolyTimeUniform, hf, hd⟩

/-- Monotonicity of `InPUniformFNC` in the depth exponent. -/
theorem InPUniformFNC.mono {j k : ℕ} (hjk : j ≤ k) {f : List Bool → List Bool}
    (h : InPUniformFNC j f) : InPUniformFNC k f := by
  obtain ⟨out, c, C, hU, hf, hd⟩ := h
  exact ⟨out, c, C, hU, hf, fun n =>
    (hd n).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) hjk))⟩

/-- Monotonicity of `InLUniformFNC` in the depth exponent. -/
theorem InLUniformFNC.mono {j k : ℕ} (hjk : j ≤ k) {f : List Bool → List Bool}
    (h : InLUniformFNC j f) : InLUniformFNC k f := by
  obtain ⟨out, c, C, hU, hf, hd⟩ := h
  exact ⟨out, c, C, hU, hf, fun n =>
    (hd n).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) hjk))⟩

/-- A `P`-uniform `FNC^k` function is computable in polynomial time. -/
theorem InPUniformFNC.computableInPolyTime {k : ℕ} {f : List Bool → List Bool}
    (h : InPUniformFNC k f) : ComputableInPolyTime f encBits encBits := by
  obtain ⟨out, c, C, hU, hf, -⟩ := h
  have hcode : ComputableInPolyTime (fun x : List Bool => (C x.length).code) encBits
      Boolean.encCode :=
    hU.comp ComputableInLogSpace.bitsLength.computableInPolyTime
  have heval := Cslib.Complexity.computableInPolyTime_evalCircuitOutputs hcode
    ComputableInPolyTime.id'
  refine computableInPolyTime_congr_fun heval fun x => ?_
  have hx : List.ofFn (BitString.ofList x.length x) = x := by
    rw [BitString.ofFn_ofList_eq_take]; simp
  calc f x = List.ofFn ((C x.length).eval Boolean.interpretation (BitString.ofList x.length x)) :=
          (hf.eval_ofList x).symm
    _ = Cslib.Complexity.evalCircuitOutputs (C x.length).code
          (List.ofFn (BitString.ofList x.length x)) :=
          (Cslib.Complexity.evalCircuitOutputs_code (C x.length) _).symm
    _ = Cslib.Complexity.evalCircuitOutputs (C x.length).code x := by rw [hx]

/-- Every polynomially bounded function `m : ℕ → ℕ` satisfies
`Nat.log 2 (m n) + 1 ≤ E * (Nat.log 2 n + 1)` for a constant `E`. -/
theorem log_add_one_le_mul_of_polynomiallyBounded {m : ℕ → ℕ} (hm : PolynomiallyBounded m) :
    ∃ E, ∀ n, Nat.log 2 (m n) + 1 ≤ E * (Nat.log 2 n + 1) := by
  obtain ⟨e, he⟩ := (hm.add (.const 1)).exists_clog_le_mul_log
  refine ⟨e + 1, fun n => ?_⟩
  have hlog_le : Nat.log 2 (m n) ≤ Nat.clog 2 (m n + 1) :=
    (Nat.log_le_clog 2 (m n)).trans (Nat.clog_mono_right 2 (Nat.le_succ _))
  have h1 : 1 ≤ Nat.log 2 n + 1 := Nat.le_add_left _ _
  have h2 := he n
  calc Nat.log 2 (m n) + 1 ≤ Nat.clog 2 (m n + 1) + 1 := Nat.add_le_add_right hlog_le 1
    _ ≤ e * (Nat.log 2 n + 1) + 1 := Nat.add_le_add_right h2 1
    _ ≤ (e + 1) * (Nat.log 2 n + 1) := by nlinarith

/-- Computing `List.range n` with binary elements from `n` in unary is polynomial-time. -/
theorem computableInPolyTime_rangeNat :
    ComputableInPolyTime (fun n : ℕ => List.range n) encUnary (encList encNat) :=
  computableInPolyTime_congr_fun
    ((ComputableInPolyTime.map computableInPolyTime_unaryToNat).comp
      ComputableInLogSpace.range.computableInPolyTime)
    fun n => by simp

/-- The identity bitstring function lies in `P`-uniform `FNC^0`. -/
theorem InPUniformFNC.id : InPUniformFNC 0 _root_.id := by
  refine ⟨_root_.id, 0, fun n => Circuit.wiring Boolean.signature _root_.id, ?_, ?_, ?_⟩
  · exact computableInPolyTime_congr_fun
      (ComputableInPolyTime.prod (ComputableInPolyTime.const ([] : List (Boolean.Op × List ℕ)))
        computableInPolyTime_rangeNat)
      fun n => (Circuit.code_wiring_id (σ := Boolean.signature) (n := n))
  · intro n x
    simp [Circuit.eval_wiring]
  · intro n
    simp

/-- **Closure of uniform `FNC` under sequential composition**: if `f ∈ InPUniformFNC j` and
`g ∈ InPUniformFNC k`, then `g ∘ f ∈ InPUniformFNC (max j k)`. -/
theorem InPUniformFNC.comp {j k : ℕ} {f g : List Bool → List Bool}
    (hg : InPUniformFNC k g) (hf : InPUniformFNC j f) :
    InPUniformFNC (max j k) (g ∘ f) := by
  obtain ⟨outF, cF, CF, hUF, hcompF, hdF⟩ := hf
  obtain ⟨outG, cG, CG, hUG, hcompG, hdG⟩ := hg
  let out (n : ℕ) : ℕ := outG (outF n)
  let C (n : ℕ) : Circuit Boolean.signature n (out n) := (CG (outF n)).comp (CF n)
  have houtF_eq : ∀ n, outF n = (CF n).code.2.length := fun n => by simp [Circuit.code]
  have houtF_poly : ComputableInPolyTime outF encUnary encUnary :=
    computableInPolyTime_congr_fun
      ((ComputableInPolyTime.length_list encNat).comp hUF.snd')
      houtF_eq
  have hCG_poly : ComputableInPolyTime (fun n => (CG (outF n)).code) encUnary Boolean.encCode :=
    hUG.comp houtF_poly
  have hU : IsPolyTimeUniform Boolean.encOp C :=
    computableInPolyTime_congr_fun
      (Boolean.computableInPolyTime_compCode computableInPolyTime_unaryToNat hCG_poly hUF)
      fun n => (Boolean.compCode_code (CG (outF n)) (CF n)).symm
  have hcomp : ComputesFamily Boolean.interpretation C (g ∘ f) := by
    intro n x
    simp only [Function.comp_apply, C, Circuit.eval_comp, hcompF n x, hcompG (outF n)]
  obtain ⟨E, hE⟩ := log_add_one_le_mul_of_polynomiallyBounded hUF.polynomiallyBounded_out
  refine ⟨out, cG * E ^ k + cF, C, hU, hcomp, fun n => ?_⟩
  have h1 : (C n).depth ≤ (CG (outF n)).depth + (CF n).depth := Circuit.depth_comp_le _ _
  have h2 : (CG (outF n)).depth ≤ cG * E ^ k * (Nat.log 2 n + 1) ^ max j k := by
    calc (CG (outF n)).depth ≤ cG * (Nat.log 2 (outF n) + 1) ^ k := hdG (outF n)
      _ ≤ cG * (E * (Nat.log 2 n + 1)) ^ k :=
            Nat.mul_le_mul_left cG (Nat.pow_le_pow_left (hE n) k)
      _ = cG * E ^ k * (Nat.log 2 n + 1) ^ k := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ cG * E ^ k * (Nat.log 2 n + 1) ^ max j k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right j k))
  have h3 : (CF n).depth ≤ cF * (Nat.log 2 n + 1) ^ max j k :=
    (hdF n).trans (Nat.mul_le_mul_left cF (Nat.pow_le_pow_right (by omega) (le_max_left j k)))
  calc (C n).depth ≤ (CG (outF n)).depth + (CF n).depth := h1
    _ ≤ cG * E ^ k * (Nat.log 2 n + 1) ^ max j k + cF * (Nat.log 2 n + 1) ^ max j k :=
          Nat.add_le_add h2 h3
    _ = (cG * E ^ k + cF) * (Nat.log 2 n + 1) ^ max j k := (Nat.add_mul _ _ _).symm

/-- **Closure of uniform `FNC` under sequential composition**. -/
theorem InPUniformFNCUnion.comp {f g : List Bool → List Bool}
    (hg : InPUniformFNCUnion g) (hf : InPUniformFNCUnion f) :
    InPUniformFNCUnion (g ∘ f) := by
  obtain ⟨k, hk⟩ := hg
  obtain ⟨j, hj⟩ := hf
  exact ⟨max j k, hk.comp hj⟩

/-- **Closure of uniform `FNC^k` under parallel output concatenation**: if `f ∈ InPUniformFNC j`
and `g ∈ InPUniformFNC k`, then `fun x => f x ++ g x` lies in `InPUniformFNC (max j k)`. -/
theorem InPUniformFNC.append {j k : ℕ} {f g : List Bool → List Bool}
    (hf : InPUniformFNC j f) (hg : InPUniformFNC k g) :
    InPUniformFNC (max j k) (fun x => f x ++ g x) := by
  obtain ⟨outF, cF, CF, hUF, hcompF, hdF⟩ := hf
  obtain ⟨outG, cG, CG, hUG, hcompG, hdG⟩ := hg
  let C (n : ℕ) : Circuit Boolean.signature n (outF n + outG n) := (CF n).append (CG n)
  have hU : IsPolyTimeUniform Boolean.encOp C :=
    computableInPolyTime_congr_fun
      (Boolean.computableInPolyTime_appendCode computableInPolyTime_unaryToNat hUF hUG)
      fun n => (Boolean.appendCode_code (CF n) (CG n)).symm
  have hcomp : ComputesFamily Boolean.interpretation C (fun x => f x ++ g x) := by
    intro n x
    dsimp only [C]
    rw [Circuit.eval_append, List.ofFn_fin_append, hcompF n x, hcompG n x]
  refine ⟨fun n => outF n + outG n, max cF cG, C, hU, hcomp, fun n => ?_⟩
  refine (Circuit.depth_append_le (CF n) (CG n)).trans ?_
  exact max_le
    ((hdF n).trans (Nat.mul_le_mul (le_max_left cF cG)
      (Nat.pow_le_pow_right (by omega) (le_max_left j k))))
    ((hdG n).trans (Nat.mul_le_mul (le_max_right cF cG)
      (Nat.pow_le_pow_right (by omega) (le_max_right j k))))

/-- **Closure of uniform `NC` under `FNC` preimages**: if `L ∈ PUniformNC k` and
`f ∈ InPUniformFNC j`, then `f ⁻¹' L ∈ PUniformNC (max j k)`. -/
theorem PUniformNC.preimage_FNC {j k : ℕ} {L : Language Bool} {f : List Bool → List Bool}
    (hL : L ∈ PUniformNC k) (hf : InPUniformFNC j f) :
    (f ⁻¹' L : Language Bool) ∈ PUniformNC (max j k) := by
  obtain ⟨cL, CL, hUL, hCL⟩ := hL
  obtain ⟨outF, cF, CF, hUF, hcompF, hdF⟩ := hf
  let C (n : ℕ) : Circuit Boolean.signature n 1 := (CL (outF n)).comp (CF n)
  have houtF_poly : ComputableInPolyTime outF encUnary encUnary :=
    computableInPolyTime_congr_fun
      ((ComputableInPolyTime.length_list encNat).comp hUF.snd')
      fun n => by simp [Circuit.code]
  have hU : IsPolyTimeUniform Boolean.encOp C :=
    computableInPolyTime_congr_fun
      (Boolean.computableInPolyTime_compCode computableInPolyTime_unaryToNat
        (hUL.comp houtF_poly) hUF)
      fun n => (Boolean.compCode_code (CL (outF n)) (CF n)).symm
  obtain ⟨E, hE⟩ := log_add_one_le_mul_of_polynomiallyBounded hUF.polynomiallyBounded_out
  refine ⟨cL * E ^ k + cF, C, hU, fun n => ⟨?_, ?_⟩⟩
  · intro x
    funext o
    have h1 := congrFun ((hCL (outF n)).1 ((CF n).eval Boolean.interpretation x)) o
    rw [Circuit.eval_comp, h1]
    apply Bool.eq_iff_iff.mpr
    simp only [single, Language.slice, decide_eq_true_eq]
    rw [← hcompF n x]
    rfl
  · have h1 : (C n).depth ≤ (CL (outF n)).depth + (CF n).depth := Circuit.depth_comp_le _ _
    have h2 : (CL (outF n)).depth ≤ cL * E ^ k * (Nat.log 2 n + 1) ^ max j k := by
      calc (CL (outF n)).depth ≤ cL * (Nat.log 2 (outF n) + 1) ^ k := (hCL (outF n)).2
        _ ≤ cL * (E * (Nat.log 2 n + 1)) ^ k :=
              Nat.mul_le_mul_left cL (Nat.pow_le_pow_left (hE n) k)
        _ = cL * E ^ k * (Nat.log 2 n + 1) ^ k := by rw [Nat.mul_pow, Nat.mul_assoc]
        _ ≤ cL * E ^ k * (Nat.log 2 n + 1) ^ max j k :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right j k))
    have h3 : (CF n).depth ≤ cF * (Nat.log 2 n + 1) ^ max j k :=
      (hdF n).trans (Nat.mul_le_mul_left cF (Nat.pow_le_pow_right (by omega) (le_max_left j k)))
    calc (C n).depth ≤ (CL (outF n)).depth + (CF n).depth := h1
      _ ≤ cL * E ^ k * (Nat.log 2 n + 1) ^ max j k + cF * (Nat.log 2 n + 1) ^ max j k :=
            Nat.add_le_add h2 h3
      _ = (cL * E ^ k + cF) * (Nat.log 2 n + 1) ^ max j k := (Nat.add_mul _ _ _).symm

/-! ### Uniform 2-to-1 multiplexer and branching closure -/

/-- Single-bit 2-to-1 multiplexer formula on inputs `(c, u, v)`: `(c ∧ u) ∨ (¬c ∧ v)`. -/
def muxBitFormula : Formula Boolean.signature 3 :=
  Formula.or (Formula.and (Formula.input 0) (Formula.input 1))
    (Formula.and (Formula.not (Formula.input 0)) (Formula.input 2))

/-- `muxBitFormula` computes `if c then u else v`. -/
@[simp] theorem eval_muxBitFormula (x : BitString 3) :
    muxBitFormula.eval Boolean.interpretation x = if x 0 then x 1 else x 2 := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [muxBitFormula, h0, h1, h2]

/-- Single-bit multiplexer circuit reading `(c, u_i, v_i)` from a `1 + m + m`-bit input. -/
def muxBitAt (m : ℕ) (i : Fin m) : Circuit Boolean.signature (1 + m + m) 1 :=
  muxBitFormula.toCircuit.comp
    (Circuit.wiring Boolean.signature ![
      ⟨0, by omega⟩,
      ⟨1 + i.val, by omega⟩,
      ⟨1 + m + i.val, by omega⟩])

/-- Evaluating `muxBitAt m i` selects bit `i` from the first or second `m`-bit block according to
the leading selector bit. -/
@[simp] theorem eval_muxBitAt (m : ℕ) (i : Fin m) (x : BitString (1 + m + m)) (o : Fin 1) :
    (muxBitAt m i).eval Boolean.interpretation x o =
      if x ⟨0, by omega⟩ then x ⟨1 + i.val, by omega⟩ else x ⟨1 + m + i.val, by omega⟩ := by
  rw [muxBitAt, Circuit.eval_comp, Formula.eval_toCircuit, eval_muxBitFormula]
  simp only [Circuit.eval_wiring, Function.comp_apply]
  rfl

/-- `muxBitAt m i` has depth at most `3`. -/
theorem depth_muxBitAt_le (m : ℕ) (i : Fin m) : (muxBitAt m i).depth ≤ 3 := by
  have hmux : muxBitFormula.toCircuit.depth ≤ 3 := by decide
  calc (muxBitAt m i).depth
      ≤ muxBitFormula.toCircuit.depth +
          (Circuit.wiring Boolean.signature
            ![⟨0, by omega⟩, ⟨1 + i.val, by omega⟩, ⟨1 + m + i.val, by omega⟩]).depth :=
        Circuit.depth_comp_le _ _
    _ ≤ 3 + 0 := Nat.add_le_add hmux (by simp)
    _ = 3 := Nat.add_zero 3

/-- Parallel `m`-bit 2-to-1 multiplexer circuit on `1 + m + m` inputs:
bit `0` selects between bits `[1 .. m]` and bits `[1 + m .. 2m]`. -/
def muxCircuit (m : ℕ) : Circuit Boolean.signature (1 + m + m) m :=
  Circuit.pi (muxBitAt m)

/-- Evaluating `muxCircuit m` selects between the two `m`-bit halves according to bit `0`. -/
theorem eval_muxCircuit (m : ℕ) (x : BitString (1 + m + m)) (i : Fin m) :
    (muxCircuit m).eval Boolean.interpretation x i =
      if x ⟨0, by omega⟩ then x ⟨1 + i.val, by omega⟩ else x ⟨1 + m + i.val, by omega⟩ := by
  simp [muxCircuit]

/-- `muxCircuit m` has depth at most `3`. -/
theorem depth_muxCircuit_le (m : ℕ) : (muxCircuit m).depth ≤ 3 :=
  Circuit.depth_pi_le (muxBitAt m) (depth_muxBitAt_le m)

/-- Raw code of `muxBitAt m i` via `Boolean.compCode`. -/
private theorem code_muxBitAt (m : ℕ) (i : Fin m) :
    (muxBitAt m i).code =
      Boolean.compCode (1 + m + m) muxBitFormula.toCircuit.code
        ([], [0, 1 + i.val, 1 + m + i.val]) := by
  rw [muxBitAt, ← Boolean.compCode_code]
  rfl

/-- Generating the code of `muxCircuit m` from `m` in unary is computable in polynomial time. -/
theorem computableInPolyTime_code_muxCircuit :
    ComputableInPolyTime (fun m => (muxCircuit m).code) encUnary Boolean.encCode := by
  have hbit : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        Boolean.compCode (1 + p.1 + p.1) muxBitFormula.toCircuit.code
          ([], [0, 1 + p.2, 1 + p.1 + p.2]))
      (encPair encUnary encUnary) Boolean.encCode := by
    have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encNat :=
      computableInPolyTime_unaryToNat.comp (ComputableInPolyTime.fst encUnary encUnary)
    have hi : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encNat :=
      computableInPolyTime_unaryToNat.comp (ComputableInPolyTime.snd encUnary encUnary)
    have h0 : ComputableInPolyTime (fun _ : ℕ × ℕ => (0 : ℕ))
        (encPair encUnary encUnary) encNat := ComputableInPolyTime.const 0
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => 1 + p.2)
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1) hi
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => 1 + p.1 + p.2)
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1) hm) hi
    have hn : ComputableInPolyTime (fun p : ℕ × ℕ => 1 + p.1 + p.1)
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1) hm) hm
    have hwiring : ComputableInPolyTime
        (fun p : ℕ × ℕ => (([] : List (Boolean.Op × List ℕ)), [0, 1 + p.2, 1 + p.1 + p.2]))
        (encPair encUnary encUnary) Boolean.encCode :=
      ComputableInPolyTime.prod (ComputableInPolyTime.const [])
        ((ComputableInPolyTime.cons encNat).comp
          (ComputableInPolyTime.prod h0
            ((ComputableInPolyTime.cons encNat).comp
              (ComputableInPolyTime.prod h1
                ((ComputableInPolyTime.cons encNat).comp
                  (ComputableInPolyTime.prod h2 (ComputableInPolyTime.const [])))))))
    exact Boolean.computableInPolyTime_compCode hn
      (ComputableInPolyTime.const muxBitFormula.toCircuit.code) hwiring
  have hlist : ComputableInPolyTime
      (fun m => (List.range m).map fun i =>
        Boolean.compCode (1 + m + m) muxBitFormula.toCircuit.code ([], [0, 1 + i, 1 + m + i]))
      encUnary (encList Boolean.encCode) :=
    ComputableInPolyTime.mapWith hbit ComputableInPolyTime.id'
      ComputableInLogSpace.range.computableInPolyTime
  have hinputs : ComputableInPolyTime (fun m : ℕ => 1 + m + m) encUnary encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1)
        computableInPolyTime_unaryToNat)
      computableInPolyTime_unaryToNat
  refine computableInPolyTime_congr_fun
    (Boolean.computableInPolyTime_appendCodes hinputs hlist) fun m => ?_
  rw [muxCircuit, ← Boolean.appendCodes_code]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, code_muxBitAt]

/-- Cast the output arity of a circuit along an equality `m₁ = m₂`. -/
def castCircuitOutputs {σ : Signature} {n m₁ m₂ : ℕ} (h : m₁ = m₂) (c : Circuit σ n m₁) :
    Circuit σ n m₂ :=
  ⟨c.program, fun i => c.outputs (Fin.cast h.symm i)⟩

@[simp] theorem code_castCircuitOutputs {σ : Signature} {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (c : Circuit σ n m₁) : (castCircuitOutputs h c).code = c.code := by
  subst h
  rfl

@[simp] theorem depth_castCircuitOutputs {σ : Signature} {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (c : Circuit σ n m₁) : (castCircuitOutputs h c).depth = c.depth := by
  subst h
  rfl

@[simp] theorem eval_castCircuitOutputs {σ : Signature} {U : Type*} (I : Interpretation σ U)
    {n m₁ m₂ : ℕ} (h : m₁ = m₂) (c : Circuit σ n m₁) (x : Fin n → U) (i : Fin m₂) :
    (castCircuitOutputs h c).eval I x i = c.eval I x (Fin.cast h.symm i) := rfl

/-- **Closure of uniform `FNC` under branching**: given a Boolean selector `cond` whose language
lies in `PUniformNC j` and two functions `f, g` in `InPUniformFNC k` with identical output length
at every input length, the conditional function `fun x => if cond x then f x else g x` lies in
`InPUniformFNC (max j k)`. -/
theorem InPUniformFNC.ite {j k : ℕ} {cond : List Bool → Bool} {f g : List Bool → List Bool}
    (hcond : ({x | cond x = true} : Language Bool) ∈ PUniformNC j)
    (hf : InPUniformFNC k f) (hg : InPUniformFNC k g)
    (hlen : ∀ x, (f x).length = (g x).length) :
    InPUniformFNC (max j k) (fun x => if cond x then f x else g x) := by
  obtain ⟨cS, CS, hUS, hCS⟩ := hcond
  obtain ⟨outF, cF, CF, hUF, hcompF, hdF⟩ := hf
  obtain ⟨outG, cG, CG, hUG, hcompG, hdG⟩ := hg
  have hout : ∀ n, outG n = outF n := fun n => by
    have h1 := hcompF.length_eq (List.replicate n false)
    have h2 := hcompG.length_eq (List.replicate n false)
    have h3 := hlen (List.replicate n false)
    simp only [List.length_replicate] at h1 h2
    omega
  let CG' (n : ℕ) : Circuit Boolean.signature n (outF n) := castCircuitOutputs (hout n) (CG n)
  let packed (n : ℕ) : Circuit Boolean.signature n (1 + outF n + outF n) :=
    ((CS n).append (CF n)).append (CG' n)
  let C (n : ℕ) : Circuit Boolean.signature n (outF n) := (muxCircuit (outF n)).comp (packed n)
  have houtF_poly : ComputableInPolyTime outF encUnary encUnary :=
    computableInPolyTime_congr_fun
      ((ComputableInPolyTime.length_list encNat).comp hUF.snd')
      fun n => by simp [Circuit.code]
  have hUG' : IsPolyTimeUniform Boolean.encOp CG' :=
    computableInPolyTime_congr_fun hUG fun n => code_castCircuitOutputs (hout n) (CG n)
  have hUpacked : IsPolyTimeUniform Boolean.encOp packed :=
    computableInPolyTime_congr_fun
      (Boolean.computableInPolyTime_appendCode computableInPolyTime_unaryToNat
        (computableInPolyTime_congr_fun
          (Boolean.computableInPolyTime_appendCode computableInPolyTime_unaryToNat hUS hUF)
          fun n => (Boolean.appendCode_code (CS n) (CF n)).symm)
        hUG')
      fun n => (Boolean.appendCode_code ((CS n).append (CF n)) (CG' n)).symm
  have hU : IsPolyTimeUniform Boolean.encOp C :=
    computableInPolyTime_congr_fun
      (Boolean.computableInPolyTime_compCode computableInPolyTime_unaryToNat
        (computableInPolyTime_code_muxCircuit.comp houtF_poly) hUpacked)
      fun n => (Boolean.compCode_code (muxCircuit (outF n)) (packed n)).symm
  have hcomp : ComputesFamily Boolean.interpretation C (fun x => if cond x then f x else g x) := by
    intro n x
    have hSval : (CS n).eval Boolean.interpretation x 0 = cond (List.ofFn x) := by
      have h1 := congrFun ((hCS n).1 x) 0
      rw [h1]
      apply Bool.eq_iff_iff.mpr
      simp only [single, Language.slice, decide_eq_true_eq]
      rfl
    have heval : (C n).eval Boolean.interpretation x =
        if cond (List.ofFn x) then (CF n).eval Boolean.interpretation x
        else fun i => (CG n).eval Boolean.interpretation x (Fin.cast (hout n).symm i) := by
      funext i
      dsimp only [C]
      rw [Circuit.eval_comp, eval_muxCircuit]
      have h0 : (packed n).eval Boolean.interpretation x ⟨0, by omega⟩ =
          (CS n).eval Boolean.interpretation x 0 := by
        rw [show (⟨0, by omega⟩ : Fin (1 + outF n + outF n)) =
            Fin.castAdd (outF n) (Fin.castAdd (outF n) (0 : Fin 1)) from Fin.ext rfl]
        simp [packed, Circuit.eval_append, Fin.append_left]
      have h1 : (packed n).eval Boolean.interpretation x ⟨1 + i.val, by omega⟩ =
          (CF n).eval Boolean.interpretation x i := by
        rw [show (⟨1 + i.val, by omega⟩ : Fin (1 + outF n + outF n)) =
            Fin.castAdd (outF n) (Fin.natAdd 1 i) from Fin.ext rfl]
        simp [packed, Circuit.eval_append, Fin.append_left, Fin.append_right]
      have h2 : (packed n).eval Boolean.interpretation x ⟨1 + outF n + i.val, by omega⟩ =
          (CG' n).eval Boolean.interpretation x i := by
        rw [show (⟨1 + outF n + i.val, by omega⟩ : Fin (1 + outF n + outF n)) =
            Fin.natAdd (1 + outF n) i from Fin.ext rfl]
        simp [packed, Circuit.eval_append, Fin.append_right]
      rw [h0, h1, h2, hSval, eval_castCircuitOutputs]
      split_ifs <;> rfl
    dsimp only
    rw [heval]
    cases hcx : cond (List.ofFn x)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlist : List.ofFn (fun i : Fin (outF n) =>
          (CG n).eval Boolean.interpretation x (Fin.cast (hout n).symm i)) =
          List.ofFn ((CG n).eval Boolean.interpretation x) := by
        refine List.ext_getElem (by simp [hout n]) fun i hi₁ hi₂ => ?_
        simp
      rw [hlist, ← hcompG n x]
    · simp only [↓reduceIte]
      exact hcompF n x
  refine ⟨outF, 3 + max cS (max cF cG), C, hU, hcomp, fun n => ?_⟩
  have hdp : (packed n).depth ≤ max cS (max cF cG) * (Nat.log 2 n + 1) ^ max j k := by
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
      · exact (hCS n).2.trans (Nat.mul_le_mul (le_max_left _ _)
          (Nat.pow_le_pow_right (by omega) (le_max_left j k)))
      · exact (hdF n).trans (Nat.mul_le_mul ((le_max_left cF cG).trans (le_max_right _ _))
          (Nat.pow_le_pow_right (by omega) (le_max_right j k)))
    · rw [depth_castCircuitOutputs]
      exact (hdG n).trans (Nat.mul_le_mul ((le_max_right cF cG).trans (le_max_right _ _))
        (Nat.pow_le_pow_right (by omega) (le_max_right j k)))
  have h1le : 1 ≤ (Nat.log 2 n + 1) ^ max j k := Nat.one_le_pow _ _ (by omega)
  calc (C n).depth ≤ (muxCircuit (outF n)).depth + (packed n).depth := Circuit.depth_comp_le _ _
    _ ≤ 3 + max cS (max cF cG) * (Nat.log 2 n + 1) ^ max j k :=
          Nat.add_le_add (depth_muxCircuit_le _) hdp
    _ ≤ 3 * (Nat.log 2 n + 1) ^ max j k + max cS (max cF cG) * (Nat.log 2 n + 1) ^ max j k :=
          Nat.add_le_add_right (by nlinarith) _
    _ = (3 + max cS (max cF cG)) * (Nat.log 2 n + 1) ^ max j k := (Nat.add_mul _ _ _).symm

/-! ### Boolean closure of `PUniformNC` and `LUniformNC` -/

/-- The constant language `⊥` lies in `LUniformNC k` for every `k`. -/
theorem LUniformNC.bot_mem (k : ℕ) : (⊥ : Language Bool) ∈ LUniformNC k := by
  refine ⟨1, fun n => Circuit.oneGate (.const false) Fin.elim0, ?_, fun n => ⟨?_, ?_⟩⟩
  · have hcode : ComputableInLogSpace
        (fun n : ℕ => ([(Boolean.Op.const false, ([] : List ℕ))], [n])) encUnary Boolean.encCode :=
      ComputableInLogSpace.pair
        (ComputableInLogSpace.const [(Boolean.Op.const false, ([] : List ℕ))])
        (ComputableInLogSpace.listSingleton.comp
          (ComputableInLogSpace.unaryToBinary ComputableInLogSpace.id))
    exact ComputableInLogSpace.congr_fun hcode fun n => by simp [Circuit.code_oneGate]
  · intro x; funext o; simp [single, Boolean.interpretation]
  · have h1 : (Circuit.oneGate (σ := Boolean.signature) (n := n) (.const false) Fin.elim0).depth ≤
        1 := by simp
    exact h1.trans (by simpa using Nat.one_le_pow k (Nat.log 2 n + 1) (by omega))

/-- The full language `⊤` lies in `LUniformNC k` for every `k`. -/
theorem LUniformNC.top_mem (k : ℕ) : (⊤ : Language Bool) ∈ LUniformNC k := by
  refine ⟨1, fun n => Circuit.oneGate (.const true) Fin.elim0, ?_, fun n => ⟨?_, ?_⟩⟩
  · have hcode : ComputableInLogSpace
        (fun n : ℕ => ([(Boolean.Op.const true, ([] : List ℕ))], [n])) encUnary Boolean.encCode :=
      ComputableInLogSpace.pair
        (ComputableInLogSpace.const [(Boolean.Op.const true, ([] : List ℕ))])
        (ComputableInLogSpace.listSingleton.comp
          (ComputableInLogSpace.unaryToBinary ComputableInLogSpace.id))
    exact ComputableInLogSpace.congr_fun hcode fun n => by simp [Circuit.code_oneGate]
  · intro x; funext o; simp [single, Boolean.interpretation]
  · have h1 : (Circuit.oneGate (σ := Boolean.signature) (n := n) (.const true) Fin.elim0).depth ≤
        1 := by simp
    exact h1.trans (by simpa using Nat.one_le_pow k (Nat.log 2 n + 1) (by omega))

/-- `PUniformNC k` is closed under complement. -/
theorem PUniformNC.compl {k : ℕ} {L : Language Bool} (hL : L ∈ PUniformNC k) :
    Lᶜ ∈ PUniformNC k := by
  obtain ⟨c, C, hU, hC⟩ := hL
  let notC : Circuit Boolean.signature 1 1 := Circuit.oneGate .not (fun _ => 0)
  let C' (n : ℕ) : Circuit Boolean.signature n 1 := notC.comp (C n)
  have hU' : IsPolyTimeUniform Boolean.encOp C' :=
    computableInPolyTime_congr_fun
      (Boolean.computableInPolyTime_compCode computableInPolyTime_unaryToNat
        (ComputableInPolyTime.const notC.code) hU)
      fun n => (Boolean.compCode_code notC (C n)).symm
  refine ⟨c + 1, C', hU', fun n => ⟨?_, ?_⟩⟩
  · intro x; funext o
    have h1 := congrFun ((hC n).1 x) 0
    simp only [C', notC, Circuit.eval_comp, Circuit.eval_oneGate, Boolean.interpretation, h1,
      single, Language.slice_compl]
  · have hd : notC.depth ≤ 1 := by simp [notC]
    have h1le : 1 ≤ (Nat.log 2 n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    calc (C' n).depth ≤ notC.depth + (C n).depth := Circuit.depth_comp_le _ _
      _ ≤ 1 + c * (Nat.log 2 n + 1) ^ k := Nat.add_le_add hd (hC n).2
      _ ≤ (c + 1) * (Nat.log 2 n + 1) ^ k := by nlinarith

/-- `PUniformNC k` is closed under intersection. -/
theorem PUniformNC.inf {k : ℕ} {L M : Language Bool} (hL : L ∈ PUniformNC k)
    (hM : M ∈ PUniformNC k) : L ⊓ M ∈ PUniformNC k := by
  obtain ⟨cL, CL, hUL, hCL⟩ := hL
  obtain ⟨cM, CM, hUM, hCM⟩ := hM
  let andC : Circuit Boolean.signature 2 1 := Circuit.oneGate .and (fun i => i)
  let C (n : ℕ) : Circuit Boolean.signature n 1 := andC.comp ((CL n).append (CM n))
  have hU : IsPolyTimeUniform Boolean.encOp C :=
    computableInPolyTime_congr_fun
      (Boolean.computableInPolyTime_compCode computableInPolyTime_unaryToNat
        (ComputableInPolyTime.const andC.code)
        (computableInPolyTime_congr_fun
          (Boolean.computableInPolyTime_appendCode computableInPolyTime_unaryToNat hUL hUM)
          fun n => (Boolean.appendCode_code (CL n) (CM n)).symm))
      fun n => (Boolean.compCode_code andC ((CL n).append (CM n))).symm
  refine ⟨max cL cM + 1, C, hU, fun n => ⟨?_, ?_⟩⟩
  · intro x; funext o
    have h1 := congrFun ((hCL n).1 x) 0
    have h2 := congrFun ((hCM n).1 x) 0
    simp only [C, andC, Circuit.eval_comp, Circuit.eval_oneGate, Boolean.interpretation,
      Circuit.eval_append]
    have hl : Fin.append ((CL n).eval Boolean.interpretation x)
        ((CM n).eval Boolean.interpretation x) (0 : Fin 2) = L.slice n x := by
      simp [Fin.append, Fin.addCases, h1, single]
    have hr : Fin.append ((CL n).eval Boolean.interpretation x)
        ((CM n).eval Boolean.interpretation x) (1 : Fin 2) = M.slice n x := by
      simp [Fin.append, Fin.addCases, h2, single]
    rw [hl, hr]
    simp [single]
  · have hd : andC.depth ≤ 1 := by simp [andC]
    have h1le : 1 ≤ (Nat.log 2 n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    have ha : ((CL n).append (CM n)).depth ≤ max cL cM * (Nat.log 2 n + 1) ^ k :=
      (Circuit.depth_append_le _ _).trans (max_le
        ((hCL n).2.trans (Nat.mul_le_mul_right _ (le_max_left cL cM)))
        ((hCM n).2.trans (Nat.mul_le_mul_right _ (le_max_right cL cM))))
    calc (C n).depth ≤ andC.depth + ((CL n).append (CM n)).depth := Circuit.depth_comp_le _ _
      _ ≤ 1 + max cL cM * (Nat.log 2 n + 1) ^ k := Nat.add_le_add hd ha
      _ ≤ (max cL cM + 1) * (Nat.log 2 n + 1) ^ k := by nlinarith

/-- `PUniformNC k` is closed under union. -/
theorem PUniformNC.sup {k : ℕ} {L M : Language Bool} (hL : L ∈ PUniformNC k)
    (hM : M ∈ PUniformNC k) : L ⊔ M ∈ PUniformNC k := by
  have h : (Lᶜ ⊓ Mᶜ)ᶜ = L ⊔ M := by simp
  rw [← h]
  exact PUniformNC.compl (PUniformNC.inf (PUniformNC.compl hL) (PUniformNC.compl hM))

end UniformFNC

/-! ### Uniform bounded fan-in simulation (`NC^k ⊆ AC^k`, `AC^k ⊆ NC^(k+1)`, `NC = AC`) -/

section BoundedFanInSimulation

/-- Translating a De Morgan operation to its unbounded-fan-in counterpart is computable in
polynomial time. -/
theorem computableInPolyTime_deMorganToUnbounded :
    ComputableInPolyTime (fun op : Boolean.Op => Unbounded.deMorganToUnbounded op)
      Boolean.encOp Unbounded.encOp :=
  ComputableInPolyTime.of_finite _

/-- **Uniform `NC^k ⊆ AC^k` (polynomial-time uniformity)**: translating each De Morgan gate to the
corresponding unbounded-fan-in gate preserves polynomial-time uniformity, size, and depth. -/
theorem PUniformNC_subset_PUniformAC (k : ℕ) : PUniformNC k ⊆ PUniformAC k := by
  rintro L ⟨c, C, hU, hC⟩
  let C' (n : ℕ) : Circuit Unbounded.signature n 1 := (C n).mapOp Unbounded.deMorganToUnbounded
  have hgate : ComputableInPolyTime
      (fun g : Boolean.Op × List ℕ => (Unbounded.deMorganToUnbounded g.1, g.2))
      Boolean.encGate (Circuit.encGate Unbounded.encOp) :=
    ComputableInPolyTime.pair
      (computableInPolyTime_deMorganToUnbounded.comp
        (ComputableInPolyTime.fst Boolean.encOp (encList encNat)))
      (ComputableInPolyTime.snd Boolean.encOp (encList encNat))
  have hgates : ComputableInPolyTime
      (fun n => (C n).code.1.map fun g => (Unbounded.deMorganToUnbounded g.1, g.2))
      encUnary (encList (Circuit.encGate Unbounded.encOp)) :=
    (ComputableInPolyTime.map hgate).comp hU.fst'
  have hU' : IsPolyTimeUniform Unbounded.encOp C' :=
    computableInPolyTime_congr_fun
      (ComputableInPolyTime.pair hgates hU.snd')
      fun n => Circuit.code_mapOp Unbounded.deMorganToUnbounded (C n)
  refine ⟨c, C', hU', fun n => ⟨(hC n).1.mapOp, ?_⟩⟩
  simpa [C'] using (hC n).2

/-- Run a finite-state streaming machine with arbitrary finite per-step emission words. -/
private def finiteStreamRun {Q : Type*} (step : Q → Bool → Q × List Bool)
    (final : Q → List Bool) : Q → List Bool → List Bool
  | q, [] => final q
  | q, b :: bs => (step q b).2 ++ finiteStreamRun step final (step q b).1 bs

/-- Any deterministic finite-state streaming machine with arbitrary finite per-step emission words
is computable in logarithmic space (via `Turing.QueryMachine.computableInLogSpace`). -/
private theorem computableInLogSpace_of_finiteStream {α β Q : Type} [Finite Q]
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (q₀ : Q) (step : Q → Bool → Q × List Bool) (final : Q → List Bool)
    {f : α → β} (hf : ∀ a, encOut (f a) = finiteStreamRun step final q₀ (encIn a)) :
    ComputableInLogSpace f encIn encOut := by
  let encQ : Q ↪ List Bool := encFinite Q
  let encS : (ℕ × Q × Bool) ↪ List Bool := encPair encNat (encPair encQ encBool)
  let M : Turing.QueryMachine (ℕ × Q × Bool) :=
    { init := (0, q₀, false)
      query := fun s => s.1
      next := fun p =>
        match p.2 with
        | some b => (p.1.1 + 1, (step p.1.2.1 b).1, false)
        | none => (p.1.1, p.1.2.1, true)
      emit := fun p =>
        match p.2 with
        | some b => (step p.1.2.1 b).2
        | none => final p.1.2.1
      halted := fun s => s.2.2
      finish := fun _ => [] }
  have hstate : ∀ (w : List Bool) (q : Q) (j : ℕ), j ≤ w.length →
      ∃ q', (M.runFrom w (0, q, false) j = (j, q', false)) ∧
        (∀ i < j, M.halted (M.runFrom w (0, q, false) i) = false) ∧
        finiteStreamRun step final q w = ((List.range j).map fun i =>
          M.emit (M.runFrom w (0, q, false) i, M.read w (M.runFrom w (0, q, false) i))).flatten ++
          finiteStreamRun step final q' (w.drop j) := by
    intro w q j hj
    induction j with
    | zero => exact ⟨q, rfl, fun _ h => absurd h (Nat.not_lt_zero _), by simp⟩
    | succ j ih =>
      obtain ⟨q', hrun, hnot, hgo⟩ := ih (by omega)
      have hlt : j < w.length := by omega
      have hread : M.read w (j, q', false) = some w[j] := by
        simp [M, Turing.QueryMachine.read, List.getElem?_eq_getElem hlt]
      refine ⟨(step q' w[j]).1, ?_, ?_, ?_⟩
      · rw [Turing.QueryMachine.runFrom_succ, hrun]
        simp [M, Turing.QueryMachine.step, hread]
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt' | rfl
        · exact hnot i hlt'
        · rw [hrun]
      · rw [hgo, List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton, List.append_assoc]
        congr 1
        rw [List.drop_eq_getElem_cons hlt, finiteStreamRun, hrun, hread]
  have hquery : ComputableInSpace M.query encS encNat fun s => (encS s).length :=
    (ComputableInSpace.fst encNat (encPair encQ encBool)).of_enc_eq fun _ => rfl
  have hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length :=
    ComputableInSpace.snd' (ComputableInSpace.snd encNat (encPair encQ encBool))
  have hfinish : ComputableInSpace M.finish encS encBits fun s => (encS s).length :=
    ComputableInSpace.budget_const []
  have hnext : ComputableInSpace M.next (Turing.QueryMachine.encStateRead encS) encS
      fun p => (Turing.QueryMachine.encStateRead encS p).length := by
    have hp := ComputableInSpace.fst encS (encOption encBool)
    have hb := ComputableInSpace.snd encS (encOption encBool)
    have hpos := ComputableInSpace.fst' hp
    have hq := ComputableInSpace.fst' (ComputableInSpace.snd' hp)
    have hqb := ComputableInSpace.budget_prod hq hb
    have hstepQ : ComputableInSpace
        (fun p : (ℕ × Q × Bool) × Option Bool =>
          match p.2 with | some b => (step p.1.2.1 b).1 | none => p.1.2.1)
        (Turing.QueryMachine.encStateRead encS) encQ
        fun p => (Turing.QueryMachine.encStateRead encS p).length :=
      ComputableInSpace.budget_finite
        (fun x : Q × Option Bool => match x.2 with | some b => (step x.1 b).1 | none => x.1) hqb
    have hisSome := ComputableInSpace.budget_optionIsSome hb
    have hpos' := ComputableInSpace.budget_ite hisSome
      (ComputableInSpace.budget_natSucc hpos) hpos
    have hdone' : ComputableInSpace
        (fun p : (ℕ × Q × Bool) × Option Bool => if p.2.isSome then false else true)
        (Turing.QueryMachine.encStateRead encS) encBool
        fun p => (Turing.QueryMachine.encStateRead encS p).length :=
      ComputableInSpace.budget_ite hisSome
        (ComputableInSpace.budget_const false) (ComputableInSpace.budget_const true)
    refine (ComputableInSpace.budget_prod hpos'
      (ComputableInSpace.budget_prod hstepQ hdone')).of_enc_eq fun p => ?_
    rcases p with ⟨⟨pos, q, d⟩, _ | b⟩ <;> rfl
  have hemit : ComputableInSpace M.emit (Turing.QueryMachine.encStateRead encS) encBits
      fun p => (Turing.QueryMachine.encStateRead encS p).length := by
    have hp := ComputableInSpace.fst encS (encOption encBool)
    have hb := ComputableInSpace.snd encS (encOption encBool)
    have hq := ComputableInSpace.fst' (ComputableInSpace.snd' hp)
    have hqb := ComputableInSpace.budget_prod hq hb
    refine (ComputableInSpace.budget_finite (encC := encBits)
      (fun x : Q × Option Bool => match x.2 with | some b => (step x.1 b).2 | none => final x.1)
      hqb).of_enc_eq fun p => ?_
    rcases p with ⟨⟨pos, q, d⟩, _ | b⟩ <;> rfl
  obtain ⟨cQ, hcQ⟩ : ∃ cQ, ∀ q : Q, (encQ q).length ≤ cQ := by
    classical
    let _ : Fintype Q := Fintype.ofFinite Q
    refine ⟨Finset.univ.sup (fun q : Q => (encQ q).length), fun q =>
      Finset.le_sup (f := fun q : Q => (encQ q).length) (Finset.mem_univ q)⟩
  refine M.computableInLogSpace hquery hnext hemit hhalted hfinish
    (fun a => (encIn a).length + 1) ?_ ?_ ?_ ?_
  · intro a
    obtain ⟨q', hrun, -, -⟩ := hstate (encIn a) q₀ (encIn a).length le_rfl
    have hread : M.read (encIn a) ((encIn a).length, q', false) = none := by
      simp [M, Turing.QueryMachine.read]
    change M.halted (M.runFrom (encIn a) (0, q₀, false) ((encIn a).length + 1)) = true
    rw [Turing.QueryMachine.runFrom_succ, hrun]
    simp [M, Turing.QueryMachine.step, hread]
  · intro a t ht
    obtain ⟨q', hrun, -, -⟩ := hstate (encIn a) q₀ t (by omega)
    change M.halted (M.runFrom (encIn a) (0, q₀, false) t) = false
    simp only [M, hrun]
  · intro a
    obtain ⟨q', hrun, hnot, hgo⟩ := hstate (encIn a) q₀ (encIn a).length le_rfl
    have hpre : ∀ i < (encIn a).length + 1, M.halted (M.run (encIn a) i) = false := by
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · exact hnot i hlt
      · change M.halted (M.runFrom (encIn a) (0, q₀, false) (encIn a).length) = false
        simp only [M, hrun]
    rw [hf a, hgo, M.output_eq_of_not_halted (encIn a) hpre, List.range_succ, List.map_append,
      List.flatten_append, List.map_singleton, List.flatten_singleton]
    have hread : M.read (encIn a) ((encIn a).length, q', false) = none := by
      simp [M, Turing.QueryMachine.read]
    have hrun' : M.run (encIn a) (encIn a).length = ((encIn a).length, q', false) := hrun
    simp only [M, List.drop_length, finiteStreamRun, hrun', hread, List.append_nil]
    rfl
  · refine ⟨2 * cQ + 6, fun a t ht => ?_⟩
    have hlog1 : 1 ≤ Nat.log2 (encIn a).length + 1 := Nat.le_add_left _ _
    rcases Nat.lt_or_eq_of_le ht with hlt | rfl
    · obtain ⟨q', hrun, -, -⟩ := hstate (encIn a) q₀ t (by omega)
      change (encS (M.runFrom (encIn a) (0, q₀, false) t)).length ≤ _
      rw [hrun]
      have hlen_t : (encNat t).length ≤ Nat.log2 (encIn a).length + 1 :=
        length_encNat_le_log2 (by omega)
      have hlen_q := hcQ q'
      simp only [encS, length_encPair, encBool_apply, List.length_singleton]
      nlinarith
    · obtain ⟨q', hrun, -, -⟩ := hstate (encIn a) q₀ (encIn a).length le_rfl
      have hread : M.read (encIn a) ((encIn a).length, q', false) = none := by
        simp [M, Turing.QueryMachine.read]
      change (encS (M.runFrom (encIn a) (0, q₀, false) ((encIn a).length + 1))).length ≤ _
      rw [Turing.QueryMachine.runFrom_succ, hrun]
      simp only [M, Turing.QueryMachine.step, hread, Bool.false_eq_true, ↓reduceIte,
        encS, length_encPair, encBool_apply, List.length_singleton]
      have hlen_t : (encNat (encIn a).length).length ≤ Nat.log2 (encIn a).length + 1 :=
        length_encNat_le_log2 le_rfl
      have hlen_q := hcQ q'
      nlinarith

/-- Translating a De Morgan gate list to an unbounded-fan-in gate list is computable in logarithmic
space using a finite-state streaming machine. -/
private theorem computableInLogSpace_mapOp_gates :
    ComputableInLogSpace
      (fun gs : List (Boolean.Op × List ℕ) =>
        gs.map fun g => (Unbounded.deMorganToUnbounded g.1, g.2))
      (encList Boolean.encGate) (encList (Circuit.encGate Unbounded.encOp)) := by
  let outOpBits (k : ℕ) : List Bool :=
    let m : ℕ := match k with
      | 0 => 2
      | 1 => 1
      | 2 => 0
      | 3 => 5
      | _ => 6
    List.replicate (4 * m) true ++ [true, false]
  let Q := Unit ⊕ (Fin 4 × Fin 5) ⊕ Bool
  let step : Q → Bool → Q × List Bool := fun q b =>
    match q with
    | .inl () =>
      if b then (.inr (.inl (1, 0)), [])
      else (.inl (), [false])
    | .inr (.inl (p, cnt)) =>
      match p.val with
      | 0 => if b then (.inr (.inl (1, cnt)), []) else (.inl (), [false])
      | 1 =>
        if b then (.inr (.inl (2, cnt)), [])
        else (.inr (.inr true), outOpBits cnt.val)
      | 2 => (.inr (.inl (3, cnt)), [])
      | _ => (.inr (.inl (0, ⟨min (cnt.val + 1) 4, by omega⟩)), [])
    | .inr (.inr even) =>
      if even then
        if b then (.inr (.inr false), [true]) else (.inl (), [false])
      else (.inr (.inr true), [b])
  let final : Q → List Bool := fun _ => []
  have hcopy : ∀ (w rest : List Bool),
      finiteStreamRun step final (.inr (.inr true)) (frame w ++ rest) =
        frame w ++ finiteStreamRun step final (.inl ()) rest := by
    intro w rest
    induction w with
    | nil => simp [finiteStreamRun, step, frame_nil]
    | cons b w ih => simp [finiteStreamRun, step, frame_cons, ih]
  have hop : ∀ (k : ℕ) (hk : k ≤ 4) (cnt : ℕ) (hcnt : cnt + k ≤ 4) (tail : List Bool),
      finiteStreamRun step final (.inr (.inl (0, ⟨cnt, by omega⟩)))
        (List.replicate (4 * k) true ++ [true, false] ++ tail) =
        outOpBits (cnt + k) ++ finiteStreamRun step final (.inr (.inr true)) tail := by
    intro k
    induction k with
    | zero =>
      intro _ cnt hcnt tail
      simp [finiteStreamRun, step]
    | succ k ih =>
      intro hk cnt hcnt tail
      have h4 : List.replicate (4 * (k + 1)) true =
          true :: true :: true :: true :: List.replicate (4 * k) true := by
        rw [show 4 * (k + 1) = 4 * k + 4 by omega]
        simp [List.replicate_succ]
      rw [h4, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
        List.cons_append, List.cons_append, List.cons_append, List.cons_append]
      change finiteStreamRun step final (.inr (.inl (0, ⟨min (cnt + 1) 4, by omega⟩)))
        (List.replicate (4 * k) true ++ [true, false] ++ tail) = _
      have hmin : (⟨min (cnt + 1) 4, by omega⟩ : Fin 5) = ⟨cnt + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hmin, ih (by omega) (cnt + 1) (by omega) tail, show cnt + 1 + k = cnt + (k + 1) by omega]
  have hrep : ∀ m, (List.replicate m true).flatMap (fun b => [true, b]) =
      List.replicate (2 * m) true := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, List.flatMap_cons, ih, show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      rfl
  have hframe_op : ∀ (op : Boolean.Op) (rest tail : List Bool),
      finiteStreamRun step final (.inl ()) (frame (frame (encUnary op.toNat) ++ rest) ++ tail) =
        frame (frame (encUnary (Unbounded.deMorganToUnbounded op).toNat) ++ rest) ++
          finiteStreamRun step final (.inl ()) tail := by
    intro op rest tail
    have h1 : frame (frame (encUnary op.toNat) ++ rest) =
        (List.replicate (4 * op.toNat) true ++ [true, false]) ++ frame rest := by
      rw [encUnary_apply, frame_replicate_true]
      simp only [frame, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [hrep (2 * op.toNat), show 2 * (2 * op.toNat) = 4 * op.toNat by omega]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have h2 : frame (frame (encUnary (Unbounded.deMorganToUnbounded op).toNat) ++ rest) =
        outOpBits op.toNat ++ frame rest := by
      rw [encUnary_apply, frame_replicate_true]
      simp only [frame, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [hrep (2 * (Unbounded.deMorganToUnbounded op).toNat),
        show 2 * (2 * (Unbounded.deMorganToUnbounded op).toNat) =
          4 * (Unbounded.deMorganToUnbounded op).toNat by omega]
      have htoNat : (Unbounded.deMorganToUnbounded op).toNat =
          match op.toNat with
          | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 5 | _ => 6 := by
        cases op with
        | const b => cases b <;> rfl
        | not => rfl
        | and => rfl
        | or => rfl
      simp [outOpBits, htoNat, List.append_assoc]
    rw [h1, h2, List.append_assoc]
    have hle : op.toNat ≤ 4 := by
      cases op with
      | const b => cases b <;> decide
      | not => decide
      | and => decide
      | or => decide
    cases hop_eq : op.toNat with
    | zero =>
      simp only [Nat.mul_zero, List.replicate_zero, List.nil_append, List.cons_append]
      change outOpBits 0 ++ finiteStreamRun step final (.inr (.inr true)) (frame rest ++ tail) = _
      rw [hcopy, ← List.append_assoc]
    | succ k =>
      have h4 : List.replicate (4 * (k + 1)) true =
          true :: true :: true :: true :: List.replicate (4 * k) true := by
        rw [show 4 * (k + 1) = 4 * k + 4 by omega]
        simp [List.replicate_succ]
      rw [h4, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
        List.cons_append, List.cons_append, List.cons_append, List.cons_append]
      change finiteStreamRun step final (.inr (.inl (0, ⟨1, by omega⟩)))
        (List.replicate (4 * k) true ++ [true, false] ++ (frame rest ++ tail)) = _
      have hsub := hop k (by omega) 1 (by omega) (frame rest ++ tail)
      rw [hsub, show 1 + k = k + 1 by omega, hcopy, ← List.append_assoc]
  refine computableInLogSpace_of_finiteStream (Q := Q) (.inl ()) step final fun gs => ?_
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨op, ws⟩
    simp only [List.map_cons, encList_cons]
    change frame (frame (encUnary (Unbounded.deMorganToUnbounded op).toNat) ++ encList encNat ws) ++
        encList (Circuit.encGate Unbounded.encOp) _ =
      finiteStreamRun step final (.inl ())
        (frame (frame (encUnary op.toNat) ++ encList encNat ws) ++ encList Boolean.encGate gs)
    rw [hframe_op, ← ih]

/-- **Uniform `NC^k ⊆ AC^k` (log-space uniformity)**: translating each De Morgan gate to the
corresponding unbounded-fan-in gate preserves log-space uniformity, size, and depth. -/
theorem LUniformNC_subset_LUniformAC (k : ℕ) : LUniformNC k ⊆ LUniformAC k := by
  rintro L ⟨c, C, hU, hC⟩
  let C' (n : ℕ) : Circuit Unbounded.signature n 1 := (C n).mapOp Unbounded.deMorganToUnbounded
  have hU' : IsLogSpaceUniform Unbounded.encOp C' :=
    ComputableInLogSpace.congr_fun
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.comp computableInLogSpace_mapOp_gates
          (ComputableInLogSpace.fst' hU))
        (ComputableInLogSpace.snd' hU))
      fun n => Circuit.code_mapOp Unbounded.deMorganToUnbounded (C n)
  refine ⟨c, C', hU', fun n => ⟨(hC n).1.mapOp, ?_⟩⟩
  simpa [C'] using (hC n).2

/-! #### Heap-indexed balanced binary trees for uniform bounded fan-in simulation -/

/-- Inclusion of wire namespaces from `g` gates to `g'` gates (`g ≤ g'`). -/
private def renamingCastLE {n g g' : ℕ} (h : g ≤ g') : Wire.Renaming n g g' where
  gates := fun j => Wire.gate (Fin.castLE h j)

/-- A single gate line at index `k` of the `(m - 1)`-gate heap-indexed balanced binary tree on `m`
inputs (`m ≥ 2`). Gate `k` computes heap node `v = m - 1 - k` from children `2 v` and `2 v + 1`,
where nodes `c ≥ m` are input leaves `c - m` and nodes `c < m` are earlier gates `m - 1 - c`. -/
def heapTreeLine (isOr : Bool) (m k : ℕ) (hk : k < m - 1) : Line Boolean.signature m k :=
  let v := m - 1 - k
  let childWire (c : ℕ) (hc : c ≤ 2 * m - 1) (hgt : v < c) : Wire m k :=
    if h : m ≤ c then Wire.input ⟨c - m, by omega⟩
    else Wire.gate ⟨m - 1 - c, by omega⟩
  ⟨if isOr then .or else .and, fun a =>
    if a.val = 0 then childWire (2 * v) (by omega) (by omega)
    else childWire (2 * v + 1) (by omega) (by omega)⟩

/-- Build the first `g` lines (`g ≤ m - 1`) of the heap-indexed balanced binary tree program. -/
def heapTreeProgramAux (isOr : Bool) (m : ℕ) : (g : ℕ) → g ≤ m - 1 → Program Boolean.signature m g
  | 0, _ => .empty
  | g + 1, hg =>
    (heapTreeProgramAux isOr m g (by omega)).gate (heapTreeLine isOr m g (by omega))

/-- The `(m - 1)`-gate heap-indexed balanced binary tree program on `m ≥ 2` inputs. -/
def heapTreeProgram (isOr : Bool) (m : ℕ) : Program Boolean.signature m (m - 1) :=
  heapTreeProgramAux isOr m (m - 1) le_rfl

/-- Wire of heap node `v` (`1 ≤ v ≤ 2 m - 1`) in `heapTreeProgram isOr m` (for `m ≥ 2`). -/
private def heapNodeWire (m v : ℕ) (hv1 : 1 ≤ v) (hvm : v ≤ 2 * m - 1) : Wire m (m - 1) :=
  if h : m ≤ v then Wire.input ⟨v - m, by omega⟩
  else Wire.gate ⟨m - 1 - v, by omega⟩

/-- The `k`-th line of `heapTreeProgramAux isOr m g hg` is `heapTreeLine isOr m k` widened to
`g`. -/
private theorem lines_heapTreeProgramAux (isOr : Bool) (m g : ℕ) (hg : g ≤ m - 1) (k : Fin g) :
    (heapTreeProgramAux isOr m g hg).lines k =
      (heapTreeLine isOr m k.val (by omega)).mapWires (renamingCastLE (by omega)) := by
  induction g with
  | zero => exact k.elim0
  | succ g ih =>
    cases k using Fin.lastCases with
    | last =>
      simp only [heapTreeProgramAux, Program.lines_gate_last, Fin.val_last]
      cases hline : heapTreeLine isOr m g (by omega) with
      | mk op ws =>
        simp only [Line.mapWires]
        congr 1
    | cast j =>
      simp only [heapTreeProgramAux, Program.lines_gate_castSucc, ih (by omega) j,
        Fin.val_castSucc]
      cases hline : heapTreeLine isOr m j.val (by omega) with
      | mk op ws =>
        simp only [Line.mapWires]
        congr 1
        funext a
        simp only [Function.comp_apply]
        cases ws a with
        | input _ => rfl
        | gate _ => rfl

/-- Heap-node semantic fold: value of heap node `v` (`1 ≤ v ≤ 2 m - 1`) on `x : BitString m`. -/
private def heapNodeVal (isOr : Bool) {m : ℕ} (x : BitString m) (v : ℕ) : Bool :=
  if h : m ≤ v then
    if hv : v - m < m then x ⟨v - m, hv⟩ else !isOr
  else if v = 0 then !isOr
  else
    let l := heapNodeVal isOr x (2 * v)
    let r := heapNodeVal isOr x (2 * v + 1)
    if isOr then l || r else l && r
termination_by 2 * m - v
decreasing_by all_goals omega

/-- Trace of `heapTreeProgram isOr m` at `heapNodeWire m v` equals `heapNodeVal isOr x v`. -/
private theorem trace_heapTreeProgram (isOr : Bool) {m : ℕ} (hm : 2 ≤ m) (x : BitString m)
    (v : ℕ) (hv1 : 1 ≤ v) (hvm : v ≤ 2 * m - 1) :
    (heapTreeProgram isOr m).trace Boolean.interpretation x (heapNodeWire m v hv1 hvm) =
      heapNodeVal isOr x v := by
  unfold heapNodeWire
  split_ifs with hmv
  · rw [Program.trace_input]
    unfold heapNodeVal
    rw [dite_eq_left hmv, dite_eq_left (by omega)]
  · rw [Program.trace_gate]
    have hline := lines_heapTreeProgramAux isOr m (m - 1) le_rfl ⟨m - 1 - v, by omega⟩
    rw [heapTreeProgram, hline]
    have hv0 : v ≠ 0 := by omega
    have hsub : m - 1 - (m - 1 - v) = v := by omega
    have hl := trace_heapTreeProgram isOr hm x (2 * v) (by omega) (by omega)
    have hr := trace_heapTreeProgram isOr hm x (2 * v + 1) (by omega) (by omega)
    unfold heapNodeVal
    rw [dite_eq_right hmv]
    simp only [hv0, ↓reduceIte]
    have hw0 : (renamingCastLE (g := m - 1 - v) (g' := m - 1) (by omega)
        (if h : m ≤ 2 * v then Wire.input ⟨2 * v - m, by omega⟩
          else Wire.gate ⟨m - 1 - 2 * v, by omega⟩)) =
        heapNodeWire m (2 * v) (by omega) (by omega) := by
      unfold heapNodeWire renamingCastLE; split_ifs <;> rfl
    have hw1 : (renamingCastLE (g := m - 1 - v) (g' := m - 1) (by omega)
        (if h : m ≤ 2 * v + 1 then Wire.input ⟨2 * v + 1 - m, by omega⟩
          else Wire.gate ⟨m - 1 - (2 * v + 1), by omega⟩)) =
        heapNodeWire m (2 * v + 1) (by omega) (by omega) := by
      unfold heapNodeWire renamingCastLE; split_ifs <;> rfl
    cases isOr
    · change ((heapTreeProgram false m).trace Boolean.interpretation x
          ((renamingCastLE (g := m - 1 - v) (g' := m - 1) (by omega))
            (if h : m ≤ 2 * (m - 1 - (m - 1 - v)) then
              Wire.input ⟨2 * (m - 1 - (m - 1 - v)) - m, by omega⟩
            else Wire.gate ⟨m - 1 - 2 * (m - 1 - (m - 1 - v)), by omega⟩)) &&
        (heapTreeProgram false m).trace Boolean.interpretation x
          ((renamingCastLE (g := m - 1 - v) (g' := m - 1) (by omega))
            (if h : m ≤ 2 * (m - 1 - (m - 1 - v)) + 1 then
              Wire.input ⟨2 * (m - 1 - (m - 1 - v)) + 1 - m, by omega⟩
            else Wire.gate ⟨m - 1 - (2 * (m - 1 - (m - 1 - v)) + 1), by omega⟩))) = _
      simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hl hr ⊢
      rw [hw0, hw1, hl, hr]
    · change ((heapTreeProgram true m).trace Boolean.interpretation x
          ((renamingCastLE (g := m - 1 - v) (g' := m - 1) (by omega))
            (if h : m ≤ 2 * (m - 1 - (m - 1 - v)) then
              Wire.input ⟨2 * (m - 1 - (m - 1 - v)) - m, by omega⟩
            else Wire.gate ⟨m - 1 - 2 * (m - 1 - (m - 1 - v)), by omega⟩)) ||
        (heapTreeProgram true m).trace Boolean.interpretation x
          ((renamingCastLE (g := m - 1 - v) (g' := m - 1) (by omega))
            (if h : m ≤ 2 * (m - 1 - (m - 1 - v)) + 1 then
              Wire.input ⟨2 * (m - 1 - (m - 1 - v)) + 1 - m, by omega⟩
            else Wire.gate ⟨m - 1 - (2 * (m - 1 - (m - 1 - v)) + 1), by omega⟩))) = _
      simp only [hsub, ↓reduceIte] at hl hr ⊢
      rw [hw0, hw1, hl, hr]
termination_by 2 * m - v
decreasing_by all_goals omega

/-- Leaf-interval characterization of `heapNodeVal`. -/
private theorem heapNodeVal_eq_iff (isOr : Bool) {m : ℕ} (hm : 2 ≤ m) (x : BitString m)
    (v : ℕ) (hv1 : 1 ≤ v) (hvm : v ≤ 2 * m - 1) :
    (if isOr then heapNodeVal true x v = true ↔
        ∃ d : ℕ, ∃ j : Fin m, (m + j.val) / 2 ^ d = v ∧ x j = true
      else heapNodeVal false x v = true ↔
        ∀ d : ℕ, ∀ j : Fin m, (m + j.val) / 2 ^ d = v → x j = true) := by
  have hdiv : ∀ (u : ℕ) (d : ℕ), u / 2 ^ (d + 1) = v ↔ u / 2 ^ d = 2 * v ∨ u / 2 ^ d = 2 * v + 1 :=
    fun u d => by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      omega
  cases isOr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold heapNodeVal
    by_cases hmv : m ≤ v
    · rw [dite_eq_left hmv, dite_eq_left (by omega)]
      constructor
      · intro hx d j hj
        cases d with
        | zero =>
          simp only [pow_zero, Nat.div_one] at hj
          have : j = ⟨v - m, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [this]
        | succ d =>
          have : (m + j.val) / 2 ^ (d + 1) < m := by
            rw [pow_succ, ← Nat.div_div_eq_div_mul]
            have : (m + j.val) / 2 ^ d < 2 * m :=
              (Nat.div_le_self _ _).trans_lt (by omega)
            omega
          omega
      · intro h
        exact h 0 ⟨v - m, by omega⟩ (by simp only [pow_zero, Nat.div_one]; omega)
    · have hv0 : v ≠ 0 := by omega
      rw [dite_eq_right hmv]
      simp only [hv0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      have ihl := heapNodeVal_eq_iff false hm x (2 * v) (by omega) (by omega)
      have ihr := heapNodeVal_eq_iff false hm x (2 * v + 1) (by omega) (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at ihl ihr
      rw [ihl, ihr]
      constructor
      · rintro ⟨hl, hr⟩ d j hj
        cases d with
        | zero => simp only [pow_zero, Nat.div_one] at hj; omega
        | succ d =>
          rcases (hdiv (m + j.val) d).mp hj with h1 | h2
          · exact hl d j h1
          · exact hr d j h2
      · intro h
        exact ⟨fun d j hj => h (d + 1) j ((hdiv _ _).mpr (.inl hj)),
               fun d j hj => h (d + 1) j ((hdiv _ _).mpr (.inr hj))⟩
  · simp only [↓reduceIte]
    unfold heapNodeVal
    by_cases hmv : m ≤ v
    · rw [dite_eq_left hmv, dite_eq_left (by omega)]
      constructor
      · intro hx
        exact ⟨0, ⟨v - m, by omega⟩, by simp only [pow_zero, Nat.div_one]; omega, hx⟩
      · rintro ⟨d, j, hj, hxj⟩
        cases d with
        | zero =>
          simp only [pow_zero, Nat.div_one] at hj
          have : j = ⟨v - m, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [← this]
        | succ d =>
          have : (m + j.val) / 2 ^ (d + 1) < m := by
            rw [pow_succ, ← Nat.div_div_eq_div_mul]
            have : (m + j.val) / 2 ^ d < 2 * m :=
              (Nat.div_le_self _ _).trans_lt (by omega)
            omega
          omega
    · have hv0 : v ≠ 0 := by omega
      rw [dite_eq_right hmv]
      simp only [hv0, ↓reduceIte, Bool.or_eq_true]
      have ihl := heapNodeVal_eq_iff true hm x (2 * v) (by omega) (by omega)
      have ihr := heapNodeVal_eq_iff true hm x (2 * v + 1) (by omega) (by omega)
      simp only [↓reduceIte] at ihl ihr
      rw [ihl, ihr]
      constructor
      · rintro (⟨d, j, hj, hx⟩ | ⟨d, j, hj, hx⟩)
        · exact ⟨d + 1, j, (hdiv _ _).mpr (.inl hj), hx⟩
        · exact ⟨d + 1, j, (hdiv _ _).mpr (.inr hj), hx⟩
      · rintro ⟨d, j, hj, hx⟩
        cases d with
        | zero => simp only [pow_zero, Nat.div_one] at hj; omega
        | succ d =>
          rcases (hdiv (m + j.val) d).mp hj with h1 | h2
          · exact .inl ⟨d, j, h1, hx⟩
          · exact .inr ⟨d, j, h2, hx⟩
termination_by 2 * m - v
decreasing_by all_goals omega

/-- Every positive natural number `u` divides down to `1` by `2 ^ Nat.log 2 u`. -/
private theorem div_two_pow_log_eq_one {u : ℕ} (hu : 1 ≤ u) : u / 2 ^ Nat.log 2 u = 1 := by
  have h1 : 2 ^ Nat.log 2 u ≤ u := Nat.pow_log_le_self 2 (by omega)
  have h2 : u < 2 ^ (Nat.log 2 u + 1) := Nat.lt_pow_succ_log_self one_lt_two u
  rw [pow_succ] at h2
  have hpos : 0 < 2 ^ Nat.log 2 u := Nat.two_pow_pos _
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).2 (by omega)))
    ((Nat.le_div_iff_mul_le hpos).2 (by omega))

/-- Wire depth bound for heap nodes: whenever `m ≤ v * 2 ^ d`, node `v` has wire depth at most
`d`. -/
private theorem wireDepths_heapTreeProgram_le (isOr : Bool) {m : ℕ} (hm : 2 ≤ m) :
    ∀ d v (hv1 : 1 ≤ v) (hvm : v ≤ 2 * m - 1), m ≤ v * 2 ^ d →
      (heapTreeProgram isOr m).wireDepths (heapNodeWire m v hv1 hvm) ≤ d := by
  intro d
  induction d with
  | zero =>
    intro v hv1 hvm hle
    simp only [pow_zero, mul_one] at hle
    simp [heapNodeWire, hle]
  | succ d ih =>
    intro v hv1 hvm hle
    unfold heapNodeWire
    split_ifs with hmv
    · simp
    · rw [Program.wireDepths_gateWire, Program.depths_eq_depth_lines, heapTreeProgram,
        lines_heapTreeProgramAux isOr m (m - 1) le_rfl ⟨m - 1 - v, by omega⟩]
      refine (Line.depth_le_add_one_iff _ _).mpr fun a => ?_
      have hsub : m - 1 - (m - 1 - v) = v := by omega
      have ha : ((heapTreeLine isOr m (m - 1 - v) (by omega)).mapWires
          (renamingCastLE (by omega))).wires a =
          if a.val = 0 then heapNodeWire m (2 * v) (by omega) (by omega)
          else heapNodeWire m (2 * v + 1) (by omega) (by omega) := by
        dsimp only [Line.mapWires, Function.comp_apply]
        change (renamingCastLE (g := m - 1 - v) (g' := m - 1) (by omega)).apply
          (if a.val = 0 then
            if h : m ≤ 2 * (m - 1 - (m - 1 - v)) then
              Wire.input ⟨2 * (m - 1 - (m - 1 - v)) - m, by omega⟩
            else Wire.gate ⟨m - 1 - 2 * (m - 1 - (m - 1 - v)), by omega⟩
          else
            if h : m ≤ 2 * (m - 1 - (m - 1 - v)) + 1 then
              Wire.input ⟨2 * (m - 1 - (m - 1 - v)) + 1 - m, by omega⟩
            else Wire.gate ⟨m - 1 - (2 * (m - 1 - (m - 1 - v)) + 1), by omega⟩) = _
        simp only [hsub]
        by_cases ha0 : a.val = 0 <;>
          simp only [ha0, ↓reduceIte] <;>
          unfold heapNodeWire renamingCastLE <;> split_ifs <;> rfl
      rw [ha]
      split_ifs
      · exact ih (2 * v) (by omega) (by omega) (by
          calc m ≤ v * 2 ^ (d + 1) := hle
            _ = 2 * v * 2 ^ d := by ring)
      · exact ih (2 * v + 1) (by omega) (by omega) (by
          calc m ≤ v * 2 ^ (d + 1) := hle
            _ = 2 * v * 2 ^ d := by ring
            _ ≤ (2 * v + 1) * 2 ^ d := Nat.mul_le_mul_right _ (by omega))

/-- **Heap-indexed balanced binary tree circuit**: computes the `m`-ary conjunction (`isOr = false`)
or disjunction (`isOr = true`) over the De Morgan basis in size `≤ max 1 m` and depth
`≤ max 1 ⌈log₂ m⌉`. -/
def heapTreeCircuit (isOr : Bool) (m : ℕ) : Circuit Boolean.signature m 1 :=
  if h0 : m = 0 then
    Circuit.oneGate (.const (!isOr)) Fin.elim0
  else if h1 : m = 1 then
    Circuit.wiring Boolean.signature fun _ => ⟨0, by omega⟩
  else
    ⟨heapTreeProgram isOr m, fun _ => Wire.gate ⟨m - 2, by omega⟩⟩

/-- `heapTreeCircuit isOr m` computes the `m`-ary conjunction or disjunction. -/
theorem computes_heapTreeCircuit (isOr : Bool) (m : ℕ) :
    (heapTreeCircuit isOr m).Computes Boolean.interpretation
      (single (fun x : BitString m =>
        if isOr then decide (∃ j, x j = true) else decide (∀ j, x j = true))) := by
  intro x
  funext o
  unfold heapTreeCircuit
  by_cases h0 : m = 0
  · subst h0
    rw [dite_eq_left rfl]
    cases isOr <;> simp [Circuit.eval_oneGate, Boolean.interpretation, single]
  · rw [dite_eq_right h0]
    by_cases h1 : m = 1
    · subst h1
      rw [dite_eq_left rfl]
      cases isOr <;> simp [Circuit.eval_wiring, single, Fin.forall_fin_one, Fin.exists_fin_one]
    · rw [dite_eq_right h1]
      have hm : 2 ≤ m := by omega
      have hw : Wire.gate ⟨m - 2, by omega⟩ = heapNodeWire m 1 (by omega) (by omega) := by
        unfold heapNodeWire
        rw [dite_eq_right (by omega)]
        rfl
      change (heapTreeProgram isOr m).trace Boolean.interpretation x
          (Wire.gate ⟨m - 2, by omega⟩) = _
      rw [hw, trace_heapTreeProgram isOr hm x 1 (by omega) (by omega)]
      have hiff := heapNodeVal_eq_iff isOr hm x 1 (by omega) (by omega)
      cases isOr
      · apply Bool.eq_iff_iff.mpr
        simp only [Bool.false_eq_true, ↓reduceIte, single, decide_eq_true_eq] at hiff ⊢
        rw [hiff]
        exact ⟨fun h j => h (Nat.log 2 (m + j.val)) j (div_two_pow_log_eq_one (by omega)),
               fun h _ j _ => h j⟩
      · apply Bool.eq_iff_iff.mpr
        simp only [↓reduceIte, single, decide_eq_true_eq] at hiff ⊢
        rw [hiff]
        exact ⟨fun ⟨_, j, _, hx⟩ => ⟨j, hx⟩,
               fun ⟨j, hx⟩ => ⟨Nat.log 2 (m + j.val), j, div_two_pow_log_eq_one (by omega), hx⟩⟩

/-- `heapTreeCircuit isOr m` has size at most `max 1 m`. -/
theorem size_heapTreeCircuit_le (isOr : Bool) (m : ℕ) :
    (heapTreeCircuit isOr m).size ≤ max 1 m := by
  unfold heapTreeCircuit
  split_ifs
  · simp
  · simp
  · change m - 1 ≤ max 1 m
    omega

/-- `heapTreeCircuit isOr m` has depth at most `max 1 (Nat.clog 2 m)`. -/
theorem depth_heapTreeCircuit_le (isOr : Bool) (m : ℕ) :
    (heapTreeCircuit isOr m).depth ≤ max 1 (Nat.clog 2 m) := by
  unfold heapTreeCircuit
  by_cases h0 : m = 0
  · rw [dite_eq_left h0]; simp
  · rw [dite_eq_right h0]
    by_cases h1 : m = 1
    · rw [dite_eq_left h1]; simp
    · rw [dite_eq_right h1]
      have hm : 2 ≤ m := by omega
      rw [Circuit.depth_le_iff]
      intro o
      have hw : Wire.gate ⟨m - 2, by omega⟩ = heapNodeWire m 1 (by omega) (by omega) := by
        unfold heapNodeWire; rw [dite_eq_right (by omega)]; rfl
      change (heapTreeProgram isOr m).wireDepths (Wire.gate ⟨m - 2, by omega⟩) ≤ _
      rw [hw]
      exact (wireDepths_heapTreeProgram_le isOr hm (Nat.clog 2 m) 1 (by omega) (by omega)
        (by simpa using Nat.le_pow_clog one_lt_two m)).trans (le_max_right _ _)

/-- Fan-in-2 De Morgan simulation circuit for each operation of `Unbounded.Op`. -/
def unboundedOpToDeMorgan : (op : Unbounded.Op) → Circuit Boolean.signature op.arity 1
  | .not => Circuit.oneGate .not (fun _ => 0)
  | .and m => heapTreeCircuit false m
  | .or m => heapTreeCircuit true m

/-- `unboundedOpToDeMorgan op` computes `Unbounded.interpretation op`. -/
theorem computes_unboundedOpToDeMorgan (op : Unbounded.Op) :
    (unboundedOpToDeMorgan op).Computes Boolean.interpretation
      (single (Unbounded.interpretation op)) := by
  cases op with
  | not =>
    intro x; funext o; simp [unboundedOpToDeMorgan, Circuit.eval_oneGate, Boolean.interpretation,
      single]
  | and m => exact computes_heapTreeCircuit false m
  | or m => exact computes_heapTreeCircuit true m

/-- `unboundedOpToDeMorgan op` has depth at most `max 1 (Nat.clog 2 op.arity)`. -/
theorem depth_unboundedOpToDeMorgan_le (op : Unbounded.Op) :
    (unboundedOpToDeMorgan op).depth ≤ max 1 (Nat.clog 2 op.arity) := by
  cases op with
  | not => simp [unboundedOpToDeMorgan]
  | and m => exact depth_heapTreeCircuit_le false m
  | or m => exact depth_heapTreeCircuit_le true m

/-- Raw gate-list expansion of one unbounded-fan-in gate `(op, ws)` given the current wire map
`wireMap : List ℕ` (mapping each earlier unbounded wire to a De Morgan wire) and the next free
gate index `nextGate` (`= n + accGates.length`). Returns `(newGates, outWire)`. -/
def expandUnboundedGateCode (wireMap : List ℕ) (nextGate : ℕ) (g : Unbounded.Op × List ℕ) :
    List (Boolean.Op × List ℕ) × ℕ :=
  let feed (i : ℕ) : ℕ := wireMap.getD (g.2.getD i 0) 0
  match g.1 with
  | .not => ([(.not, [feed 0])], nextGate)
  | .and m =>
    if m = 0 then ([(.const true, [])], nextGate)
    else if m = 1 then ([], feed 0)
    else
      let gates := (List.range (m - 1)).map fun k =>
        let v := m - 1 - k
        let c0 := if m ≤ 2 * v then feed (2 * v - m) else nextGate + (m - 1 - 2 * v)
        let c1 := if m ≤ 2 * v + 1 then feed (2 * v + 1 - m) else nextGate + (m - 1 - (2 * v + 1))
        (Boolean.Op.and, [c0, c1])
      (gates, nextGate + (m - 2))
  | .or m =>
    if m = 0 then ([(.const false, [])], nextGate)
    else if m = 1 then ([], feed 0)
    else
      let gates := (List.range (m - 1)).map fun k =>
        let v := m - 1 - k
        let c0 := if m ≤ 2 * v then feed (2 * v - m) else nextGate + (m - 1 - 2 * v)
        let c1 := if m ≤ 2 * v + 1 then feed (2 * v + 1 - m) else nextGate + (m - 1 - (2 * v + 1))
        (Boolean.Op.or, [c0, c1])
      (gates, nextGate + (m - 2))

/-- Fold `expandUnboundedGateCode` over an unbounded gate list to produce the simulated De Morgan
circuit code. -/
def expandUnboundedCode (n : ℕ) (code : List (Unbounded.Op × List ℕ) × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  let init : List (Boolean.Op × List ℕ) × List ℕ := ([], List.range n)
  let step (acc : List (Boolean.Op × List ℕ) × List ℕ) (g : Unbounded.Op × List ℕ) :
      List (Boolean.Op × List ℕ) × List ℕ :=
    let res := expandUnboundedGateCode acc.2 (n + acc.1.length) g
    (acc.1 ++ res.1, acc.2 ++ [res.2])
  let final := code.1.foldl step init
  (final.1, code.2.map fun w => final.2.getD w 0)

/-- The code of `heapTreeProgramAux` is the exact `List.range g` map of heap-tree lines. -/
private theorem code_heapTreeProgramAux (isOr : Bool) (m g : ℕ) (hg : g ≤ m - 1) :
    (heapTreeProgramAux isOr m g hg).code =
      (List.range g).map fun k =>
        let v := m - 1 - k
        let c0 := if m ≤ 2 * v then 2 * v - m else m + (m - 1 - 2 * v)
        let c1 := if m ≤ 2 * v + 1 then 2 * v + 1 - m else m + (m - 1 - (2 * v + 1))
        (if isOr then Boolean.Op.or else Boolean.Op.and, [c0, c1]) := by
  induction g with
  | zero => rfl
  | succ g ih =>
    simp only [heapTreeProgramAux, Program.code_gate, ih (by omega), List.range_succ,
      List.map_append, List.map_singleton]
    congr 1
    refine congrArg List.singleton ?_
    cases isOr
    · change (Boolean.Op.and,
          [(if h : m ≤ 2 * (m - 1 - g) then
              (Wire.input ⟨2 * (m - 1 - g) - m, by omega⟩ : Wire m g)
            else Wire.gate ⟨m - 1 - 2 * (m - 1 - g), by omega⟩).toNat,
           (if h : m ≤ 2 * (m - 1 - g) + 1 then
              (Wire.input ⟨2 * (m - 1 - g) + 1 - m, by omega⟩ : Wire m g)
            else Wire.gate ⟨m - 1 - (2 * (m - 1 - g) + 1), by omega⟩).toNat]) = _
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, List.cons.injEq, true_and, and_true]
      constructor <;> split_ifs <;> simp [Wire.toNat]
    · change (Boolean.Op.or,
          [(if h : m ≤ 2 * (m - 1 - g) then
              (Wire.input ⟨2 * (m - 1 - g) - m, by omega⟩ : Wire m g)
            else Wire.gate ⟨m - 1 - 2 * (m - 1 - g), by omega⟩).toNat,
           (if h : m ≤ 2 * (m - 1 - g) + 1 then
              (Wire.input ⟨2 * (m - 1 - g) + 1 - m, by omega⟩ : Wire m g)
            else Wire.gate ⟨m - 1 - (2 * (m - 1 - g) + 1), by omega⟩).toNat]) = _
      simp only [↓reduceIte, Prod.mk.injEq, List.cons.injEq, true_and, and_true]
      constructor <;> split_ifs <;> simp [Wire.toNat]

/-- Renaming serialized as the list of target wire numbers for wires `0, …, n + k - 1`. -/
private def renamingWireMap {n k g : ℕ} (ρ : Wire.Renaming n k g) : List ℕ :=
  List.ofFn fun i : Fin (n + k) => (ρ (Wire.ofNat i.val i.isLt)).toNat

private theorem getD_renamingWireMap {n k g : ℕ} (ρ : Wire.Renaming n k g) (w : Wire n k) :
    (renamingWireMap ρ).getD w.toNat 0 = (ρ w).toNat := by
  have hlt : w.toNat < n + k := Wire.toNat_lt w
  simp only [renamingWireMap, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
    Option.getD_some, Wire.ofNat_toNat]

private theorem renamingWireMap_id (n : ℕ) :
    renamingWireMap (Wire.Renaming.id (inputCount := n) (gateCount := 0)) = List.range n := by
  refine List.ext_getElem (by simp [renamingWireMap]) fun i h₁ h₂ => ?_
  simp only [renamingWireMap, List.getElem_ofFn, List.getElem_range, Wire.Renaming.id_apply,
    Wire.toNat_ofNat]

private theorem renamingWireMap_extend {n k g s : ℕ} (ρ : Wire.Renaming n k g)
    (rep : Wire n (g + s)) :
    let prior : Wire.Renaming n k (g + s) := ⟨fun j => (ρ.gates j).castAdd s⟩
    renamingWireMap (prior.skipLast rep) = renamingWireMap ρ ++ [rep.toNat] := by
  intro prior
  refine List.ext_getElem (by simp [renamingWireMap, Nat.add_assoc]) fun i h₁ h₂ => ?_
  simp only [renamingWireMap, List.length_ofFn, List.length_append, List.length_singleton] at h₁ h₂
  by_cases hi : i < n + k
  · rw [List.getElem_append_left (by simp [renamingWireMap, hi])]
    simp only [renamingWireMap, List.getElem_ofFn]
    have hw : Wire.ofNat i (by omega : i < n + (k + 1)) =
        (Wire.ofNat i hi : Wire n k).castSucc := by
      apply Wire.toNat_injective
      simp [Wire.toNat_castSucc]
    rw [hw, Wire.Renaming.skipLast_castSucc]
    cases h0 : (Wire.ofNat i hi : Wire n k) with
    | input j => rfl
    | gate j =>
      cases hρ : ρ.gates j <;>
        simp [prior, Wire.Renaming.apply, Wire.castAdd, Wire.toNat, hρ]
  · have hieq : i = n + k := by omega
    subst hieq
    rw [List.getElem_append_right (by simp [renamingWireMap])]
    simp only [renamingWireMap, List.getElem_ofFn, List.length_ofFn, Nat.sub_self,
      List.getElem_singleton]
    have hw : Wire.ofNat (n + k) (by omega : n + k < n + (k + 1)) =
        Wire.gate (Fin.last k) := by
      apply Wire.toNat_injective
      rw [Wire.toNat_ofNat]
      simp [Wire.toNat]
    rw [hw, Wire.Renaming.apply_gate, Wire.Renaming.skipLast_gates_last]

/-- Exact agreement between `expandUnboundedGateCode` and `Program.append` with
`unboundedOpToDeMorgan`. -/
private theorem expandUnboundedGateCode_eq {n k g : ℕ}
    (r : Program Boolean.signature n g) (ρ : Wire.Renaming n k g)
    (line : Line Unbounded.signature n k) :
    let feed := ρ ∘ line.wires
    let c := unboundedOpToDeMorgan line.op
    expandUnboundedGateCode (renamingWireMap ρ) (n + g) line.code =
      ((r.append feed c.program).code.drop g, (Program.appendedWire feed (c.outputs 0)).toNat) := by
  intro feed c
  rcases line with ⟨op, ws⟩
  have hdrop : (r.append feed c.program).code.drop g =
      c.program.code.map fun l =>
        (l.1, l.2.map (Program.appendWireCode n op.arity g feed)) := by
    rw [Program.code_append, List.drop_append]
    simp [r.length_code]
  rw [hdrop]
  have hfeed_getD : ∀ i (hi : i < op.arity),
      (renamingWireMap ρ).getD ((Line.mk op ws).code.2.getD i 0) 0 = (feed ⟨i, hi⟩).toNat := by
    intro i hi
    have h1 : (Line.mk op ws).code.2.getD i 0 = (ws ⟨i, hi⟩).toNat := by
      simp [Line.code, List.getD_eq_getElem?_getD, hi]
    rw [h1, getD_renamingWireMap]
    rfl
  have happWire : ∀ (i : ℕ) (hi : i < op.arity),
      Program.appendWireCode n op.arity g feed i = (feed ⟨i, hi⟩).toNat := by
    intro i hi
    simp [Program.appendWireCode, hi]
  have happGate : ∀ (j : ℕ),
      Program.appendWireCode n op.arity g feed (op.arity + j) = n + g + j := by
    intro j
    simp [Program.appendWireCode]
  cases op with
  | not =>
    have h0 := hfeed_getD 0 (by decide)
    have ha0 := happWire 0 (by decide)
    dsimp only [expandUnboundedGateCode, c, unboundedOpToDeMorgan, Circuit.oneGate,
      Program.appendedWire]
    rw [Program.code_gate, Program.code_empty, List.nil_append, List.map_singleton]
    simp only [Line.code, List.ofFn_succ, List.ofFn_zero, Wire.toNat_input, Fin.val_zero,
      List.map_cons, List.map_nil, Wire.toNat_gate, Fin.val_natAdd, Nat.add_zero]
    rw [ha0]
    simp only [List.getD_cons_zero, getD_renamingWireMap]
    rfl
  | and m =>
    by_cases h0 : m = 0
    · subst h0
      simp [expandUnboundedGateCode, c, unboundedOpToDeMorgan, heapTreeCircuit, Circuit.oneGate,
        Program.code_gate, Program.code_empty, Line.code, Program.appendedWire, Wire.toNat_gate]
    · by_cases h1 : m = 1
      · subst h1
        have hf0 := hfeed_getD 0 (by decide)
        dsimp only [expandUnboundedGateCode, c, unboundedOpToDeMorgan, heapTreeCircuit, Line.code]
        rw [dite_eq_right h0, dite_eq_left rfl]
        simp only [h0, ↓reduceIte, Circuit.wiring, Program.code_empty, List.map_nil,
          Program.appendedWire]
        rw [show (renamingWireMap ρ).getD ((List.ofFn fun i : Fin 1 => (ws i).toNat).getD 0 0) 0 =
            (feed 0).toNat from hf0]
        cases h : feed 0 <;> simp [Wire.castAdd, Wire.toNat_input, Wire.toNat_gate, h]
      · have hm : 2 ≤ m := by omega
        have hc : c = ⟨heapTreeProgram false m, fun _ => Wire.gate ⟨m - 2, by omega⟩⟩ := by
          dsimp only [c, unboundedOpToDeMorgan, heapTreeCircuit]
          rw [dite_eq_right h0, dite_eq_right h1]
        rw [hc]
        dsimp only [expandUnboundedGateCode, Line.code]
        simp only [h0, h1, ↓reduceIte, heapTreeProgram,
          code_heapTreeProgramAux false m (m - 1) le_rfl, Bool.false_eq_true, List.map_map,
          Function.comp_def, Program.appendedWire, Wire.toNat_gate, Fin.val_natAdd]
        refine Prod.ext (List.map_congr_left fun k hk => ?_) (by omega)
        have hk' : k < m - 1 := List.mem_range.mp hk
        simp only [List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq, true_and, and_true]
        constructor
        · split_ifs with hle
          · rw [show (renamingWireMap ρ).getD
                ((List.ofFn fun i : Fin m => (ws i).toNat).getD (2 * (m - 1 - k) - m) 0) 0 =
                (feed ⟨2 * (m - 1 - k) - m, by dsimp [Unbounded.Op.arity]; omega⟩).toNat from
              hfeed_getD (2 * (m - 1 - k) - m) (by dsimp [Unbounded.Op.arity]; omega),
              happWire (2 * (m - 1 - k) - m) (by dsimp [Unbounded.Op.arity]; omega)]
          · exact (happGate (m - 1 - 2 * (m - 1 - k))).symm
        · split_ifs with hle
          · rw [show (renamingWireMap ρ).getD
                ((List.ofFn fun i : Fin m => (ws i).toNat).getD (2 * (m - 1 - k) + 1 - m) 0) 0 =
                (feed ⟨2 * (m - 1 - k) + 1 - m, by dsimp [Unbounded.Op.arity]; omega⟩).toNat from
              hfeed_getD (2 * (m - 1 - k) + 1 - m) (by dsimp [Unbounded.Op.arity]; omega),
              happWire (2 * (m - 1 - k) + 1 - m) (by dsimp [Unbounded.Op.arity]; omega)]
          · exact (happGate (m - 1 - (2 * (m - 1 - k) + 1))).symm
  | or m =>
    by_cases h0 : m = 0
    · subst h0
      simp [expandUnboundedGateCode, c, unboundedOpToDeMorgan, heapTreeCircuit, Circuit.oneGate,
        Program.code_gate, Program.code_empty, Line.code, Program.appendedWire, Wire.toNat_gate]
    · by_cases h1 : m = 1
      · subst h1
        have hf0 := hfeed_getD 0 (by decide)
        dsimp only [expandUnboundedGateCode, c, unboundedOpToDeMorgan, heapTreeCircuit, Line.code]
        rw [dite_eq_right h0, dite_eq_left rfl]
        simp only [h0, ↓reduceIte, Circuit.wiring, Program.code_empty, List.map_nil,
          Program.appendedWire]
        rw [show (renamingWireMap ρ).getD ((List.ofFn fun i : Fin 1 => (ws i).toNat).getD 0 0) 0 =
            (feed 0).toNat from hf0]
        cases h : feed 0 <;> simp [Wire.castAdd, Wire.toNat_input, Wire.toNat_gate, h]
      · have hm : 2 ≤ m := by omega
        have hc : c = ⟨heapTreeProgram true m, fun _ => Wire.gate ⟨m - 2, by omega⟩⟩ := by
          dsimp only [c, unboundedOpToDeMorgan, heapTreeCircuit]
          rw [dite_eq_right h0, dite_eq_right h1]
        rw [hc]
        dsimp only [expandUnboundedGateCode, Line.code]
        simp only [h0, h1, ↓reduceIte, heapTreeProgram,
          code_heapTreeProgramAux true m (m - 1) le_rfl, List.map_map,
          Function.comp_def, Program.appendedWire, Wire.toNat_gate, Fin.val_natAdd]
        refine Prod.ext (List.map_congr_left fun k hk => ?_) (by omega)
        have hk' : k < m - 1 := List.mem_range.mp hk
        simp only [List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq, true_and, and_true]
        constructor
        · split_ifs with hle
          · rw [show (renamingWireMap ρ).getD
                ((List.ofFn fun i : Fin m => (ws i).toNat).getD (2 * (m - 1 - k) - m) 0) 0 =
                (feed ⟨2 * (m - 1 - k) - m, by dsimp [Unbounded.Op.arity]; omega⟩).toNat from
              hfeed_getD (2 * (m - 1 - k) - m) (by dsimp [Unbounded.Op.arity]; omega),
              happWire (2 * (m - 1 - k) - m) (by dsimp [Unbounded.Op.arity]; omega)]
          · exact (happGate (m - 1 - 2 * (m - 1 - k))).symm
        · split_ifs with hle
          · rw [show (renamingWireMap ρ).getD
                ((List.ofFn fun i : Fin m => (ws i).toNat).getD (2 * (m - 1 - k) + 1 - m) 0) 0 =
                (feed ⟨2 * (m - 1 - k) + 1 - m, by dsimp [Unbounded.Op.arity]; omega⟩).toNat from
              hfeed_getD (2 * (m - 1 - k) + 1 - m) (by dsimp [Unbounded.Op.arity]; omega),
              happWire (2 * (m - 1 - k) + 1 - m) (by dsimp [Unbounded.Op.arity]; omega)]
          · exact (happGate (m - 1 - (2 * (m - 1 - k) + 1))).symm

/-- Exact agreement between `expandUnboundedCode` and `Circuit.simulate unboundedOpToDeMorgan`. -/
private theorem expandUnboundedCode_eq_code_simulate {n m : ℕ}
    (C : Circuit Unbounded.signature n m) :
    expandUnboundedCode n C.code = (C.simulate unboundedOpToDeMorgan).code := by
  let step (acc : List (Boolean.Op × List ℕ) × List ℕ) (g : Unbounded.Op × List ℕ) :
      List (Boolean.Op × List ℕ) × List ℕ :=
    let res := expandUnboundedGateCode acc.2 (n + acc.1.length) g
    (acc.1 ++ res.1, acc.2 ++ [res.2])
  have hprog : ∀ {g : ℕ} (p : Program Unbounded.signature n g),
      p.code.foldl step ([], List.range n) =
        ((p.simulate unboundedOpToDeMorgan).1.code,
          renamingWireMap (p.simulate unboundedOpToDeMorgan).2) := by
    intro g p
    induction p with
    | empty =>
      simp [Program.code_empty, Program.simulate, renamingWireMap_id]
    | gate q line ih =>
      rw [Program.code_gate, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      rcases hsim : q.simulate unboundedOpToDeMorgan with ⟨r, ρ⟩
      simp only [Program.simulate, hsim, step]
      have hgate := expandUnboundedGateCode_eq r ρ line
      rw [r.length_code, hgate]
      refine Prod.ext ?_ (renamingWireMap_extend ρ _).symm
      change r.code ++ (r.append (ρ.apply ∘ line.wires)
          (unboundedOpToDeMorgan line.op).program).code.drop
          (q.cost fun op => (unboundedOpToDeMorgan op).size) =
        (r.append (ρ.apply ∘ line.wires) (unboundedOpToDeMorgan line.op).program).code
      rw [Program.code_append, List.drop_append]
      simp [r.length_code]
  rcases C with ⟨p, outs⟩
  unfold expandUnboundedCode
  change let final := p.code.foldl step ([], List.range n)
    (final.1, (List.ofFn fun i => (outs i).toNat).map fun w => final.2.getD w 0) = _
  rw [hprog p]
  simp only [Circuit.simulate, Circuit.code, List.map_ofFn, Function.comp_def]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_ofFn, Program.simulateRenaming, getD_renamingWireMap]

/-- Every line code of a program appears in its serialized gate list. -/
private theorem line_code_mem_program_code {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (j : Fin g) : (p.lines j).code ∈ p.code := by
  induction p with
  | empty => exact j.elim0
  | gate q line ih =>
    cases j using Fin.lastCases with
    | last =>
      simp only [Program.lines_gate_last, Program.code_gate, Line.code_mapWires_castSucc,
        List.mem_append, List.mem_singleton, or_true]
    | cast i =>
      simp only [Program.lines_gate_castSucc, Program.code_gate, Line.code_mapWires_castSucc,
        List.mem_append]
      exact .inl (ih i)

/-- Every gate in an unbounded circuit has arity bounded by the encoded length of the circuit
code. -/
private theorem arity_le_length_encCode {n m : ℕ} (C : Circuit Unbounded.signature n m)
    (j : Fin C.size) :
    (C.program.lines j).op.arity ≤ (Circuit.encCode Unbounded.encOp C.code).length := by
  have hmem : (C.program.lines j).code ∈ C.code.1 := line_code_mem_program_code C.program j
  have h1 := SizedListEncoding.length_elem_le (encA := Circuit.encGate Unbounded.encOp)
    (encL := encList (Circuit.encGate Unbounded.encOp)) C.code.1 _ hmem
  have h2 : (C.program.lines j).op.arity ≤
      (Circuit.encGate Unbounded.encOp (C.program.lines j).code).length := by
    rw [Circuit.encGate, length_encPair]
    have h3 : (Unbounded.encOp (C.program.lines j).op).length = (C.program.lines j).op.toNat := by
      simp [Unbounded.encOp, encUnary_apply]
    have h4 : (C.program.lines j).op.arity ≤ (C.program.lines j).op.toNat + 1 := by
      cases (C.program.lines j).op <;> simp [Unbounded.Op.toNat, Unbounded.Op.arity] <;> omega
    simp only [Line.code_fst]
    omega
  rw [Circuit.encCode, length_encPair]
  omega

/-- Polynomial-time computability of the heap-tree gate list produced for a single unbounded
gate. -/
private theorem computableInPolyTime_expandUnboundedTreeGates :
    ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × (Unbounded.Op × List ℕ) =>
        (List.range ((p.2.1.toNat - 1) / 2 - 1)).map fun k =>
          let m := (p.2.1.toNat - 1) / 2
          let v := m - 1 - k
          let c0 := if m ≤ 2 * v then p.1.1.getD (p.2.2.getD (2 * v - m) 0) 0
            else p.1.2 + (m - 1 - 2 * v)
          let c1 := if m ≤ 2 * v + 1 then p.1.1.getD (p.2.2.getD (2 * v + 1 - m) 0) 0
            else p.1.2 + (m - 1 - (2 * v + 1))
          (if decide (p.2.1.toNat % 2 = 0) then Boolean.Op.or else Boolean.Op.and, [c0, c1]))
      (encPair (encPair (encList encNat) encNat) (Circuit.encGate Unbounded.encOp))
      (encList Boolean.encGate) := by
  let P := (List ℕ × ℕ) × (Unbounded.Op × List ℕ)
  let encP : P ↪ List Bool :=
    encPair (encPair (encList encNat) encNat) (Circuit.encGate Unbounded.encOp)
  have hwm : ComputableInPolyTime (fun p : P => p.1.1) encP (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) encNat).comp (ComputableInPolyTime.fst _ _)
  have hng : ComputableInPolyTime (fun p : P => p.1.2) encP encNat :=
    (ComputableInPolyTime.snd (encList encNat) encNat).comp (ComputableInPolyTime.fst _ _)
  have hop : ComputableInPolyTime (fun p : P => p.2.1) encP Unbounded.encOp :=
    (ComputableInPolyTime.fst Unbounded.encOp (encList encNat)).comp (ComputableInPolyTime.snd _ _)
  have hws : ComputableInPolyTime (fun p : P => p.2.2) encP (encList encNat) :=
    (ComputableInPolyTime.snd Unbounded.encOp (encList encNat)).comp (ComputableInPolyTime.snd _ _)
  have htoNat : ComputableInPolyTime (fun p : P => p.2.1.toNat) encP encUnary :=
    hop.of_enc_eq fun _ => rfl
  have hisOr : ComputableInPolyTime (fun p : P => decide (p.2.1.toNat % 2 = 0)) encP encBool :=
    (ComputableInLogSpace.unaryEq
      (ComputableInLogSpace.unaryMod ComputableInLogSpace.id (ComputableInLogSpace.const 2))
      (ComputableInLogSpace.const 0)).computableInPolyTime.comp htoNat
  have hmU : ComputableInPolyTime (fun p : P => (p.2.1.toNat - 1) / 2) encP encUnary :=
    (ComputableInLogSpace.unaryDiv
      (ComputableInLogSpace.unarySub ComputableInLogSpace.id (ComputableInLogSpace.const 1))
      (ComputableInLogSpace.const 2)).computableInPolyTime.comp htoNat
  have hmBin : ComputableInPolyTime (fun p : P => (p.2.1.toNat - 1) / 2) encP encNat :=
    computableInPolyTime_unaryToNat.comp hmU
  let Q := P × ℕ
  let encQ : Q ↪ List Bool := encPair encP encUnary
  have hqP : ComputableInPolyTime (fun q : Q => q.1) encQ encP :=
    ComputableInPolyTime.fst encP encUnary
  have hqk : ComputableInPolyTime (fun q : Q => q.2) encQ encNat :=
    computableInPolyTime_unaryToNat.comp (ComputableInPolyTime.snd encP encUnary)
  have hqm : ComputableInPolyTime (fun q : Q => (q.1.2.1.toNat - 1) / 2) encQ encNat :=
    hmBin.comp hqP
  have hqv : ComputableInPolyTime (fun q : Q => (q.1.2.1.toNat - 1) / 2 - 1 - q.2) encQ encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_sub' hqm (ComputableInPolyTime.const 1)) hqk
  have hq2v : ComputableInPolyTime (fun q : Q => 2 * ((q.1.2.1.toNat - 1) / 2 - 1 - q.2)) encQ
      encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hqv
  have hq2v1 : ComputableInPolyTime (fun q : Q => 2 * ((q.1.2.1.toNat - 1) / 2 - 1 - q.2) + 1)
      encQ encNat :=
    ComputableInPolyTime.binary_add' hq2v (ComputableInPolyTime.const 1)
  have hqng : ComputableInPolyTime (fun q : Q => q.1.1.2) encQ encNat := hng.comp hqP
  have hqwm : ComputableInPolyTime (fun q : Q => q.1.1.1) encQ (encList encNat) := hwm.comp hqP
  have hqws : ComputableInPolyTime (fun q : Q => q.1.2.2) encQ (encList encNat) := hws.comp hqP
  have hqc0 : ComputableInPolyTime (fun q : Q =>
      let m := (q.1.2.1.toNat - 1) / 2
      let v := m - 1 - q.2
      if m ≤ 2 * v then q.1.1.1.getD (q.1.2.2.getD (2 * v - m) 0) 0
      else q.1.1.2 + (m - 1 - 2 * v)) encQ encNat :=
    computableInPolyTime_congr_fun
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.binary_le' hqm hq2v)
        (ComputableInPolyTime.listGetD_binary 0 hqwm
          (ComputableInPolyTime.listGetD_binary 0 hqws
            (ComputableInPolyTime.binary_sub' hq2v hqm)))
        (ComputableInPolyTime.binary_add' hqng
          (ComputableInPolyTime.binary_sub'
            (ComputableInPolyTime.binary_sub' hqm (ComputableInPolyTime.const 1)) hq2v)))
      fun q => by simp only [decide_eq_true_eq]
  have hqc1 : ComputableInPolyTime (fun q : Q =>
      let m := (q.1.2.1.toNat - 1) / 2
      let v := m - 1 - q.2
      if m ≤ 2 * v + 1 then q.1.1.1.getD (q.1.2.2.getD (2 * v + 1 - m) 0) 0
      else q.1.1.2 + (m - 1 - (2 * v + 1))) encQ encNat :=
    computableInPolyTime_congr_fun
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.binary_le' hqm hq2v1)
        (ComputableInPolyTime.listGetD_binary 0 hqwm
          (ComputableInPolyTime.listGetD_binary 0 hqws
            (ComputableInPolyTime.binary_sub' hq2v1 hqm)))
        (ComputableInPolyTime.binary_add' hqng
          (ComputableInPolyTime.binary_sub'
            (ComputableInPolyTime.binary_sub' hqm (ComputableInPolyTime.const 1)) hq2v1)))
      fun q => by simp only [decide_eq_true_eq]
  have hqop : ComputableInPolyTime (fun q : Q =>
      if decide (q.1.2.1.toNat % 2 = 0) then Boolean.Op.or else Boolean.Op.and)
      encQ Boolean.encOp :=
    ComputableInPolyTime.ite' (hisOr.comp hqP)
      (ComputableInPolyTime.const Boolean.Op.or)
      (ComputableInPolyTime.const Boolean.Op.and)
  have hqgate : ComputableInPolyTime (fun q : Q =>
      let m := (q.1.2.1.toNat - 1) / 2
      let v := m - 1 - q.2
      let c0 := if m ≤ 2 * v then q.1.1.1.getD (q.1.2.2.getD (2 * v - m) 0) 0
        else q.1.1.2 + (m - 1 - 2 * v)
      let c1 := if m ≤ 2 * v + 1 then q.1.1.1.getD (q.1.2.2.getD (2 * v + 1 - m) 0) 0
        else q.1.1.2 + (m - 1 - (2 * v + 1))
      (if decide (q.1.2.1.toNat % 2 = 0) then Boolean.Op.or else Boolean.Op.and, [c0, c1]))
      encQ Boolean.encGate :=
    ComputableInPolyTime.prod hqop
      ((ComputableInPolyTime.cons encNat).comp
        (ComputableInPolyTime.prod hqc0
          ((ComputableInPolyTime.cons encNat).comp
            (ComputableInPolyTime.prod hqc1 (ComputableInPolyTime.const [])))))
  have hrange : ComputableInPolyTime (fun p : P => List.range ((p.2.1.toNat - 1) / 2 - 1))
      encP (encList encUnary) :=
    ComputableInLogSpace.range.computableInPolyTime.comp
      ((ComputableInLogSpace.unarySub ComputableInLogSpace.id
        (ComputableInLogSpace.const 1)).computableInPolyTime.comp hmU)
  exact ComputableInPolyTime.mapWith hqgate ComputableInPolyTime.id' hrange

/-- Computing `expandUnboundedGateCode` is polynomial-time. -/
private theorem computableInPolyTime_expandUnboundedGateCode :
    ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × (Unbounded.Op × List ℕ) =>
        expandUnboundedGateCode p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) (Circuit.encGate Unbounded.encOp))
      (encPair (encList Boolean.encGate) encNat) := by
  let P := (List ℕ × ℕ) × (Unbounded.Op × List ℕ)
  let encP : P ↪ List Bool :=
    encPair (encPair (encList encNat) encNat) (Circuit.encGate Unbounded.encOp)
  have hwm : ComputableInPolyTime (fun p : P => p.1.1) encP (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) encNat).comp (ComputableInPolyTime.fst _ _)
  have hng : ComputableInPolyTime (fun p : P => p.1.2) encP encNat :=
    (ComputableInPolyTime.snd (encList encNat) encNat).comp (ComputableInPolyTime.fst _ _)
  have hop : ComputableInPolyTime (fun p : P => p.2.1) encP Unbounded.encOp :=
    (ComputableInPolyTime.fst Unbounded.encOp (encList encNat)).comp (ComputableInPolyTime.snd _ _)
  have hws : ComputableInPolyTime (fun p : P => p.2.2) encP (encList encNat) :=
    (ComputableInPolyTime.snd Unbounded.encOp (encList encNat)).comp (ComputableInPolyTime.snd _ _)
  have htoNat : ComputableInPolyTime (fun p : P => p.2.1.toNat) encP encUnary :=
    hop.of_enc_eq fun _ => rfl
  have hisNot : ComputableInPolyTime (fun p : P => decide (p.2.1.toNat = 0)) encP encBool :=
    computableInPolyTime_congr_fun
      ((ComputableInLogSpace.unaryLeConst 0 ComputableInLogSpace.id).computableInPolyTime.comp
        htoNat)
      fun p => by simp only [Function.comp_apply, Nat.le_zero]
  have hisOr : ComputableInPolyTime (fun p : P => decide (p.2.1.toNat % 2 = 0)) encP encBool :=
    (ComputableInLogSpace.unaryEq
      (ComputableInLogSpace.unaryMod ComputableInLogSpace.id (ComputableInLogSpace.const 2))
      (ComputableInLogSpace.const 0)).computableInPolyTime.comp htoNat
  have hmU : ComputableInPolyTime (fun p : P => (p.2.1.toNat - 1) / 2) encP encUnary :=
    (ComputableInLogSpace.unaryDiv
      (ComputableInLogSpace.unarySub ComputableInLogSpace.id (ComputableInLogSpace.const 1))
      (ComputableInLogSpace.const 2)).computableInPolyTime.comp htoNat
  have hmBin : ComputableInPolyTime (fun p : P => (p.2.1.toNat - 1) / 2) encP encNat :=
    computableInPolyTime_unaryToNat.comp hmU
  have hm0 : ComputableInPolyTime (fun p : P => decide ((p.2.1.toNat - 1) / 2 = 0)) encP encBool :=
    computableInPolyTime_congr_fun
      ((ComputableInLogSpace.unaryLeConst 0 ComputableInLogSpace.id).computableInPolyTime.comp hmU)
      fun p => by simp only [Function.comp_apply, Nat.le_zero]
  have hm1 : ComputableInPolyTime (fun p : P => decide ((p.2.1.toNat - 1) / 2 = 1)) encP encBool :=
    (ComputableInLogSpace.unaryEq ComputableInLogSpace.id
      (ComputableInLogSpace.const 1)).computableInPolyTime.comp hmU
  have hfeed0 : ComputableInPolyTime (fun p : P => p.1.1.getD (p.2.2.getD 0 0) 0) encP encNat :=
    ComputableInPolyTime.listGetD_binary 0 hwm
      (ComputableInPolyTime.listGetD_binary 0 hws (ComputableInPolyTime.const 0))
  have hnotRes : ComputableInPolyTime
      (fun p : P => ([(.not, [p.1.1.getD (p.2.2.getD 0 0) 0])], p.1.2))
      encP (encPair (encList Boolean.encGate) encNat) := by
    have h1 : ComputableInPolyTime (fun p : P => [p.1.1.getD (p.2.2.getD 0 0) 0]) encP
        (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        (ComputableInPolyTime.prod hfeed0
          (ComputableInPolyTime.const (encOut := encList encNat) []))
    have h2 : ComputableInPolyTime
        (fun p : P => (Boolean.Op.not, [p.1.1.getD (p.2.2.getD 0 0) 0])) encP Boolean.encGate :=
      ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := Boolean.encOp) .not) h1
    have h3 : ComputableInPolyTime
        (fun p : P => [(Boolean.Op.not, [p.1.1.getD (p.2.2.getD 0 0) 0])]) encP
        (encList Boolean.encGate) :=
      (ComputableInPolyTime.cons Boolean.encGate).comp
        (ComputableInPolyTime.prod h2
          (ComputableInPolyTime.const (encOut := encList Boolean.encGate) []))
    exact ComputableInPolyTime.prod h3 hng
  have hzeroRes : ComputableInPolyTime
      (fun p : P => ([(.const (!decide (p.2.1.toNat % 2 = 0)), [])], p.1.2))
      encP (encPair (encList Boolean.encGate) encNat) :=
    ComputableInPolyTime.prod
      (computableInPolyTime_congr_fun
        (ComputableInPolyTime.ite' hisOr
          (ComputableInPolyTime.const (encOut := encList Boolean.encGate) [(.const false, [])])
          (ComputableInPolyTime.const (encOut := encList Boolean.encGate) [(.const true, [])]))
        fun p => by cases decide (p.2.1.toNat % 2 = 0) <;> rfl)
      hng
  have honeRes : ComputableInPolyTime
      (fun p : P => ([], p.1.1.getD (p.2.2.getD 0 0) 0))
      encP (encPair (encList Boolean.encGate) encNat) :=
    ComputableInPolyTime.prod
      (ComputableInPolyTime.const (encOut := encList Boolean.encGate) []) hfeed0
  have htreeRes : ComputableInPolyTime
      (fun p : P =>
        ((List.range ((p.2.1.toNat - 1) / 2 - 1)).map fun k =>
          let m := (p.2.1.toNat - 1) / 2
          let v := m - 1 - k
          let c0 := if m ≤ 2 * v then p.1.1.getD (p.2.2.getD (2 * v - m) 0) 0
            else p.1.2 + (m - 1 - 2 * v)
          let c1 := if m ≤ 2 * v + 1 then p.1.1.getD (p.2.2.getD (2 * v + 1 - m) 0) 0
            else p.1.2 + (m - 1 - (2 * v + 1))
          (if decide (p.2.1.toNat % 2 = 0) then Boolean.Op.or else Boolean.Op.and, [c0, c1]),
         p.1.2 + ((p.2.1.toNat - 1) / 2 - 2)))
      encP (encPair (encList Boolean.encGate) encNat) :=
    ComputableInPolyTime.prod computableInPolyTime_expandUnboundedTreeGates
      (ComputableInPolyTime.binary_add' hng
        (ComputableInPolyTime.binary_sub' hmBin (ComputableInPolyTime.const 2)))
  let encRes := encPair (encList Boolean.encGate) encNat
  have h12 : ComputableInPolyTime
      (fun p : P => if decide ((p.2.1.toNat - 1) / 2 = 1) then
        ([], p.1.1.getD (p.2.2.getD 0 0) 0)
        else ((List.range ((p.2.1.toNat - 1) / 2 - 1)).map fun k =>
          let m := (p.2.1.toNat - 1) / 2
          let v := m - 1 - k
          let c0 := if m ≤ 2 * v then p.1.1.getD (p.2.2.getD (2 * v - m) 0) 0
            else p.1.2 + (m - 1 - 2 * v)
          let c1 := if m ≤ 2 * v + 1 then p.1.1.getD (p.2.2.getD (2 * v + 1 - m) 0) 0
            else p.1.2 + (m - 1 - (2 * v + 1))
          (if decide (p.2.1.toNat % 2 = 0) then Boolean.Op.or else Boolean.Op.and, [c0, c1]),
         p.1.2 + ((p.2.1.toNat - 1) / 2 - 2))) encP encRes :=
    ComputableInPolyTime.ite' hm1 honeRes htreeRes
  have h012 : ComputableInPolyTime
      (fun p : P => if decide ((p.2.1.toNat - 1) / 2 = 0) then
        ([(.const (!decide (p.2.1.toNat % 2 = 0)), [])], p.1.2)
        else if decide ((p.2.1.toNat - 1) / 2 = 1) then
          ([], p.1.1.getD (p.2.2.getD 0 0) 0)
        else ((List.range ((p.2.1.toNat - 1) / 2 - 1)).map fun k =>
          let m := (p.2.1.toNat - 1) / 2
          let v := m - 1 - k
          let c0 := if m ≤ 2 * v then p.1.1.getD (p.2.2.getD (2 * v - m) 0) 0
            else p.1.2 + (m - 1 - 2 * v)
          let c1 := if m ≤ 2 * v + 1 then p.1.1.getD (p.2.2.getD (2 * v + 1 - m) 0) 0
            else p.1.2 + (m - 1 - (2 * v + 1))
          (if decide (p.2.1.toNat % 2 = 0) then Boolean.Op.or else Boolean.Op.and, [c0, c1]),
         p.1.2 + ((p.2.1.toNat - 1) / 2 - 2))) encP encRes :=
    ComputableInPolyTime.ite' hm0 hzeroRes h12
  have hcomb : ComputableInPolyTime
      (fun p : P => if decide (p.2.1.toNat = 0) then
        ([(.not, [p.1.1.getD (p.2.2.getD 0 0) 0])], p.1.2)
        else if decide ((p.2.1.toNat - 1) / 2 = 0) then
          ([(.const (!decide (p.2.1.toNat % 2 = 0)), [])], p.1.2)
        else if decide ((p.2.1.toNat - 1) / 2 = 1) then
          ([], p.1.1.getD (p.2.2.getD 0 0) 0)
        else ((List.range ((p.2.1.toNat - 1) / 2 - 1)).map fun k =>
          let m := (p.2.1.toNat - 1) / 2
          let v := m - 1 - k
          let c0 := if m ≤ 2 * v then p.1.1.getD (p.2.2.getD (2 * v - m) 0) 0
            else p.1.2 + (m - 1 - 2 * v)
          let c1 := if m ≤ 2 * v + 1 then p.1.1.getD (p.2.2.getD (2 * v + 1 - m) 0) 0
            else p.1.2 + (m - 1 - (2 * v + 1))
          (if decide (p.2.1.toNat % 2 = 0) then Boolean.Op.or else Boolean.Op.and, [c0, c1]),
         p.1.2 + ((p.2.1.toNat - 1) / 2 - 2))) encP encRes :=
    ComputableInPolyTime.ite' hisNot hnotRes h012
  refine computableInPolyTime_congr_fun hcomb fun ⟨⟨wm, ng⟩, ⟨op, ws⟩⟩ => ?_
  cases op with
  | not =>
    simp [expandUnboundedGateCode, Unbounded.Op.toNat]
  | and m =>
    have h1 : (2 * m + 1 - 1) / 2 = m := by omega
    have h2 : ¬ ((2 * m + 1) % 2 = 0) := by omega
    have h3 : 2 * m + 1 ≠ 0 := by omega
    dsimp only [expandUnboundedGateCode, Unbounded.Op.toNat]
    simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, h1, h2, decide_eq_true_eq]
    by_cases hm0 : m = 0
    · simp [hm0]
    · by_cases hm1 : m = 1
      · simp [hm1]
      · simp [hm0, hm1]
  | or m =>
    have h1 : (2 * m + 2 - 1) / 2 = m := by omega
    have h2 : (2 * m + 2) % 2 = 0 := by omega
    have h3 : 2 * m + 2 ≠ 0 := by omega
    dsimp only [expandUnboundedGateCode, Unbounded.Op.toNat]
    simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, h1, h2, decide_true,
      Bool.not_true, decide_eq_true_eq]

/-- Polynomial-time computability of `expandUnboundedCode` from `(n, code)` with `n` in unary. -/
private theorem computableInPolyTime_expandUnboundedCode :
    ComputableInPolyTime
      (fun p : ℕ × (List (Unbounded.Op × List ℕ) × List ℕ) => expandUnboundedCode p.1 p.2)
      (encPair encUnary (Circuit.encCode Unbounded.encOp)) Boolean.encCode := by
  let Inp := ℕ × (List (Unbounded.Op × List ℕ) × List ℕ)
  let encInp : Inp ↪ List Bool := encPair encUnary (Circuit.encCode Unbounded.encOp)
  let Acc := List (Boolean.Op × List ℕ) × List ℕ
  let encAcc : Acc ↪ List Bool := encPair (encList Boolean.encGate) (encList encNat)
  let step (n : ℕ) (acc : Acc) (g : Unbounded.Op × List ℕ) : Acc :=
    let res := expandUnboundedGateCode acc.2 (n + acc.1.length) g
    (acc.1 ++ res.1, acc.2 ++ [res.2])
  have hstep : ComputableInPolyTime (fun q : (ℕ × Acc) × (Unbounded.Op × List ℕ) =>
      step q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encAcc) (Circuit.encGate Unbounded.encOp)) encAcc := by
    let Q := (ℕ × Acc) × (Unbounded.Op × List ℕ)
    let encQ : Q ↪ List Bool := encPair (encPair encNat encAcc) (Circuit.encGate Unbounded.encOp)
    have hqn : ComputableInPolyTime (fun q : Q => q.1.1) encQ encNat :=
      (ComputableInPolyTime.fst encNat encAcc).comp (ComputableInPolyTime.fst _ _)
    have hqacc : ComputableInPolyTime (fun q : Q => q.1.2) encQ encAcc :=
      (ComputableInPolyTime.snd encNat encAcc).comp (ComputableInPolyTime.fst _ _)
    have hqgates : ComputableInPolyTime (fun q : Q => q.1.2.1) encQ (encList Boolean.encGate) :=
      hqacc.fst'
    have hqwm : ComputableInPolyTime (fun q : Q => q.1.2.2) encQ (encList encNat) :=
      hqacc.snd'
    have hqg : ComputableInPolyTime (fun q : Q => q.2) encQ (Circuit.encGate Unbounded.encOp) :=
      ComputableInPolyTime.snd _ _
    have hqng : ComputableInPolyTime (fun q : Q => q.1.1 + q.1.2.1.length) encQ encNat :=
      ComputableInPolyTime.binary_add' hqn
        (computableInPolyTime_unaryToNat.comp
          ((ComputableInPolyTime.length_list Boolean.encGate).comp hqgates))
    have hqpair : ComputableInPolyTime
        (fun q : Q => ((q.1.2.2, q.1.1 + q.1.2.1.length), q.2)) encQ
        (encPair (encPair (encList encNat) encNat) (Circuit.encGate Unbounded.encOp)) :=
      ComputableInPolyTime.prod (ComputableInPolyTime.prod hqwm hqng) hqg
    have hres : ComputableInPolyTime
        (fun q : Q => expandUnboundedGateCode q.1.2.2 (q.1.1 + q.1.2.1.length) q.2)
        encQ (encPair (encList Boolean.encGate) encNat) :=
      computableInPolyTime_expandUnboundedGateCode.comp hqpair
    exact ComputableInPolyTime.prod
      ((ComputableInPolyTime.listAppend Boolean.encGate).comp
        (ComputableInPolyTime.prod hqgates hres.fst'))
      ((ComputableInPolyTime.listAppend encNat).comp
        (ComputableInPolyTime.prod hqwm
          ((ComputableInPolyTime.cons encNat).comp
            (ComputableInPolyTime.prod hres.snd' (ComputableInPolyTime.const [])))))
  have hgate_len : ∀ (wm : List ℕ) (ng : ℕ) (g : Unbounded.Op × List ℕ),
      (expandUnboundedGateCode wm ng g).1.length ≤ g.1.toNat + 1 := by
    intro wm ng ⟨op, ws⟩
    cases op with
    | not => simp [expandUnboundedGateCode, Unbounded.Op.toNat]
    | and m =>
      simp only [expandUnboundedGateCode, Unbounded.Op.toNat]
      split_ifs
      · simp
      · simp
      · simp; omega
    | or m =>
      simp only [expandUnboundedGateCode, Unbounded.Op.toNat]
      split_ifs
      · simp
      · simp
      · simp; omega
  have hgate_enc_len : ∀ (wm : List ℕ) (ng M : ℕ) (g : Unbounded.Op × List ℕ),
      (∀ w ∈ wm, w ≤ M) → ng + g.1.toNat + 1 ≤ M →
      (∀ w ∈ (expandUnboundedGateCode wm ng g).1.flatMap Prod.snd, w ≤ M) ∧
      (expandUnboundedGateCode wm ng g).2 ≤ M := by
    intro wm ng M ⟨op, ws⟩ hwm hM
    have hfeed_le : ∀ i, wm.getD (ws.getD i 0) 0 ≤ M := fun i => by
      rw [List.getD_eq_getElem?_getD]
      cases h : wm[ws.getD i 0]? with
      | none => exact Nat.zero_le _
      | some w => exact hwm w (List.mem_of_getElem? h)
    cases op with
    | not =>
      simp only [expandUnboundedGateCode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_singleton]
      exact ⟨fun w hw => hw ▸ hfeed_le 0, by omega⟩
    | and m =>
      simp only [expandUnboundedGateCode, Unbounded.Op.toNat] at hM ⊢
      split_ifs with h0 h1
      · simp; omega
      · exact ⟨by simp, hfeed_le 0⟩
      · constructor
        · intro w hw
          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hw
          obtain ⟨⟨_, args⟩, ⟨k, hk, heq⟩, hmem⟩ := hw
          have hargs : args =
              [if m ≤ 2 * (m - 1 - k) then wm.getD (ws.getD (2 * (m - 1 - k) - m) 0) 0
                else ng + (m - 1 - 2 * (m - 1 - k)),
              if m ≤ 2 * (m - 1 - k) + 1 then wm.getD (ws.getD (2 * (m - 1 - k) + 1 - m) 0) 0
                else ng + (m - 1 - (2 * (m - 1 - k) + 1))] := (Prod.mk.inj heq).2.symm
          rw [hargs] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> split_ifs <;> first | exact hfeed_le _ | omega
        · omega
    | or m =>
      simp only [expandUnboundedGateCode, Unbounded.Op.toNat] at hM ⊢
      split_ifs with h0 h1
      · simp; omega
      · exact ⟨by simp, hfeed_le 0⟩
      · constructor
        · intro w hw
          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hw
          obtain ⟨⟨_, args⟩, ⟨k, hk, heq⟩, hmem⟩ := hw
          have hargs : args =
              [if m ≤ 2 * (m - 1 - k) then wm.getD (ws.getD (2 * (m - 1 - k) - m) 0) 0
                else ng + (m - 1 - 2 * (m - 1 - k)),
              if m ≤ 2 * (m - 1 - k) + 1 then wm.getD (ws.getD (2 * (m - 1 - k) + 1 - m) 0) 0
                else ng + (m - 1 - (2 * (m - 1 - k) + 1))] := (Prod.mk.inj heq).2.symm
          rw [hargs] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> split_ifs <;> first | exact hfeed_le _ | omega
        · omega
  have hgate_arity_le2 : ∀ (wm : List ℕ) (ng : ℕ) (g : Unbounded.Op × List ℕ),
      ∀ l ∈ (expandUnboundedGateCode wm ng g).1, l.2.length ≤ 2 := by
    intro wm ng ⟨op, ws⟩ l hl
    cases op with
    | not =>
      simp only [expandUnboundedGateCode, List.mem_singleton] at hl
      rw [hl]; simp
    | and m =>
      simp only [expandUnboundedGateCode] at hl
      split_ifs at hl
      · simp only [List.mem_singleton] at hl; rw [hl]; simp
      · simp at hl
      · simp only [List.mem_map] at hl
        obtain ⟨_, _, rfl⟩ := hl; simp
    | or m =>
      simp only [expandUnboundedGateCode] at hl
      split_ifs at hl
      · simp only [List.mem_singleton] at hl; rw [hl]; simp
      · simp at hl
      · simp only [List.mem_map] at hl
        obtain ⟨_, _, rfl⟩ := hl; simp
  have hsum_toNat : ∀ (gs : List (Unbounded.Op × List ℕ)),
      (gs.map fun g => g.1.toNat + 1).sum ≤
        (encList (Circuit.encGate Unbounded.encOp) gs).length := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
      have hlen : (Unbounded.encOp g.1).length = g.1.toNat := by
        simp [Unbounded.encOp, encUnary_apply]
      simp only [Circuit.encGate] at ih ⊢
      simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame,
        length_encPair, hlen]
      omega
  have hfold_bounds : ∀ (n : ℕ) (gs : List (Unbounded.Op × List ℕ)) (M : ℕ),
      n + (gs.map fun g => g.1.toNat + 1).sum + 1 ≤ M →
      let r := gs.foldl (step n) ([], List.range n)
      r.1.length ≤ (gs.map fun g => g.1.toNat + 1).sum ∧
      r.2.length = n + gs.length ∧
      (∀ w ∈ r.2, w ≤ M) ∧
      (∀ l ∈ r.1, l.2.length ≤ 2 ∧ ∀ w ∈ l.2, w ≤ M) := by
    intro n gs M hM
    induction gs using List.reverseRecOn with
    | nil =>
      refine ⟨le_rfl, by simp, fun w hw => ?_, fun _ h => by simp at h⟩
      simp only [List.foldl_nil, List.mem_range] at hw
      omega
    | append_singleton gs g ih =>
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at hM ⊢
      obtain ⟨hlen1, hlen2, hwm, hgates⟩ := ih (by omega)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [step]
      set acc := gs.foldl (step n) ([], List.range n)
      have hgl := hgate_len acc.2 (n + acc.1.length) g
      have hge := hgate_enc_len acc.2 (n + acc.1.length) M g hwm (by omega)
      have hga := hgate_arity_le2 acc.2 (n + acc.1.length) g
      refine ⟨by rw [List.length_append]; omega, by simp [hlen2, Nat.add_assoc], ?_, ?_⟩
      · intro w hw
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hwm w hw
        · exact hge.2
      · intro l hl
        simp only [List.mem_append] at hl
        rcases hl with hl | hl
        · exact hgates l hl
        · exact ⟨hga l hl, fun w hw => hge.1 w (List.mem_flatMap.mpr ⟨l, hl, hw⟩)⟩
  have henc_acc_le : ∀ (L : ℕ) (acc : Acc),
      acc.1.length ≤ L → acc.2.length ≤ L →
      (∀ w ∈ acc.2, w ≤ L) →
      (∀ l ∈ acc.1, l.2.length ≤ 2 ∧ ∀ w ∈ l.2, w ≤ L) →
      (encAcc acc).length ≤ 60 * (L + 1) ^ 2 := by
    intro L ⟨gs, wm⟩ hgs hwm hwm_val hgs_val
    have hnat_le : ∀ w ≤ L, (encNat w).length ≤ L + 1 := fun w hw => by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_self w).trans (by omega)
    have hwm_enc : (encList encNat wm).length ≤ (2 * L + 3) * wm.length := by
      clear hgs hgs_val
      induction wm with
      | nil => simp
      | cons w ws ih =>
        simp only [encList_cons, List.length_append, length_frame, List.length_cons]
        have hw := hnat_le w (hwm_val w (List.mem_cons_self ..))
        have hws_len : ws.length ≤ L := by simp only [List.length_cons] at hwm; omega
        have ih' := ih hws_len (fun u hu => hwm_val u (List.mem_cons_of_mem _ hu))
        nlinarith
    have hgs_enc : (encList Boolean.encGate gs).length ≤ (8 * L + 34) * gs.length := by
      clear hwm hwm_val hwm_enc
      induction gs with
      | nil => simp
      | cons g rest ih =>
        have ⟨hlen2, hvals⟩ := hgs_val g (List.mem_cons_self ..)
        have hop_len : (Boolean.encOp g.1).length ≤ 4 := by
          have h1 : (Boolean.encOp g.1).length = g.1.toNat := by
            simp [Boolean.encOp, encUnary_apply]
          rw [h1]
          cases g.1 with
          | const b => cases b <;> decide
          | not => decide
          | and => decide
          | or => decide
        have hargs_enc : (encList encNat g.2).length ≤ 2 * (2 * L + 3) := by
          rcases g with ⟨op, ws⟩
          match ws with
          | [] => simp
          | [a] =>
            have ha := hnat_le a (hvals a (by simp))
            simp only [encList_cons, encList_nil, List.append_nil, length_frame]
            omega
          | [a, b] =>
            have ha := hnat_le a (hvals a (by simp))
            have hb := hnat_le b (hvals b (by simp))
            simp only [encList_cons, encList_nil, List.append_nil, List.length_append, length_frame]
            omega
          | a :: b :: c :: _ => simp at hlen2
        simp only [encList_cons, List.length_append, length_frame, Boolean.encGate, Circuit.encGate,
          length_encPair, List.length_cons]
        have hrest_len : rest.length ≤ L := by simp only [List.length_cons] at hgs; omega
        have ih' := ih hrest_len (fun l hl => hgs_val l (List.mem_cons_of_mem _ hl))
        nlinarith
    have hpair_len : (encAcc (gs, wm)).length =
        2 * (encList Boolean.encGate gs).length + 1 + (encList encNat wm).length :=
      length_encPair (gs, wm)
    rw [hpair_len]
    nlinarith
  have hpar : ComputableInPolyTime (fun p : Inp => p.1) encInp encNat :=
    computableInPolyTime_unaryToNat.comp
      (ComputableInPolyTime.fst encUnary (Circuit.encCode Unbounded.encOp))
  have hlist : ComputableInPolyTime (fun p : Inp => p.2.1) encInp
      (encList (Circuit.encGate Unbounded.encOp)) :=
    (ComputableInPolyTime.snd encUnary (Circuit.encCode Unbounded.encOp)).fst'
  have hinit : ComputableInPolyTime (fun p : Inp => (([], List.range p.1) : Acc)) encInp encAcc :=
    ComputableInPolyTime.prod (ComputableInPolyTime.const [])
      (computableInPolyTime_rangeNat.comp
        (ComputableInPolyTime.fst encUnary (Circuit.encCode Unbounded.encOp)))
  have hfold : ComputableInPolyTime
      (fun p : Inp => p.2.1.foldl (step p.1) ([], List.range p.1)) encInp encAcc := by
    refine ComputableInPolyTime.foldlWith hpar hlist hinit hstep
      (B := fun p => 60 * ((encInp p).length + 1) ^ 2)
      (PolyBounded.of_forall_le 60 2 fun _ => le_rfl) fun p i hi => ?_
    rcases p with ⟨n, gs, outs⟩
    dsimp only
    have henc_len : (encInp (n, gs, outs)).length =
        2 * n + 1 + (2 * (encList (Circuit.encGate Unbounded.encOp) gs).length + 1 +
          (encList encNat outs).length) := by
      have hp1 := length_encPair (enc₁ := encUnary) (enc₂ := Circuit.encCode Unbounded.encOp)
        (n, (gs, outs))
      have hp2 := length_encPair (enc₁ := encList (Circuit.encGate Unbounded.encOp))
        (enc₂ := encList encNat) (gs, outs)
      have hun : (encUnary n).length = n := by simp [encUnary_apply]
      change (encPair encUnary (Circuit.encCode Unbounded.encOp) (n, (gs, outs))).length = _
      rw [hp1, hun]
      change 2 * n + 1 + (encPair (encList (Circuit.encGate Unbounded.encOp))
        (encList encNat) (gs, outs)).length = _
      rw [hp2]
    have hL1 : n + ((gs.take i).map fun g => g.1.toNat + 1).sum + 1 ≤
        (encInp (n, gs, outs)).length := by
      have htake_sum : ((gs.take i).map fun g => g.1.toNat + 1).sum ≤
          (gs.map fun g => g.1.toNat + 1).sum := by
        conv_rhs => rw [← List.take_append_drop i gs]
        rw [List.map_append, List.sum_append]
        exact Nat.le_add_right _ _
      have hs := hsum_toNat gs
      omega
    have hL2 : n + (gs.take i).length ≤ (encInp (n, gs, outs)).length := by
      have h1 : (gs.take i).length ≤ gs.length := by simp [List.length_take]
      have h2 := SizedListEncoding.length_le (encA := Circuit.encGate Unbounded.encOp)
        (encL := encList (Circuit.encGate Unbounded.encOp)) gs
      omega
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hfold_bounds n (gs.take i) (encInp (n, gs, outs)).length hL1
    exact henc_acc_le (encInp (n, gs, outs)).length _ (by omega) (by omega) hb3 hb4
  have houts : ComputableInPolyTime
      (fun p : Inp => p.2.2.map fun w =>
        (p.2.1.foldl (step p.1) ([], List.range p.1)).2.getD w 0)
      encInp (encList encNat) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.listGetD_binary 0
        (ComputableInPolyTime.fst (encList encNat) encNat)
        (ComputableInPolyTime.snd (encList encNat) encNat))
      hfold.snd'
      (ComputableInPolyTime.snd encUnary (Circuit.encCode Unbounded.encOp)).snd'
  exact ComputableInPolyTime.prod hfold.fst' houts

/-- **Uniform `AC^k ⊆ NC^(k+1)` (polynomial-time uniformity)**: replacing every unbounded-fan-in
gate by a heap-indexed balanced binary tree simulates `P`-uniform `AC^k` in `P`-uniform
`NC^(k + 1)`. -/
theorem PUniformAC_subset_PUniformNC_succ (k : ℕ) : PUniformAC k ⊆ PUniformNC (k + 1) := by
  rintro L ⟨c, C, hU, hC⟩
  let D (n : ℕ) : Circuit Boolean.signature n 1 := (C n).simulate unboundedOpToDeMorgan
  have hUD : IsPolyTimeUniform Boolean.encOp D :=
    computableInPolyTime_congr_fun
      (computableInPolyTime_expandUnboundedCode.comp
        (ComputableInPolyTime.prod (ComputableInPolyTime.id' (encIn := encUnary)) hU))
      fun n => (expandUnboundedCode_eq_code_simulate (C n)).symm
  obtain ⟨e, he⟩ := hU.polynomiallyBounded_encCode_length.exists_clog_le_mul_log
  refine ⟨c * (e + 1), D, hUD, fun n => ⟨?_, ?_⟩⟩
  · intro x
    have hsim := Circuit.eval_simulate (C n) unboundedOpToDeMorgan computes_unboundedOpToDeMorgan
    exact (congrFun hsim x).trans ((hC n).1 x)
  · have hstep : ∀ j : Fin (C n).size,
        (unboundedOpToDeMorgan ((C n).program.lines j).op).depth ≤
          (e + 1) * (Nat.log 2 n + 1) := by
      intro j
      have har := arity_le_length_encCode (C n) j
      have hclog : Nat.clog 2 ((C n).program.lines j).op.arity ≤ e * (Nat.log 2 n + 1) :=
        (Nat.clog_mono_right 2 har).trans (he n)
      have h1 : 1 ≤ Nat.log 2 n + 1 := Nat.le_add_left _ _
      exact (depth_unboundedOpToDeMorgan_le _).trans (max_le (by nlinarith) (by nlinarith))
    calc (D n).depth
        ≤ (C n).depthWith (fun op => (unboundedOpToDeMorgan op).depth) :=
            Circuit.depth_simulate_le (C n) unboundedOpToDeMorgan
      _ ≤ (e + 1) * (Nat.log 2 n + 1) * (C n).depth :=
            Circuit.depthWith_le_mul_depth (C n) hstep
      _ ≤ (e + 1) * (Nat.log 2 n + 1) * (c * (Nat.log 2 n + 1) ^ k) :=
            Nat.mul_le_mul_left _ (hC n).2
      _ = c * (e + 1) * (Nat.log 2 n + 1) ^ (k + 1) := by ring

/-- **Uniform `NC = AC` (polynomial-time uniformity)**: the polynomial-time uniform `NC` and `AC`
hierarchies have the same union. -/
theorem PUniformNCUnion_eq_PUniformACUnion : PUniformNCUnion = PUniformACUnion :=
  (Set.iUnion_mono PUniformNC_subset_PUniformAC).antisymm <| Set.iUnion_subset fun k =>
    (PUniformAC_subset_PUniformNC_succ k).trans (Set.subset_iUnion PUniformNC (k + 1))

end BoundedFanInSimulation

end Cslib.Logic.BoundedArithmetic
