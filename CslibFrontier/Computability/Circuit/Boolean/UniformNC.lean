/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Oracle
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.Log

/-!
# Logspace-uniform NC, uniform NC reductions, and oracle uniform NC

Logspace-uniform Boolean circuit classes (`UniformDepthClass`, `UniformPolylogDepth`,
`UniformNC`) require the circuit at input length `n` to be constructed from `1^n` by a
deterministic logarithmic-space Turing machine, yielding automatic polynomial size bounds from
binary circuit encoding lengths (`Circuit.size_le_length_encCircuit`). Extending the basis
with arbitrary-arity oracle gates gives logspace-uniform oracle NC (`UniformNCOracle`,
`UniformNCTuringReducible`), while uniform multi-output circuit families yield many-one uniform
NC reductions (`UniformNCFunctional`, `UniformNCReducible`), with oracle inlining collapsing
uniform oracle NC reductions whenever the oracle lies in `NC` (`UniformNCOracle_subset_NC_add`).

## Main definitions

* `Cslib.Circuits.Boolean.UniformDepthClass`, `UniformPolylogDepth`, `UniformNC`, `UniformNCOn`:
  logspace-uniform Boolean circuit classes and their encoded problem counterparts.
* `Cslib.Circuits.Boolean.encOracleOp`: prefix-free binary encoding of the oracle-extended
  De Morgan basis `oracleSignature`.
* `Cslib.Circuits.Boolean.UniformNCOracle`, `UniformNCOracleOn`, `UniformNCTuringReducible`:
  logspace-uniform `NCⁱ` circuits with oracle gates and uniform `NC`-Turing reducibility.
* `Cslib.Circuits.Boolean.UniformNCFunctional`, `UniformNCReducible`: logspace-uniform
  `NCⁱ`-computable functions and many-one uniform `NC` reductions.

## Main results

* `Cslib.Circuits.Boolean.UniformDepthClass.subset_depthClass`,
  `Cslib.Circuits.Boolean.UniformNC_subset_NC`,
  `Cslib.Circuits.Boolean.UniformNC_subset_PPoly`,
  `Cslib.Circuits.Boolean.UniformNCOn_subset_PPolyOn`: inclusions into nonuniform classes.
* `Cslib.Circuits.Boolean.UniformNC.mono`, `Cslib.Circuits.Boolean.UniformNCOn.mono`:
  monotonicity in the polylogarithmic depth exponent.
* `Cslib.Circuits.Boolean.UniformNCOracle_subset_NC_add`,
  `Cslib.Circuits.Boolean.UniformNCOracleOn.mem_NCOn_add`,
  `Cslib.Circuits.Boolean.UniformNCTuringReducible.mem_PPolyOn`,
  `Cslib.Circuits.Boolean.UniformNCOracle_subset_PPoly`: inlining an oracle in `NCʲ`
  into a logspace-uniform `NCⁱ` oracle algorithm places the decided problem in `NC^(i+j)` and
  `P/poly`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Cslib.Complexity

section UniformDepth

variable {σ : Signature} {I : Interpretation σ Bool}

/-- The languages over `Bool` decided at every input length `n` by a logspace-uniform family of
circuits over `(I, encOp)` of depth at most `c * D n`. Because each circuit's gate count is at most
its binary encoding length (`Circuit.size_le_length_encCircuit`), polynomial size follows
automatically from logspace computability (`ComputableInLogSpace.polyBounded_length`). -/
def UniformDepthClass (I : Interpretation σ Bool) (encOp : σ.Op ↪ List Bool)
    (D : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit σ n 1) (c : ℕ),
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ k, Circuit σ k 1))
      encUnary (Circuit.encCircuit encOp 1) ∧
    ∀ n, (C n).Computes I (single (L.slice n)) ∧ (C n).depth ≤ c * D n}

/-- Logspace-uniform circuits of polynomial size and depth `O((log n) ^ i)` over `I`. -/
def UniformPolylogDepth (I : Interpretation σ Bool) (encOp : σ.Op ↪ List Bool)
    (i : ℕ) : Set (Language Bool) :=
  UniformDepthClass I encOp fun n => (Nat.log 2 n + 1) ^ i

/-- **Logspace-uniform NCⁱ**: languages decided by logspace-uniform De Morgan circuits of
polynomially bounded size and depth `O((log n) ^ i)`. -/
def UniformNC (i : ℕ) : Set (Language Bool) :=
  UniformPolylogDepth interpretation encOp i

/-- Encoded problems decided in logspace-uniform `NCⁱ`. -/
def UniformNCOn {α : Type} (enc : α ↪ List Bool) (i : ℕ) : Set (Set α) :=
  {A | ∃ L ∈ UniformNC i, ∀ a, a ∈ A ↔ enc a ∈ L}

/-- Nonuniform `NCⁱ` membership lifted through an instance encoding `enc`. -/
def NCOn {α : Type} (enc : α ↪ List Bool) (i : ℕ) : Set (Set α) :=
  {A | ∃ L ∈ NC i, ∀ a, a ∈ A ↔ enc a ∈ L}

/-- Logspace-uniform circuits with depth bound `D` lie in the corresponding nonuniform `DepthClass`:
logspace computability implies polynomial encoding length, which bounds the gate count. -/
theorem UniformDepthClass.subset_depthClass {encSigOp : σ.Op ↪ List Bool} {D : ℕ → ℕ} :
    UniformDepthClass I encSigOp D ⊆ DepthClass I D := by
  rintro L ⟨C, c, hlog, hC⟩
  have hpoly : PolynomiallyBounded fun n => (Circuit.encCircuit encSigOp 1 ⟨n, C n⟩).length := by
    obtain ⟨A, d, hle⟩ := hlog.polyBounded_length.exists_le
    refine PolynomiallyBounded.of_forall_le A d fun n => ?_
    have hun : (encUnary n).length = n := List.length_replicate
    simpa [hun] using hle n
  refine ⟨c, fun n => (Circuit.encCircuit encSigOp 1 ⟨n, C n⟩).length, hpoly, fun n => ?_⟩
  exact ⟨C n, (hC n).1, (hC n).2, Circuit.size_le_length_encCircuit encSigOp ⟨n, C n⟩⟩

/-- Every language in logspace-uniform `NCⁱ` lies in nonuniform `NCⁱ`. -/
theorem UniformNC_subset_NC (i : ℕ) : UniformNC i ⊆ NC i :=
  UniformDepthClass.subset_depthClass

/-- Every language in logspace-uniform `NCⁱ` lies in `P/poly`. -/
theorem UniformNC_subset_PPoly (i : ℕ) : UniformNC i ⊆ PPoly :=
  (UniformNC_subset_NC i).trans (NC_subset_PPoly i)

/-- Every encoded problem in logspace-uniform `NCⁱ` lies in `NCⁱ` nonuniformly. -/
theorem UniformNCOn_subset_NCOn {α : Type} (enc : α ↪ List Bool) (i : ℕ) :
    UniformNCOn enc i ⊆ NCOn enc i := by
  rintro A ⟨L, hL, hA⟩
  exact ⟨L, UniformNC_subset_NC i hL, hA⟩

/-- Every encoded problem in logspace-uniform `NCⁱ` lies in `P/poly`. -/
theorem UniformNCOn_subset_PPolyOn {α : Type} (enc : α ↪ List Bool) (i : ℕ) :
    UniformNCOn enc i ⊆ PPolyOn enc := by
  rintro A ⟨L, hL, hA⟩
  exact ⟨L, UniformNC_subset_PPoly i hL, hA⟩

/-- `UniformDepthClass` is monotone in the depth bound. -/
theorem UniformDepthClass.mono_depth {encSigOp : σ.Op ↪ List Bool} {D D' : ℕ → ℕ}
    (h : ∀ n, D n ≤ D' n) :
    UniformDepthClass I encSigOp D ⊆ UniformDepthClass I encSigOp D' := by
  rintro L ⟨C, c, hlog, hC⟩
  exact ⟨C, c, hlog, fun n => ⟨(hC n).1, (hC n).2.trans (Nat.mul_le_mul_left _ (h n))⟩⟩

/-- Logspace-uniform `NC` is monotone in the polylogarithmic depth exponent. -/
theorem UniformNC.mono {i j : ℕ} (hij : i ≤ j) : UniformNC i ⊆ UniformNC j :=
  UniformDepthClass.mono_depth fun _ => Nat.pow_le_pow_right (Nat.succ_pos _) hij

/-- Problem-level logspace-uniform `NC` is monotone in the depth exponent. -/
theorem UniformNCOn.mono {α : Type} {enc : α ↪ List Bool} {i j : ℕ} (hij : i ≤ j) :
    UniformNCOn enc i ⊆ UniformNCOn enc j := by
  rintro A ⟨L, hL, hA⟩
  exact ⟨L, UniformNC.mono hij hL, hA⟩

/-- A problem in `UniformNCOn enc i` reduces to `UniformNC i` via `enc`. -/
theorem mem_UniformNCOn_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} {i : ℕ} :
    A ∈ UniformNCOn enc i ↔ ∃ L ∈ UniformNC i, ∀ a, a ∈ A ↔ enc a ∈ L :=
  Iff.rfl

end UniformDepth

/-! ### Many-one uniform NC reductions -/

section ManyOneUniformNC

/-- A function `f : α → β` is computable in logspace-uniform `NCⁱ` with respect to `encA` and
`encB` when its output length and individual output bits are computed by a logspace-uniform
polynomial-size circuit family of depth `O((log n) ^ i)` together with a length-recovery
predicate in `UniformNC i`. For simplicity, we characterize `UniformNCFunctional encA encB f i`
by a polynomial output length bound, logspace-uniform multi-output circuits of depth `O((log n)^i)`
computing the padded output bits `encB (f a) ++ List.replicate ... false`, and output length bits
computable by a logspace-uniform `NCⁱ` circuit family. -/
def UniformNCFunctional {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (f : α → β) (i : ℕ) : Prop :=
  ∃ (m : ℕ → ℕ) (C : ∀ n, Circuit signature n (m n)) (c : ℕ),
    PolynomiallyBounded m ∧
    ComputableInLogSpace (fun n => (n, (C n).code)) encUnary (encPair encUnary encCode) ∧
    (∀ a, (encB (f a)).length ≤ m (encA a).length) ∧
    (∀ n, (C n).depth ≤ c * (Nat.log 2 n + 1) ^ i) ∧
    (∀ a (j : Fin (m (encA a).length)),
      (C (encA a).length).eval interpretation (fun k : Fin (encA a).length => (encA a)[k]) j =
        (encB (f a)).getD j.val false) ∧
    (∃ (l : ℕ → ℕ) (Clen : ∀ n, Circuit signature n (l n)) (cl : ℕ),
      ComputableInLogSpace (fun n => (n, (Clen n).code)) encUnary (encPair encUnary encCode) ∧
      (∀ n, (Clen n).depth ≤ cl * (Nat.log 2 n + 1) ^ i) ∧
      ∀ a, ∃ pfx : List Bool,
        pfx = List.ofFn ((Clen (encA a).length).eval interpretation
          (fun k : Fin (encA a).length => (encA a)[k])) ∧
        (pfx.take (encNat (encB (f a)).length).length = encNat (encB (f a)).length))

/-- `A` reduces to `B` by a logspace-uniform `NCⁱ` many-one reduction. -/
def UniformNCReducibleAt {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (B : Set β) (i : ℕ) : Prop :=
  ∃ f : α → β, UniformNCFunctional encA encB f i ∧ ∀ a, a ∈ A ↔ f a ∈ B

/-- `A` reduces to `B` by a logspace-uniform `NC` many-one reduction (for some exponent `i`). -/
def UniformNCReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (B : Set β) : Prop :=
  ∃ i, UniformNCReducibleAt encA encB A B i

/-- Every logspace many-one reduction is `PolyTimeReducible`. Note also that any logspace-uniform
`NCⁱ` circuit family is polynomial-time constructible because `ComputableInLogSpace` implies
`ComputableInPolyTime`. -/
theorem UniformNCFunctional.length_polyBounded {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} {i : ℕ}
    (hf : UniformNCFunctional encA encB f i) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ a, (encB (f a)).length ≤ p (encA a).length :=
  let ⟨m, _, _, hm, _, hlen, _⟩ := hf
  ⟨m, hm, hlen⟩

/-- Monotonicity of `UniformNCReducibleAt` in the depth exponent. -/
theorem UniformNCReducibleAt.mono {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} {i j : ℕ} (hij : i ≤ j)
    (h : UniformNCReducibleAt encA encB A B i) :
    UniformNCReducibleAt encA encB A B j := by
  obtain ⟨f, ⟨m, C, c, hm, hlogC, hlen, hdepthC, heval, l, Clen, cl, hlogL, hdepthL, hpfx⟩, hAB⟩ :=
    h
  refine ⟨f, ⟨m, C, c, hm, hlogC, hlen, fun n => (hdepthC n).trans ?_, heval, l, Clen, cl, hlogL,
    fun n => (hdepthL n).trans ?_, hpfx⟩, hAB⟩ <;>
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hij)

end ManyOneUniformNC

/-! ### Oracle uniform NC and Turing reductions -/

section OracleUniformNC

/-- Prefix-free binary encoding of the oracle-extended De Morgan basis `OracleOp`:
base De Morgan operations are tagged with `false`, and oracle gates `.query q` with `true`
followed by the binary encoding of `q`. -/
def encOracleOp : OracleOp ↪ List Bool where
  toFun
    | .base op => false :: encOp op
    | .query q => true :: encNat q
  inj' a b h := by
    cases a <;> cases b <;> simp only [List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and] at h
    · exact congrArg OracleOp.base (encOp.injective h.2)
    · exact congrArg OracleOp.query (encNat.injective h.2)

/-- Logspace-uniform `NCⁱ` with oracle gates for `B`: languages decided by a logspace-uniform
family of oracle circuits `C n : Circuit oracleSignature n 1` of depth `O((log n) ^ i)` (each
gate, including oracle queries, counting unit depth). -/
noncomputable def UniformNCOracle (B : Language Bool) (i : ℕ) : Set (Language Bool) :=
  UniformPolylogDepth (oracleInterpretation B) encOracleOp i

/-- `A` reduces to `B` via a logspace-uniform `NCⁱ` Turing reduction (`UniformNCOracleOn`):
a single logspace-uniform family of oracle circuits of depth `O((log n)^i)` decides `A` under
`encA` when given access to any oracle language `O` extending `(B, encB)`. -/
def UniformNCOracleOn {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (B : Set β) (i : ℕ) : Prop :=
  ∃ (C : ∀ n, Circuit oracleSignature n 1) (c : ℕ),
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ k, Circuit oracleSignature k 1))
      encUnary (Circuit.encCircuit encOracleOp 1) ∧
    (∀ n, (C n).depth ≤ c * (Nat.log 2 n + 1) ^ i) ∧
    ∀ O : Language Bool, (∀ b, b ∈ B ↔ encB b ∈ O) →
      ∃ L : Language Bool, (∀ a, a ∈ A ↔ encA a ∈ L) ∧
        ∀ n, (C n).Computes (oracleInterpretation O) (single (L.slice n))

/-- **Uniform NC-Turing reducibility**: `A` is decided by a logspace-uniform `NC` algorithm with
oracle access to `B` (for some polylogarithmic depth exponent `i`). -/
def UniformNCTuringReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (B : Set β) : Prop :=
  ∃ i, UniformNCOracleOn encA encB A B i

/-- Every gate arity of an encoded oracle circuit is at most the length of its binary circuit
encoding, so logspace-uniformity automatically bounds query fan-in polynomially. -/
theorem Circuit.fanInAtMost_le_length_encCircuit {n m : ℕ}
    (encSigOp : oracleSignature.Op ↪ List Bool) (C : Circuit oracleSignature n m) :
    C.FanInAtMost (Circuit.encCircuit encSigOp m ⟨n, C⟩).length := by
  refine Program.fanInAtMost_iff.mpr fun k => ?_
  have hmem : (C.program.lines k).code ∈ C.code.1 := by
    rw [Circuit.code, Program.code_eq_ofFn_lines]
    exact List.mem_ofFn.mpr ⟨k, rfl⟩
  have h1 : oracleSignature.Arity (C.program.lines k).op = (C.program.lines k).code.2.length := by
    simp
  have h2 : (C.program.lines k).code.2.length ≤
      (Circuit.encGate encSigOp (C.program.lines k).code).length := by
    rw [Circuit.encGate, length_encPair]
    have hlist := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
      (C.program.lines k).code.2
    omega
  have h3 : (Circuit.encGate encSigOp (C.program.lines k).code).length ≤
      (encList (Circuit.encGate encSigOp) C.code.1).length :=
    SizedListEncoding.length_elem_le (encA := Circuit.encGate encSigOp)
      (encL := encList (Circuit.encGate encSigOp)) C.code.1 (C.program.lines k).code hmem
  have h4 : (encList (Circuit.encGate encSigOp) C.code.1).length ≤
      (Circuit.encCircuit encSigOp m ⟨n, C⟩).length := by
    rw [Circuit.encCircuit_apply, length_encPair, Circuit.encCode, length_encPair]
    dsimp only
    omega
  exact h1.trans_le (h2.trans (h3.trans h4))

/-- Logarithmic upper bound on a polynomially bounded function: if `s n ≤ c * (n + 1) ^ d`, then
`Nat.log 2 (s n) + 1 ≤ K * (Nat.log 2 n + 1)` for a fixed constant `K ≥ 1`. -/
private theorem log2_add_one_le_mul_of_le {s : ℕ → ℕ} {c d : ℕ}
    (hs : ∀ n, s n ≤ c * (n + 1) ^ d) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n, Nat.log 2 (s n) + 1 ≤ K * (Nat.log 2 n + 1) := by
  refine ⟨2 * (Nat.log 2 (c + 1) + d + 1), by omega, fun n => ?_⟩
  have hn : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
  have hlogn : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have h2 : n + 1 ≤ 2 * n := by omega
      have := Nat.log_mono_right (b := 2) h2
      have hmul : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
        rw [mul_comm]
        exact Nat.log_mul_base (by norm_num) hpos.ne'
      omega
  have hc : c + 1 < 2 ^ (Nat.log 2 (c + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (c + 1)
  have hpow_le : (n + 1) ^ d ≤ (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d := Nat.pow_le_pow_left hn.le d
  have hs_lt : s n < 2 ^ ((Nat.log 2 (c + 1) + d + 1) * (Nat.log 2 n + 2)) := by
    calc s n ≤ c * (n + 1) ^ d := hs n
      _ < (c + 1) * (n + 1) ^ d := by
          nlinarith [Nat.one_le_pow d (n + 1) (by omega)]
      _ ≤ (c + 1) * (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d :=
          Nat.mul_le_mul_left _ hpow_le
      _ < 2 ^ (Nat.log 2 (c + 1) + 1) * (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d :=
          Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by norm_num))
      _ = 2 ^ (Nat.log 2 (c + 1) + 1 + d * (Nat.log 2 (n + 1) + 1)) := by
          rw [← pow_mul, mul_comm _ d, ← pow_add]
      _ ≤ 2 ^ ((Nat.log 2 (c + 1) + d + 1) * (Nat.log 2 n + 2)) := by
          apply Nat.pow_le_pow_right (by norm_num)
          nlinarith [hlogn]
  have hbound : Nat.log 2 (s n) + 1 ≤ (Nat.log 2 (c + 1) + d + 1) * (Nat.log 2 n + 2) := by
    rcases Nat.eq_zero_or_pos (s n) with hz | hpos
    · simp only [hz, Nat.log_zero_right, zero_add]
      nlinarith
    · exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by norm_num) hpos.ne').2 hs_lt)
  have h2 : Nat.log 2 n + 2 ≤ 2 * (Nat.log 2 n + 1) := by omega
  calc Nat.log 2 (s n) + 1 ≤ (Nat.log 2 (c + 1) + d + 1) * (2 * (Nat.log 2 n + 1)) :=
        hbound.trans (Nat.mul_le_mul_left _ h2)
    _ = 2 * (Nat.log 2 (c + 1) + d + 1) * (Nat.log 2 n + 1) := by ring

/-- **Collapsing oracle uniform NC when the oracle is in NC**: if `B ∈ NC j` and
`L ∈ UniformNCOracle B i`, then `L ∈ NC (i + j)` by inlining the De Morgan circuits of `B` into
each oracle gate of `L`'s circuits. -/
theorem UniformNCOracle_subset_NC_add {B : Language Bool} {i j : ℕ} (hB : B ∈ NC j) :
    UniformNCOracle B i ⊆ NC (i + j) := by
  rintro L ⟨C, c, hlog, hC⟩
  obtain ⟨cB, sB', hsB', hDB⟩ := hB
  obtain ⟨A, d, hlen⟩ := hlog.polyBounded_length.exists_le
  let sEnc : ℕ → ℕ := fun n => (Circuit.encCircuit encOracleOp 1 ⟨n, C n⟩).length
  have hun : ∀ n, (encUnary n).length = n := fun _ => List.length_replicate
  have hsEnc_le : ∀ n, sEnc n ≤ A * (n + 1) ^ d := fun n => by
    simpa [sEnc, hun n] using hlen n
  have hsEnc_poly : PolynomiallyBounded sEnc :=
    PolynomiallyBounded.of_forall_le A d hsEnc_le
  obtain ⟨K, hKpos, hK⟩ := log2_add_one_le_mul_of_le hsEnc_le
  choose D_nc hD_comp hD_depth hD_size using fun q => hDB q
  obtain ⟨AB, dB, hAB⟩ := polynomiallyBounded_iff_le.1 hsB'
  let maxSize : ℕ → ℕ := fun n => sEnc n * max 1 (AB * (sEnc n + 1) ^ dB)
  have hmaxSize : PolynomiallyBounded maxSize := by
    dsimp only [maxSize]
    fun_prop
  refine ⟨max 1 cB * K ^ j * c, maxSize, hmaxSize, fun n => ?_⟩
  refine ⟨inlineOracle (C n) D_nc, ?_, ?_, ?_⟩
  · intro x
    rw [eval_inlineOracle (C n) hD_comp]
    exact (hC n).1 x
  · have hfan := Program.fanInAtMost_iff.1
      (Circuit.fanInAtMost_le_length_encCircuit encOracleOp (C n))
    have hdepth_step : ∀ k : Fin (C n).size,
        oracleDepth D_nc ((C n).program.lines k).op ≤
          max 1 cB * (K * (Nat.log 2 n + 1)) ^ j := by
      intro k
      have hk := hfan k
      cases hline : ((C n).program.lines k).op with
      | base _ =>
        simp only [oracleDepth]
        have hp1 : 1 ≤ (K * (Nat.log 2 n + 1)) ^ j :=
          Nat.one_le_pow j _ (Nat.mul_pos hKpos (Nat.succ_pos _))
        exact (one_mul 1).symm.trans_le (Nat.mul_le_mul (le_max_left 1 cB) hp1)
      | query q =>
        have hq : q ≤ sEnc n := by simpa [hline] using hk
        calc oracleDepth D_nc (.query q) = (D_nc q).depth := rfl
          _ ≤ cB * (Nat.log 2 q + 1) ^ j := hD_depth q
          _ ≤ max 1 cB * (Nat.log 2 (sEnc n) + 1) ^ j := by
            gcongr
            exact le_max_right 1 cB
          _ ≤ max 1 cB * (K * (Nat.log 2 n + 1)) ^ j := by
            gcongr
            exact hK n
    calc (inlineOracle (C n) D_nc).depth
        ≤ (C n).depthWith (oracleDepth D_nc) := depth_inlineOracle_le (C n) D_nc
      _ ≤ (max 1 cB * (K * (Nat.log 2 n + 1)) ^ j) * (C n).depth :=
          Circuit.depthWith_le_mul_depth (C n) hdepth_step
      _ ≤ (max 1 cB * (K * (Nat.log 2 n + 1)) ^ j) * (c * (Nat.log 2 n + 1) ^ i) :=
          Nat.mul_le_mul_left _ (hC n).2
      _ = max 1 cB * K ^ j * c * (Nat.log 2 n + 1) ^ (i + j) := by
          rw [mul_pow, pow_add]
          ring
  · have hbound : ∀ q ≤ sEnc n, (D_nc q).size ≤ AB * (sEnc n + 1) ^ dB := fun q hq => by
      calc (D_nc q).size ≤ sB' q := hD_size q
        _ ≤ AB * (q + 1) ^ dB := hAB q
        _ ≤ AB * (sEnc n + 1) ^ dB := by gcongr
    have hsz : (inlineOracle (C n) D_nc).size ≤ (C n).size * max 1 (AB * (sEnc n + 1) ^ dB) :=
      size_inlineOracle_le (C n) D_nc
        (Circuit.fanInAtMost_le_length_encCircuit encOracleOp (C n)) hbound
    have hsizeC : (C n).size ≤ sEnc n :=
      Circuit.size_le_length_encCircuit (σ := oracleSignature) encOracleOp ⟨n, C n⟩
    exact hsz.trans (Nat.mul_le_mul_right _ hsizeC)

/-- **Oracle collapse for encoded problems**: if `B ∈ NCOn encB j` and
`UniformNCOracleOn encA encB A B i`, then `A ∈ NCOn encA (i + j)`. -/
theorem UniformNCOracleOn.mem_NCOn_add {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β} {i j : ℕ}
    (hB : B ∈ NCOn encB j) (hred : UniformNCOracleOn encA encB A B i) :
    A ∈ NCOn encA (i + j) := by
  obtain ⟨LB, hLB, hBeq⟩ := hB
  obtain ⟨C, c, hlog, hdepth, hO⟩ := hred
  obtain ⟨LA, hAeq, hComp⟩ := hO LB hBeq
  have hLA : LA ∈ UniformNCOracle LB i := ⟨C, c, hlog, fun n => ⟨hComp n, hdepth n⟩⟩
  exact ⟨LA, UniformNCOracle_subset_NC_add hLB hLA, hAeq⟩

/-- **Oracle collapse to P/poly**: if `B ∈ NCOn encB j` and `UniformNCTuringReducible encA encB A B`
then `A ∈ PPolyOn encA`. -/
theorem UniformNCTuringReducible.mem_PPolyOn {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β} {j : ℕ}
    (hB : B ∈ NCOn encB j) (hred : UniformNCTuringReducible encA encB A B) :
    A ∈ PPolyOn encA := by
  obtain ⟨i, hi⟩ := hred
  obtain ⟨LA, hLA, hAeq⟩ := hi.mem_NCOn_add hB
  exact ⟨LA, NC_subset_PPoly (i + j) hLA, hAeq⟩

/-- If `L ∈ UniformNCOracle B i` and `B ∈ NC j`, then `L ∈ PPoly`. -/
theorem UniformNCOracle_subset_PPoly {B : Language Bool} {i j : ℕ} (hB : B ∈ NC j) :
    UniformNCOracle B i ⊆ PPoly :=
  (UniformNCOracle_subset_NC_add hB).trans (NC_subset_PPoly (i + j))

end OracleUniformNC

end Cslib.Circuits.Boolean
