module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import CslibFrontier.Computability.Circuit.Monotone.Encoding
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Range Avoidance for Multi-Output Boolean and Monotone Circuits

This module defines the range-avoidance problem (`Avoid`) for multi-output circuits over arbitrary
finite Boolean bases, together with deterministic polynomial-time (`FP`) and oracle (`FP^NP`)
solvability predicates, constant-locality classes (`NC⁰_k` and `Mon-NC⁰_k`), and the exact
`2n`-input De Morgan dual-rail translation from general Boolean circuits to monotone circuits.

The dual-rail construction `dualRail2n` maps any `n`-input, `m`-output De Morgan Boolean circuit
of size `s` and locality `k` to a `2n`-input, `m`-output monotone circuit of size `2s` and
locality at most `2k` whose range contains the range of the original circuit. Consequently,
solving range avoidance in deterministic polynomial time for monotone circuits at stretch `m > n`
implies solving range avoidance in deterministic polynomial time for general Boolean circuits at
stretch `m > 2n` (and analogously reduces `NC⁰_k` range avoidance to `Mon-NC⁰_{2k}` range
avoidance).

## Main definitions

* `CslibFrontier.Circuits.RangeAvoidance.MultiCircuit`, `encMultiCircuit`: sigma-typed multi-output
  circuits and their binary encoding `(n, m, code)`.
* `CslibFrontier.Circuits.RangeAvoidance.AvoidsRange`, `SolvesAvoidOn`, `SolvesAvoidInFPNPOn`:
  range-avoidance witnesses and polynomial-time / `FP^NP` solvability predicates.
* `CslibFrontier.Circuits.RangeAvoidance.IsNC0`, `IsMonNC0`: constant-locality circuit predicates.
* `CslibFrontier.Circuits.RangeAvoidance.dualRail2n`, `dualRailMulti`: `2n`-input monotone
  dual-rail circuit construction.

## Main results

* `CslibFrontier.Circuits.RangeAvoidance.eval_dualRail2n`, `avoidsRange_of_dualRail2n`: semantic
  simulation and range inclusion `Range(C) ⊆ Range(dualRail2n C)`.
* `CslibFrontier.Circuits.RangeAvoidance.isMonNC0_dualRail2n`: locality bound
  `IsNC0 k C → IsMonNC0 (2 * k) (dualRail2n C)`.
* `CslibFrontier.Circuits.RangeAvoidance.computableInPolyTime_dualRailMulti`: deterministic
  polynomial-time computability of the dual-rail translation.
* `CslibFrontier.Circuits.RangeAvoidance.monotone_to_general_avoid_reduction`,
  `monotone_to_general_nc0_avoid_reduction`: polynomial-time reductions from general Boolean range
  avoidance (`m > 2n`) to monotone range avoidance (`m > n`).
-/

public section

namespace CslibFrontier.Circuits.RangeAvoidance

open Cslib Cslib.Circuits Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Multi-Output Circuits, Binary Encodings, and Range Avoidance -/

/-- A multi-output circuit over signature `σ` with arbitrary input count `n` and output count
`m`. -/
abbrev MultiCircuit (σ : Signature) : Type _ :=
  Σ n m : ℕ, Circuit σ n m

/-- A multi-output De Morgan Boolean circuit. -/
abbrev MultiBooleanCircuit : Type :=
  MultiCircuit Boolean.signature

/-- A multi-output monotone Boolean circuit. -/
abbrev MultiMonotoneCircuit : Type :=
  MultiCircuit Monotone.signature

/-- Binary encoding of a multi-output circuit `(n, m, c)` over signature `σ`: input count `n` in
unary, output count `m` in unary, followed by the serialized circuit code `Circuit.encCode`. -/
@[expose]
def encMultiCircuit {σ : Signature} (encOp : σ.Op ↪ List Bool) :
    MultiCircuit σ ↪ List Bool :=
  encSigma encUnary fun n =>
    encSigma encUnary fun m =>
      (⟨Circuit.code, Circuit.code_injective⟩ : Circuit σ n m ↪ _).trans (Circuit.encCode encOp)

/-- Unfolding formula for `encMultiCircuit`. -/
theorem encMultiCircuit_apply {σ : Signature} (encOp : σ.Op ↪ List Bool) (c : MultiCircuit σ) :
    encMultiCircuit encOp c =
      encPair encUnary (encPair encUnary (Circuit.encCode encOp)) (c.1, (c.2.1, c.2.2.code)) :=
  rfl

/-- The encoding length of a multi-output circuit is at least its input count `n`. -/
theorem fst_le_length_encMultiCircuit {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (c : MultiCircuit σ) :
    c.1 ≤ (encMultiCircuit encOp c).length := by
  rw [encMultiCircuit_apply, length_encPair]
  enc_len

/-- The encoding length of a multi-output circuit is at least its output count `m`. -/
theorem snd_fst_le_length_encMultiCircuit {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (c : MultiCircuit σ) :
    c.2.1 ≤ (encMultiCircuit encOp c).length := by
  rw [encMultiCircuit_apply, length_encPair, length_encPair]
  enc_len

/-- The encoding length of a multi-output circuit is at least its gate count. -/
theorem size_le_length_encMultiCircuit {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (c : MultiCircuit σ) :
    c.2.2.size ≤ (encMultiCircuit encOp c).length := by
  have h1 : c.2.2.code.1.length ≤ (encList (Circuit.encGate encOp) c.2.2.code.1).length :=
    SizedListEncoding.length_le
      (encA := Circuit.encGate encOp) (encL := encList (Circuit.encGate encOp)) _
  rw [Circuit.length_code_fst] at h1
  rw [encMultiCircuit_apply, length_encPair, length_encPair, Circuit.encCode, length_encPair]
  dsimp only
  omega

/-- Reading an encoded multi-output circuit as `(n, (m, code))` is polynomial-time. -/
theorem computableInPolyTime_multiCircuit_view {σ : Signature} (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime (fun c : MultiCircuit σ => (c.1, (c.2.1, c.2.2.code)))
      (encMultiCircuit encOp)
      (encPair encUnary (encPair encUnary (Circuit.encCode encOp))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- A Boolean vector `y : Fin m → Bool` avoids the range of circuit `c`. -/
@[expose]
def AvoidsRangeVec {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (I : Interpretation σ Bool)
    (y : Fin m → Bool) : Prop :=
  ∀ x : Fin n → Bool, c.eval I x ≠ y

/-- A bitstring `y : List Bool` avoids the range of circuit `c` when it has length `m` and is not
equal to `List.ofFn (c.eval I x)` for any input `x`. -/
@[expose]
def AvoidsRange {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (I : Interpretation σ Bool)
    (y : List Bool) : Prop :=
  y.length = m ∧ ∀ x : Fin n → Bool, List.ofFn (c.eval I x) ≠ y

/-- Equivalence between list-valued and vector-valued range avoidance. -/
theorem avoidsRange_ofFn_iff {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (I : Interpretation σ Bool) (y : Fin m → Bool) :
    AvoidsRange c I (List.ofFn y) ↔ AvoidsRangeVec c I y := by
  constructor
  · rintro ⟨-, h⟩ x hx
    exact h x (congrArg List.ofFn hx)
  · intro h
    refine ⟨List.length_ofFn, fun x hx => h x ?_⟩
    exact List.ofFn_injective hx

/-- A deterministic polynomial-time algorithm solves range avoidance on all circuits satisfying
`P`. -/
@[expose]
def SolvesAvoidOn {σ : Signature} (P : MultiCircuit σ → Prop) (I : Interpretation σ Bool)
    (encOp : σ.Op ↪ List Bool) : Prop :=
  ∃ alg : MultiCircuit σ → List Bool,
    ComputableInPolyTime alg (encMultiCircuit encOp) encBits ∧
      ∀ c, P c → AvoidsRange c.2.2 I (alg c)

/-- An `FP^NP` oracle algorithm solves range avoidance on all circuits satisfying `P`. -/
@[expose]
def SolvesAvoidInFPNPOn {σ : Signature} (P : MultiCircuit σ → Prop) (I : Interpretation σ Bool)
    (encOp : σ.Op ↪ List Bool) : Prop :=
  ∃ A : Set (List Bool), A ∈ Cslib.Complexity.NP encBits ∧
    ∃ alg : MultiCircuit σ → List Bool,
      Cslib.Complexity.ComputableInPolyTimeWithOracle A alg (encMultiCircuit encOp) encBits ∧
        ∀ c, P c → AvoidsRange c.2.2 I (alg c)

/-- Every deterministic polynomial-time range-avoidance solver is also an `FP^NP` solver. -/
theorem SolvesAvoidOn.toFPNP {σ : Signature} {P : MultiCircuit σ → Prop}
    {I : Interpretation σ Bool} {encOp : σ.Op ↪ List Bool}
    (h : SolvesAvoidOn P I encOp) :
    SolvesAvoidInFPNPOn P I encOp := by
  obtain ⟨alg, halg, hspec⟩ := h
  have hemp : (∅ : Set (List Bool)) ∈ Cslib.Complexity.NP encBits :=
    ⟨0, fun _ => false, ComputableInPolyTime.const false, fun _ => by simp⟩
  exact ⟨∅, hemp, alg, halg.computableInPolyTimeWithOracle ∅, hspec⟩

/-- A De Morgan Boolean circuit belongs to `NC⁰_k` when every output depends on at most `k` input
wires. -/
@[expose]
def IsNC0 (k : ℕ) {n m : ℕ} (c : Circuit Boolean.signature n m) : Prop :=
  ∀ j : Fin m, #(c.program.wireSupport (c.outputs j)) ≤ k

/-- A monotone Boolean circuit belongs to `Mon-NC⁰_k` when every output depends on at most `k`
input wires. -/
@[expose]
def IsMonNC0 (k : ℕ) {n m : ℕ} (c : Circuit Monotone.signature n m) : Prop :=
  ∀ j : Fin m, #(c.program.wireSupport (c.outputs j)) ≤ k

/-! ### 2. Exact `2n`-Input Monotone Dual-Rail Translation -/

/-- Dual-rail wire index on `2 * n` inputs: wire `w` is carried positively by `2 * w` and
negatively by `2 * w + 1`. -/
@[expose]
def railWire2n (pos : Bool) (w : ℕ) : ℕ :=
  2 * w + if pos then 0 else 1

/-- Dual-rail input list for `x`: `[x 0, !x 0, x 1, !x 1, …]` of length `2 * x.length`. -/
@[expose]
def railBits2n (x : List Bool) : List Bool :=
  x.flatMap fun b => [b, !b]

/-- Length of `railBits2n x` is `2 * x.length`. -/
@[simp]
theorem length_railBits2n (x : List Bool) : (railBits2n x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [railBits2n] at ih ⊢; omega

/-- Appending one bit to `railBits2n`. -/
theorem railBits2n_append (x : List Bool) (v : Bool) :
    railBits2n (x ++ [v]) = railBits2n x ++ [v, !v] := by
  simp [railBits2n]

private theorem getD_railBits2n_pair (x : List Bool) {w : ℕ} (hw : w < x.length) :
    (railBits2n x).getD (2 * w) false = x.getD w false ∧
      (railBits2n x).getD (2 * w + 1) false = !x.getD w false := by
  induction x generalizing w with
  | nil => simp at hw
  | cons b x ih =>
    rcases w with _ | w
    · simp [railBits2n]
    · have hmul : 2 * (w + 1) = 2 * w + 1 + 1 := by omega
      rw [railBits2n, List.flatMap_cons, hmul]
      simpa [railBits2n, List.getD_cons_succ] using ih (by simpa using hw)

/-- Positive rail lookup in `railBits2n`. -/
theorem getD_railBits2n_true (x : List Bool) {w : ℕ} (hw : w < x.length) :
    (railBits2n x).getD (railWire2n true w) false = x.getD w false :=
  (getD_railBits2n_pair x hw).1

/-- Negative rail lookup in `railBits2n`. -/
theorem getD_railBits2n_false (x : List Bool) {w : ℕ} (hw : w < x.length) :
    (railBits2n x).getD (railWire2n false w) false = !x.getD w false :=
  (getD_railBits2n_pair x hw).2

/-- The two monotone gates translating one De Morgan gate on `2 * n` inputs. -/
@[expose]
def dualGates2n (g : Boolean.Op × List ℕ) : List (Monotone.Op × List ℕ) :=
  match g.1 with
  | .const b => [(.const b, []), (.const (!b), [])]
  | .not =>
      [(.or, [railWire2n false (g.2.getD 0 0), railWire2n false (g.2.getD 0 0)]),
        (.or, [railWire2n true (g.2.getD 0 0), railWire2n true (g.2.getD 0 0)])]
  | .and =>
      [(.and, [railWire2n true (g.2.getD 0 0), railWire2n true (g.2.getD 1 0)]),
        (.or, [railWire2n false (g.2.getD 0 0), railWire2n false (g.2.getD 1 0)])]
  | .or =>
      [(.or, [railWire2n true (g.2.getD 0 0), railWire2n true (g.2.getD 1 0)]),
        (.and, [railWire2n false (g.2.getD 0 0), railWire2n false (g.2.getD 1 0)])]

/-- Every De Morgan gate translates to `2` monotone gates. -/
@[simp]
theorem length_dualGates2n (g : Boolean.Op × List ℕ) : (dualGates2n g).length = 2 := by
  rcases g with ⟨_ | _ | _ | _, _⟩ <;> rfl

/-- The `2n`-input dual-rail gate-list translation. -/
@[expose]
def dualCode2n (gates : List (Boolean.Op × List ℕ)) : List (Monotone.Op × List ℕ) :=
  gates.flatMap dualGates2n

/-- `dualCode2n` doubles the gate count. -/
@[simp]
theorem length_dualCode2n (gates : List (Boolean.Op × List ℕ)) :
    (dualCode2n gates).length = 2 * gates.length := by
  induction gates with
  | nil => rfl
  | cons g gates ih =>
    simp only [dualCode2n, List.flatMap_cons, List.length_append, length_dualGates2n,
      List.length_cons] at ih ⊢
    omega

private theorem isCodeFrom_pair_2n {N K : ℕ} {o₁ o₂ : Monotone.Op} {l₁ l₂ : List ℕ}
    (h₁ : l₁.length = Monotone.signature.Arity o₁) (h₂ : l₂.length = Monotone.signature.Arity o₂)
    (hl₁ : ∀ i ∈ l₁, i < N + K) (hl₂ : ∀ i ∈ l₂, i < N + K) :
    Program.IsCodeFrom Monotone.signature N K [(o₁, l₁), (o₂, l₂)] :=
  ⟨⟨h₁, hl₁⟩, ⟨h₂, fun i hi => (hl₂ i hi).trans_le (by omega)⟩, trivial⟩

/-- `dualCode2n` preserves program well-formedness on `2 * n` inputs. -/
theorem isCodeFrom_dualCode2n {n : ℕ} :
    ∀ {k : ℕ} {gates : List (Boolean.Op × List ℕ)},
      Program.IsCodeFrom Boolean.signature n k gates →
        Program.IsCodeFrom Monotone.signature (2 * n) (2 * k) (dualCode2n gates)
  | _, [], _ => trivial
  | k, g :: gates, h => by
    obtain ⟨⟨hlen, hlt⟩, hrest⟩ := h
    rw [show dualCode2n (g :: gates) = dualGates2n g ++ dualCode2n gates from rfl,
      Program.isCodeFrom_append, length_dualGates2n]
    refine ⟨?_, by simpa [Nat.mul_add] using isCodeFrom_dualCode2n hrest⟩
    have hw (j : ℕ) (hj : j < g.2.length) : g.2.getD j 0 < n + k :=
      List.getD_eq_getElem _ _ hj ▸ hlt _ (List.getElem_mem hj)
    rcases g with ⟨_ | _ | _ | _, args⟩ <;> simp only at hlen hw
    · exact isCodeFrom_pair_2n rfl rfl (by simp) (by simp)
    all_goals
      have h₀ := hw 0 (by omega)
      try have h₁ := hw 1 (by omega)
      refine isCodeFrom_pair_2n rfl rfl ?_ ?_ <;>
        simp only [railWire2n, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq] <;>
        omega

private theorem evalCode_pair_2n {σ : Signature} {U : Type*} (I : Interpretation σ U)
    (d : U) (vs : List U) (g₁ g₂ : σ.Op × List ℕ) (h₂ : ∀ i ∈ g₂.2, i < vs.length) :
    evalCode I d vs [g₁, g₂] = vs ++ [I g₁.1 fun a => g₁.2[a.val]?.elim d (vs.getD · d),
      I g₂.1 fun a => g₂.2[a.val]?.elim d (vs.getD · d)] := by
  rw [show [g₁, g₂] = [g₁] ++ [g₂] from rfl, evalCode_append_singleton,
    show [g₁] = [] ++ [g₁] from rfl, evalCode_append_singleton, evalCode_nil]
  have hv : (fun a : Fin (σ.Arity g₂.1) => g₂.2[a.val]?.elim d
      ((vs ++ [I g₁.1 fun a => g₁.2[a.val]?.elim d (vs.getD · d)]).getD · d)) =
      fun a => g₂.2[a.val]?.elim d (vs.getD · d) := by
    funext a
    rcases ha : g₂.2[a.val]? with _ | i
    · rfl
    · simp only [Option.elim]
      rw [List.getD_append _ _ _ _ (h₂ i (List.mem_of_getElem? ha))]
  rw [hv]
  simp

/-- Evaluating `dualCode2n` on `railBits2n x` computes the dual-rail trace of `gates` on `x`. -/
theorem evalCode_dualCode2n (x : List Bool) {gates : List (Boolean.Op × List ℕ)}
    (h : Program.IsCodeFrom Boolean.signature x.length 0 gates) :
    evalCode Monotone.interpretation false (railBits2n x) (dualCode2n gates) =
      railBits2n (evalCode Boolean.interpretation false x gates) := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gates g ih =>
    rw [Program.isCodeFrom_append] at h
    obtain ⟨hgates, ⟨⟨hlen, hlt⟩, -⟩⟩ := h
    rw [show dualCode2n (gates ++ [g]) = dualCode2n gates ++ dualGates2n g by
        simp [dualCode2n, List.flatMap_append],
      evalCode_append, ih hgates, evalCode_append_singleton]
    set vs := evalCode Boolean.interpretation false x gates
    have hlv : vs.length = x.length + gates.length := length_evalCode _ _ _ _
    have hw (j : ℕ) (hj : j < g.2.length) : g.2.getD j 0 < vs.length := by
      have := List.getD_eq_getElem g.2 0 hj ▸ hlt _ (List.getElem_mem hj)
      omega
    have hlr : (railBits2n vs).length = 2 * vs.length := length_railBits2n vs
    rcases g with ⟨_ | _ | _ | _, args⟩ <;> simp only at hlen hw
    · obtain rfl : args = [] := List.length_eq_zero_iff.1 hlen
      rw [railBits2n_append]
      simp only [dualGates2n]
      rw [evalCode_pair_2n _ _ _ _ _ (by simp)]
      simp [Monotone.interpretation, Boolean.interpretation]
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
      have ha : a < vs.length := by simpa using hw 0 (by simp)
      have hTa := getD_railBits2n_true vs ha
      have hFa := getD_railBits2n_false vs ha
      simp only [List.getD_eq_getElem?_getD] at hTa hFa
      rw [railBits2n_append]
      simp only [dualGates2n, List.getD_cons_zero]
      rw [evalCode_pair_2n _ _ _ _ _ (by simp [railWire2n]; omega)]
      simp [Monotone.interpretation, Boolean.interpretation, hTa, hFa]
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
      have ha : a < vs.length := by simpa using hw 0 (by simp)
      have hb : b < vs.length := by simpa using hw 1 (by simp)
      have hTa := getD_railBits2n_true vs ha
      have hFa := getD_railBits2n_false vs ha
      have hTb := getD_railBits2n_true vs hb
      have hFb := getD_railBits2n_false vs hb
      simp only [List.getD_eq_getElem?_getD] at hTa hFa hTb hFb
      rw [railBits2n_append]
      simp only [dualGates2n, List.getD_cons_zero, List.getD_cons_succ]
      rw [evalCode_pair_2n _ _ _ _ _ (by simp [railWire2n]; omega)]
      simp [Monotone.interpretation, Boolean.interpretation, hTa, hFa, hTb, hFb]
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
      have ha : a < vs.length := by simpa using hw 0 (by simp)
      have hb : b < vs.length := by simpa using hw 1 (by simp)
      have hTa := getD_railBits2n_true vs ha
      have hFa := getD_railBits2n_false vs ha
      have hTb := getD_railBits2n_true vs hb
      have hFb := getD_railBits2n_false vs hb
      simp only [List.getD_eq_getElem?_getD] at hTa hFa hTb hFb
      rw [railBits2n_append]
      simp only [dualGates2n, List.getD_cons_zero, List.getD_cons_succ]
      rw [evalCode_pair_2n _ _ _ _ _ (by simp [railWire2n]; omega)]
      simp [Monotone.interpretation, Boolean.interpretation, hTa, hFa, hTb, hFb]

private theorem isCodeFrom_circuit_code {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    Program.IsCodeFrom σ n 0 c.code.1 :=
  (Circuit.isSome_ofCode_iff.mp (by rw [Circuit.ofCode_code]; rfl)).1

/-- The `2n`-input dual-rail code of a De Morgan circuit decodes to a valid monotone circuit. -/
theorem isSome_ofCode_dualRail2n {n m : ℕ} (c : Circuit Boolean.signature n m) :
    (Circuit.ofCode (2 * n) m (dualCode2n c.code.1, c.code.2.map (railWire2n true)) :
      Option (Circuit Monotone.signature (2 * n) m)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_dualCode2n (isCodeFrom_circuit_code c), by simp [Circuit.code], fun i hi => ?_⟩
  simp only [Circuit.code, List.mem_map, List.mem_ofFn] at hi
  obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hi
  have := (c.outputs j).toNat_lt
  have hl := Circuit.length_code_fst c
  simp only [length_dualCode2n, railWire2n, ↓reduceIte]
  omega

/-- The `2n`-input dual-rail monotone circuit associated with a De Morgan Boolean circuit `c`. -/
def dualRail2n {n m : ℕ} (c : Circuit Boolean.signature n m) :
    Circuit Monotone.signature (2 * n) m :=
  (Circuit.ofCode (2 * n) m (dualCode2n c.code.1, c.code.2.map (railWire2n true))).get
    (isSome_ofCode_dualRail2n c)

/-- The serialized code of `dualRail2n c`. -/
theorem code_dualRail2n {n m : ℕ} (c : Circuit Boolean.signature n m) :
    (dualRail2n c).code = (dualCode2n c.code.1, c.code.2.map (railWire2n true)) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-- `dualRail2n` doubles the gate count. -/
theorem size_dualRail2n {n m : ℕ} (c : Circuit Boolean.signature n m) :
    (dualRail2n c).size = 2 * c.size := by
  rw [← Circuit.length_code_fst, code_dualRail2n, length_dualCode2n, Circuit.length_code_fst]

/-- The `2n`-bit dual-rail input vector corresponding to `x : Fin n → Bool`. -/
def railBitString2n {n : ℕ} (x : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun i => (railBits2n (List.ofFn x)).getD i.val false

private theorem ofFn_railBitString2n {n : ℕ} (x : Fin n → Bool) :
    List.ofFn (railBitString2n x) = railBits2n (List.ofFn x) :=
  List.ext_getElem (by simp) fun _ _ h₂ =>
    (List.getElem_ofFn _).trans (List.getD_eq_getElem _ _ h₂)

/-- `dualRail2n c` evaluates identically to `c` on dual-rail inputs. -/
theorem eval_dualRail2n {n m : ℕ} (c : Circuit Boolean.signature n m) (x : Fin n → Bool) :
    (dualRail2n c).eval Monotone.interpretation (railBitString2n x) =
      c.eval Boolean.interpretation x := by
  funext j
  have hout : ((dualRail2n c).outputs j).toNat = railWire2n true (c.outputs j).toNat := by
    simpa [Circuit.code] using congrArg (fun code => code.2[j.val]?) (code_dualRail2n c)
  rw [Circuit.eval_eq_getD _ _ false, Circuit.eval_eq_getD _ _ false, code_dualRail2n,
    hout, ofFn_railBitString2n, evalCode_dualCode2n _ (by simpa using isCodeFrom_circuit_code c)]
  have := (c.outputs j).toNat_lt
  have hl := Circuit.length_code_fst c
  exact getD_railBits2n_true _ (by simp only [length_evalCode, List.length_ofFn]; omega)

/-- Any string avoiding `dualRail2n c` also avoids `c`. -/
theorem avoidsRange_of_dualRail2n {n m : ℕ} (c : Circuit Boolean.signature n m) {y : List Bool}
    (hy : AvoidsRange (dualRail2n c) Monotone.interpretation y) :
    AvoidsRange c Boolean.interpretation y := by
  refine ⟨hy.1, fun x hx => hy.2 (railBitString2n x) ?_⟩
  rwa [eval_dualRail2n]

private def liftSupport2n {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  S.biUnion fun i => {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩}

private theorem card_liftSupport2n_le {n : ℕ} (S : Finset (Fin n)) :
    #(liftSupport2n S) ≤ 2 * #S := by
  rw [liftSupport2n]
  refine Finset.card_biUnion_le.trans ?_
  exact (Finset.sum_le_sum fun _ _ => Finset.card_le_two).trans (by simp [mul_comm])

private theorem support_biUnion_fin1 {α : Type*} [DecidableEq α] (f : Fin 1 → Finset α) :
    Finset.univ.biUnion f = f 0 := by
  ext x; simp

private theorem support_biUnion_fin2 {α : Type*} [DecidableEq α] (f : Fin 2 → Finset α) :
    Finset.univ.biUnion f = f 0 ∪ f 1 := by
  ext x; simp [Fin.exists_fin_two]

private theorem evalCode_support_dualCode2n (n : ℕ) :
    ∀ {gates : List (Boolean.Op × List ℕ)},
      Program.IsCodeFrom Boolean.signature n 0 gates →
      let sB := evalCode (supportInterpretation Boolean.signature n) ∅
        (List.ofFn fun i : Fin n => ({i} : Finset (Fin n))) gates
      let sM := evalCode (supportInterpretation Monotone.signature (2 * n)) ∅
        (List.ofFn fun i : Fin (2 * n) => ({i} : Finset (Fin (2 * n)))) (dualCode2n gates)
      ∀ w < sB.length,
        sM.getD (railWire2n true w) ∅ ⊆ liftSupport2n (sB.getD w ∅) ∧
          sM.getD (railWire2n false w) ∅ ⊆ liftSupport2n (sB.getD w ∅) := by
  intro gates h
  induction gates using List.reverseRecOn with
  | nil =>
    intro sB sM w hw
    have hwn : w < n := by simpa [sB] using hw
    have hB : sB.getD w ∅ = {⟨w, hwn⟩} := by
      change (List.ofFn fun i : Fin n => ({i} : Finset (Fin n))).getD w ∅ = _
      rw [List.getD_eq_getElem _ _ (by simp [hwn]), List.getElem_ofFn]
    have hM0 : sM.getD (2 * w) ∅ = {⟨2 * w, by omega⟩} := by
      change (List.ofFn fun i : Fin (2 * n) => ({i} : Finset (Fin (2 * n)))).getD (2 * w) ∅ = _
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hM1 : sM.getD (2 * w + 1) ∅ = {⟨2 * w + 1, by omega⟩} := by
      change (List.ofFn fun i : Fin (2 * n) => ({i} : Finset (Fin (2 * n)))).getD (2 * w + 1) ∅ = _
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    simp only [railWire2n, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, hB, hM0, hM1,
      liftSupport2n, Finset.singleton_biUnion]
    exact ⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; left; exact hx,
      by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; right; exact hx⟩
  | append_singleton gates g ih =>
    rw [Program.isCodeFrom_append] at h
    obtain ⟨hgates, ⟨⟨hlen, hlt⟩, -⟩⟩ := h
    have ih' := ih hgates
    intro sB sM
    set sB₀ := evalCode (supportInterpretation Boolean.signature n) ∅
      (List.ofFn fun i : Fin n => ({i} : Finset (Fin n))) gates
    set sM₀ := evalCode (supportInterpretation Monotone.signature (2 * n)) ∅
      (List.ofFn fun i : Fin (2 * n) => ({i} : Finset (Fin (2 * n)))) (dualCode2n gates)
    have hlenB₀ : sB₀.length = n + gates.length := by simp [sB₀]
    have hlenM₀ : sM₀.length = 2 * sB₀.length := by
      simp [sM₀, hlenB₀]; omega
    have hw (j : ℕ) (hj : j < g.2.length) : g.2.getD j 0 < sB₀.length := by
      have := List.getD_eq_getElem g.2 0 hj ▸ hlt _ (List.getElem_mem hj)
      omega
    have hsB_eq : sB = sB₀ ++ [supportInterpretation Boolean.signature n g.1
        (fun a => g.2[a.val]?.elim ∅ (sB₀.getD · ∅))] :=
      evalCode_append_singleton _ _ _ _ _
    have hsM_eq : sM = evalCode (supportInterpretation Monotone.signature (2 * n)) ∅ sM₀
        (dualGates2n g) := by
      dsimp only [sM]
      rw [show dualCode2n (gates ++ [g]) = dualCode2n gates ++ dualGates2n g by
        simp [dualCode2n, List.flatMap_append], evalCode_append]
    have hmono : ∀ {A B : Finset (Fin n)}, A ⊆ B → liftSupport2n A ⊆ liftSupport2n B := by
      intro A B hAB x hx
      obtain ⟨i, hiA, hxi⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨i, hAB hiA, hxi⟩
    have hprefix : ∀ w < sB₀.length,
        sM.getD (railWire2n true w) ∅ = sM₀.getD (railWire2n true w) ∅ ∧
        sM.getD (railWire2n false w) ∅ = sM₀.getD (railWire2n false w) ∅ := by
      intro w hwl
      rw [hsM_eq]
      exact ⟨getD_evalCode_of_lt _ _ _ _ (by simp [railWire2n]; omega),
        getD_evalCode_of_lt _ _ _ _ (by simp [railWire2n]; omega)⟩
    intro w hwl
    have hlenB : sB.length = sB₀.length + 1 := by rw [hsB_eq, List.length_append]; simp
    by_cases hltw : w < sB₀.length
    · rw [(hprefix w hltw).1, (hprefix w hltw).2, hsB_eq, List.getD_append _ _ _ _ hltw]
      exact ih' w hltw
    · have hweq : w = sB₀.length := by omega
      subst hweq
      have hBval : sB.getD sB₀.length ∅ =
          supportInterpretation Boolean.signature n g.1
            (fun a => g.2[a.val]?.elim ∅ (sB₀.getD · ∅)) := by
        rw [hsB_eq, List.getD_append_right _ _ _ _ le_rfl]
        simp
      have hpos_idx : railWire2n true sB₀.length = sM₀.length := by simp [railWire2n]; omega
      have hneg_idx : railWire2n false sB₀.length = sM₀.length + 1 := by simp [railWire2n]; omega
      have hsub1 : sM₀.length.succ - sM₀.length = 1 := by omega
      rw [hBval, hpos_idx, hneg_idx, hsM_eq]
      rcases g with ⟨_ | _ | _ | _, args⟩ <;> simp only at hlen hw
      · obtain rfl : args = [] := List.length_eq_zero_iff.1 hlen
        simp only [dualGates2n]
        rw [evalCode_pair_2n _ _ _ _ _ (by simp)]
        simp [supportInterpretation]
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
        have ha : a < sB₀.length := by simpa using hw 0 (by simp)
        simp only [dualGates2n, List.getD_cons_zero]
        rw [evalCode_pair_2n _ _ _ _ _ (by simp [railWire2n]; omega)]
        rw [List.getD_append_right _ _ _ _ le_rfl,
          List.getD_append_right _ _ _ _ (Nat.le_succ _), Nat.sub_self, hsub1]
        simp only [List.getD_cons_zero, List.getD_cons_succ, supportInterpretation,
          Boolean.signature, Monotone.signature, support_biUnion_fin1, support_biUnion_fin2,
          Fin.val_zero, Fin.val_one, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.elim_some, Finset.union_idempotent]
        exact ⟨(ih' a ha).2, (ih' a ha).1⟩
      · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
        have ha : a < sB₀.length := by simpa using hw 0 (by simp)
        have hb : b < sB₀.length := by simpa using hw 1 (by simp)
        simp only [dualGates2n, List.getD_cons_zero, List.getD_cons_succ]
        rw [evalCode_pair_2n _ _ _ _ _ (by simp [railWire2n]; omega)]
        rw [List.getD_append_right _ _ _ _ le_rfl,
          List.getD_append_right _ _ _ _ (Nat.le_succ _), Nat.sub_self, hsub1]
        simp only [List.getD_cons_zero, List.getD_cons_succ, supportInterpretation,
          Boolean.signature, Monotone.signature, support_biUnion_fin2,
          Fin.val_zero, Fin.val_one, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.elim_some]
        refine ⟨Finset.union_subset
            ((ih' a ha).1.trans (hmono Finset.subset_union_left))
            ((ih' b hb).1.trans (hmono Finset.subset_union_right)),
          Finset.union_subset
            ((ih' a ha).2.trans (hmono Finset.subset_union_left))
            ((ih' b hb).2.trans (hmono Finset.subset_union_right))⟩
      · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
        have ha : a < sB₀.length := by simpa using hw 0 (by simp)
        have hb : b < sB₀.length := by simpa using hw 1 (by simp)
        simp only [dualGates2n, List.getD_cons_zero, List.getD_cons_succ]
        rw [evalCode_pair_2n _ _ _ _ _ (by simp [railWire2n]; omega)]
        rw [List.getD_append_right _ _ _ _ le_rfl,
          List.getD_append_right _ _ _ _ (Nat.le_succ _), Nat.sub_self, hsub1]
        simp only [List.getD_cons_zero, List.getD_cons_succ, supportInterpretation,
          Boolean.signature, Monotone.signature, support_biUnion_fin2,
          Fin.val_zero, Fin.val_one, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.elim_some]
        refine ⟨Finset.union_subset
            ((ih' a ha).1.trans (hmono Finset.subset_union_left))
            ((ih' b hb).1.trans (hmono Finset.subset_union_right)),
          Finset.union_subset
            ((ih' a ha).2.trans (hmono Finset.subset_union_left))
            ((ih' b hb).2.trans (hmono Finset.subset_union_right))⟩

/-- `dualRail2n` at most doubles the locality of every output (`NC⁰_k → Mon-NC⁰_{2k}`). -/
theorem isMonNC0_dualRail2n {n m k : ℕ} {c : Circuit Boolean.signature n m} (hk : IsNC0 k c) :
    IsMonNC0 (2 * k) (dualRail2n c) := by
  intro j
  have hsupB : c.program.wireSupport (c.outputs j) =
      (evalCode (supportInterpretation Boolean.signature n) ∅
        (List.ofFn fun i : Fin n => ({i} : Finset (Fin n))) c.code.1).getD
        (c.outputs j).toNat ∅ :=
    c.eval_eq_getD (supportInterpretation Boolean.signature n) ∅ (fun i => {i}) j
  have hsupM : (dualRail2n c).program.wireSupport ((dualRail2n c).outputs j) =
      (evalCode (supportInterpretation Monotone.signature (2 * n)) ∅
        (List.ofFn fun i : Fin (2 * n) => ({i} : Finset (Fin (2 * n)))) (dualCode2n c.code.1)).getD
        (railWire2n true (c.outputs j).toNat) ∅ := by
    have hout : ((dualRail2n c).outputs j).toNat = railWire2n true (c.outputs j).toNat := by
      simpa [Circuit.code] using congrArg (fun code => code.2[j.val]?) (code_dualRail2n c)
    rw [← hout, ← show (dualRail2n c).code.1 = dualCode2n c.code.1 from
      congrArg Prod.fst (code_dualRail2n c)]
    exact (dualRail2n c).eval_eq_getD (supportInterpretation Monotone.signature (2 * n)) ∅
      (fun i => {i}) j
  have hwlt : (c.outputs j).toNat <
      (evalCode (supportInterpretation Boolean.signature n) ∅
        (List.ofFn fun i : Fin n => ({i} : Finset (Fin n))) c.code.1).length := by
    have := (c.outputs j).toNat_lt
    have hl := Circuit.length_code_fst c
    simp only [length_evalCode, List.length_ofFn]
    omega
  have hsub := (evalCode_support_dualCode2n n (isCodeFrom_circuit_code c) _ hwlt).1
  rw [← hsupB] at hsub
  rw [hsupM]
  exact (Finset.card_le_card hsub).trans ((card_liftSupport2n_le _).trans (by have := hk j; omega))

/-- Multi-output dual-rail map sending `C : {0, 1}^n → {0, 1}^m` to
`dualRail2n C : {0, 1}^{2n} → {0, 1}^m`. -/
def dualRailMulti (c : MultiBooleanCircuit) : MultiMonotoneCircuit :=
  ⟨2 * c.1, c.2.1, dualRail2n c.2.2⟩

/-- `dualRailMulti` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_dualRailMulti :
    ComputableInPolyTime dualRailMulti
      (encMultiCircuit Boolean.encOp) (encMultiCircuit Monotone.encOp) := by
  have hdualGates : ComputableInPolyTime dualGates2n
      (Circuit.encGate Boolean.encOp) (encList (Circuit.encGate Monotone.encOp)) := by
    have harg0 : ComputableInPolyTime (fun g : Boolean.Op × List ℕ => g.2.getD 0 0)
        (Circuit.encGate Boolean.encOp) encNat :=
      listGetDWithInput (snd _ _) (const 0) 0
    have harg1 : ComputableInPolyTime (fun g : Boolean.Op × List ℕ => g.2.getD 1 0)
        (Circuit.encGate Boolean.encOp) encNat :=
      listGetDWithInput (snd _ _) (const 1) 0
    have hpos : ComputableInPolyTime (fun w : ℕ => railWire2n true w) encNat encNat := by
      have : (fun w : ℕ => railWire2n true w) = fun w => 2 * w := funext fun w => by
        simp [railWire2n]
      rw [this]; fun_prop
    have hneg : ComputableInPolyTime (fun w : ℕ => railWire2n false w) encNat encNat := by
      have : (fun w : ℕ => railWire2n false w) = fun w => 2 * w + 1 := funext fun w => by
        simp [railWire2n]
      rw [this]; fun_prop
    refine finite_cases (tagEncoding := Boolean.encOp)
      (branch := fun op (g : Boolean.Op × List ℕ) => dualGates2n (op, g.2))
      (fst _ _) fun op => ?_
    cases op with
    | const b => exact const [(Monotone.Op.const b, []), (Monotone.Op.const (!b), [])]
    | not =>
      have hp := hpos.comp harg0
      have hn := hneg.comp harg0
      dsimp only [dualGates2n]
      exact cons' ((const Monotone.Op.or).prod (cons' hn (cons' hn (const []))))
        (cons' ((const Monotone.Op.or).prod (cons' hp (cons' hp (const [])))) (const []))
    | and =>
      have hp0 := hpos.comp harg0; have hp1 := hpos.comp harg1
      have hn0 := hneg.comp harg0; have hn1 := hneg.comp harg1
      dsimp only [dualGates2n]
      exact cons' ((const Monotone.Op.and).prod (cons' hp0 (cons' hp1 (const []))))
        (cons' ((const Monotone.Op.or).prod (cons' hn0 (cons' hn1 (const [])))) (const []))
    | or =>
      have hp0 := hpos.comp harg0; have hp1 := hpos.comp harg1
      have hn0 := hneg.comp harg0; have hn1 := hneg.comp harg1
      dsimp only [dualGates2n]
      exact cons' ((const Monotone.Op.or).prod (cons' hp0 (cons' hp1 (const []))))
        (cons' ((const Monotone.Op.and).prod (cons' hn0 (cons' hn1 (const [])))) (const []))
  have hdualCode : ComputableInPolyTime dualCode2n
      (encList (Circuit.encGate Boolean.encOp)) (encList (Circuit.encGate Monotone.encOp)) :=
    flatMapWithInput id' (hdualGates.comp (snd _ _))
  have hposNat : ComputableInPolyTime (fun w : ℕ => railWire2n true w) encNat encNat := by
    have : (fun w : ℕ => railWire2n true w) = fun w => 2 * w := funext fun w => by
      simp [railWire2n]
    rw [this]; fun_prop
  have hmapOut : ComputableInPolyTime (List.map (railWire2n true))
      (encList encNat) (encList encNat) :=
    map hposNat
  have hview := computableInPolyTime_multiCircuit_view (σ := Boolean.signature) Boolean.encOp
  have hn2 : ComputableInPolyTime (fun c : MultiBooleanCircuit => 2 * c.1)
      (encMultiCircuit Boolean.encOp) encUnary := by
    have h1 := hview.fst'
    have h2 := unary_add.comp (h1.prod h1)
    convert h2 using 1; funext c; dsimp only [Function.comp_def]; omega
  have hm := hview.snd'.fst'
  have hcode : ComputableInPolyTime
      (fun c : MultiBooleanCircuit => (dualCode2n c.2.2.code.1,
        c.2.2.code.2.map (railWire2n true)))
      (encMultiCircuit Boolean.encOp) (Circuit.encCode Monotone.encOp) :=
    (hdualCode.comp hview.snd'.snd'.fst').prod (hmapOut.comp hview.snd'.snd'.snd')
  refine (hn2.prod (hm.prod hcode)).of_enc_eq fun c => ?_
  rw [encMultiCircuit_apply, dualRailMulti]
  dsimp only
  rw [code_dualRail2n]

/-- Any deterministic polynomial-time range-avoidance algorithm for monotone circuits on stretch
`m > n` yields a deterministic polynomial-time range-avoidance algorithm for general De Morgan
Boolean circuits on stretch `m > 2 * n`. -/
theorem monotone_to_general_avoid_reduction
    (hmon : SolvesAvoidOn (fun c : MultiMonotoneCircuit => c.1 < c.2.1)
      Monotone.interpretation Monotone.encOp) :
    SolvesAvoidOn (fun c : MultiBooleanCircuit => 2 * c.1 < c.2.1)
      Boolean.interpretation Boolean.encOp := by
  obtain ⟨alg, halg, hspec⟩ := hmon
  refine ⟨fun c => alg (dualRailMulti c), halg.comp computableInPolyTime_dualRailMulti, ?_⟩
  intro c hc
  exact avoidsRange_of_dualRail2n c.2.2 (hspec (dualRailMulti c) hc)

/-- Any deterministic polynomial-time range-avoidance algorithm for `Mon-NC⁰_{2k}` circuits on
stretch `m > n` yields a deterministic polynomial-time range-avoidance algorithm for `NC⁰_k`
circuits on stretch `m > 2 * n`. -/
theorem monotone_to_general_nc0_avoid_reduction (k : ℕ)
    (hmon : SolvesAvoidOn (fun c : MultiMonotoneCircuit => c.1 < c.2.1 ∧ IsMonNC0 (2 * k) c.2.2)
      Monotone.interpretation Monotone.encOp) :
    SolvesAvoidOn (fun c : MultiBooleanCircuit => 2 * c.1 < c.2.1 ∧ IsNC0 k c.2.2)
      Boolean.interpretation Boolean.encOp := by
  obtain ⟨alg, halg, hspec⟩ := hmon
  refine ⟨fun c => alg (dualRailMulti c), halg.comp computableInPolyTime_dualRailMulti, ?_⟩
  intro c ⟨hc, hk⟩
  exact avoidsRange_of_dualRail2n c.2.2 (hspec (dualRailMulti c) ⟨hc, isMonNC0_dualRail2n hk⟩)

end CslibFrontier.Circuits.RangeAvoidance
