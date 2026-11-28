/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Family-Indexed Oracle Boolean Circuits and One-Hot State-Machine Compilation

This module extends `Cslib.Circuits.Boolean.signature` with `n`-ary oracle gates indexed by an
arbitrary family `ι`, formalizes oracle-gate counting (`oracleCount`), concrete oracle
substitution (`substOracles`), relative circuit complexity (`HasRelativeComplexity`), and
partition complexity (`HasPartitionComplexity`). It also defines finite-state one-hot transition
programs (`OneHotProgram`) and compiles them into both oracle-aided circuits and plain Boolean
circuits with exact gate-count and oracle-query bounds.

## Main definitions

* `CslibFrontier.Computability.Circuit.oracleSignature`: De Morgan Boolean gate signature extended
  with `n`-ary oracle gates indexed by `ι`.
* `CslibFrontier.Computability.Circuit.oracleInterpretation`: semantic interpretation of
  `oracleSignature n ι` given a Boolean function family `F : ι → (Fin n → Bool) → Bool`.
* `CslibFrontier.Computability.Circuit.oracleCount`: number of oracle gates in a circuit.
* `CslibFrontier.Computability.Circuit.substOracles`: substitution of plain Boolean circuits for
  every oracle gate.
* `CslibFrontier.Computability.Circuit.HasRelativeComplexity`, `HasPartitionComplexity`: relative
  circuit and one-hot partition complexity with bounded total size and oracle count.
* `CslibFrontier.Computability.Circuit.OneHotProgram`: `K`-state one-hot transition machine and
  exact circuit compilers (`compileOracleCircuit`, `compilePostOracleCircuit`,
  `compileBoolCircuit`).

## Main results

* `CslibFrontier.Computability.Circuit.oracleCount_le_size`: oracle count never exceeds circuit
  size.
* `CslibFrontier.Computability.Circuit.size_substOracles_le`, `eval_substOracles`: substituting
  size-`≤ s` Boolean circuits into a size-`t`, `q`-query oracle circuit yields a semantically
  equivalent plain Boolean circuit of size at most `t + s * q`.
* `CslibFrontier.Computability.Circuit.OneHotProgram.compileBoolCircuit_eval`,
  `compileBoolCircuit_size`: exact semantics and `2 + (s + 5) * steps.length + (K + 1)` gate-count
  bound for compiled one-hot programs.
-/

public section

namespace CslibFrontier.Computability.Circuit

open Cslib.Circuits

/-- De Morgan Boolean signature extended with `n`-ary oracle gates indexed by `ι`. -/
@[expose] def oracleSignature (n : ℕ) (ι : Type*) : Signature where
  Op := Boolean.Op ⊕ ι
  Arity
    | .inl op => Boolean.signature.Arity op
    | .inr _ => n

/-- Interpret `oracleSignature n ι` over `Bool` using Boolean ops and oracle family `F`. -/
def oracleInterpretation {n : ℕ} {ι : Type*} (F : ι → (Fin n → Bool) → Bool) :
    Interpretation (oracleSignature n ι) Bool
  | .inl op, args => Boolean.interpretation op args
  | .inr i, args => F i args

private def opOracleWeight {n : ℕ} {ι : Type*} : (oracleSignature n ι).Op → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Count the number of oracle gates in an oracle-aided straight-line program. -/
def programOracleCount {n m g : ℕ} {ι : Type*} : Program (oracleSignature n ι) m g → ℕ
  | .empty => 0
  | .gate p line => programOracleCount p + opOracleWeight line.op

/-- Count the number of oracle gates in an oracle-aided circuit. -/
def oracleCount {n m o : ℕ} {ι : Type*} (c : Circuit (oracleSignature n ι) m o) : ℕ :=
  programOracleCount c.program

/-- The number of oracle gates never exceeds the total gate count of the circuit. -/
theorem oracleCount_le_size {n m o : ℕ} {ι : Type*} (c : Circuit (oracleSignature n ι) m o) :
    oracleCount c ≤ c.size := by
  suffices ∀ {g : ℕ} (p : Program (oracleSignature n ι) m g), programOracleCount p ≤ g from
    this c.program
  intro g p
  induction p with
  | empty => exact Nat.zero_le 0
  | gate p line ih =>
    unfold programOracleCount
    cases line.op <;> simp only [opOracleWeight] <;> omega

private def liftBoolLine {n m g : ℕ} {ι : Type*} (line : Line Boolean.signature m g) :
    Line (oracleSignature n ι) m g where
  op := .inl line.op
  wires := line.wires

/-- Embed a plain Boolean straight-line program into `oracleSignature n ι`. -/
def liftBoolProgram {n m g : ℕ} {ι : Type*} :
    Program Boolean.signature m g → Program (oracleSignature n ι) m g
  | .empty => .empty
  | .gate p line => .gate (liftBoolProgram p) (liftBoolLine line)

/-- Embed a plain Boolean circuit into `oracleSignature n ι` using `0` oracle gates. -/
def liftBoolCircuit {n m o : ℕ} {ι : Type*} (c : Circuit Boolean.signature m o) :
    Circuit (oracleSignature n ι) m o where
  size := c.size
  program := liftBoolProgram c.program
  outputs := c.outputs

/-- Lifting a Boolean circuit preserves size. -/
@[simp]
theorem size_liftBoolCircuit {n m o : ℕ} {ι : Type*} (c : Circuit Boolean.signature m o) :
    (liftBoolCircuit (n := n) (ι := ι) c).size = c.size := by
  unfold liftBoolCircuit; rfl

/-- Lifting a Boolean circuit introduces `0` oracle gates. -/
@[simp]
theorem oracleCount_liftBoolCircuit {n m o : ℕ} {ι : Type*} (c : Circuit Boolean.signature m o) :
    oracleCount (liftBoolCircuit (n := n) (ι := ι) c) = 0 := by
  unfold oracleCount liftBoolCircuit
  suffices ∀ {g : ℕ} (p : Program Boolean.signature m g),
      programOracleCount (liftBoolProgram (n := n) (ι := ι) p) = 0 from this c.program
  intro g p
  induction p with
  | empty => rfl
  | gate p line ih => simp [liftBoolProgram, liftBoolLine, programOracleCount, opOracleWeight, ih]

/-- Lifting a Boolean circuit preserves evaluation under any oracle interpretation. -/
@[simp]
theorem eval_liftBoolCircuit {n m o : ℕ} {ι : Type*} (c : Circuit Boolean.signature m o)
    (F : ι → (Fin n → Bool) → Bool) (x : Fin m → Bool) :
    (liftBoolCircuit (n := n) c).eval (oracleInterpretation F) x =
      c.eval Boolean.interpretation x := by
  suffices ∀ {g : ℕ} (p : Program Boolean.signature m g),
      (liftBoolProgram (n := n) p).eval (oracleInterpretation F) x =
        p.eval Boolean.interpretation x by
    funext k
    unfold Circuit.eval liftBoolCircuit Program.trace
    dsimp only [Function.comp_apply]
    cases c.outputs k with
    | input i => rfl
    | gate j => exact congrFun (this c.program) j
  intro g p
  induction p with
  | empty => exact Subsingleton.elim _ _
  | gate p line ih =>
    funext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp only [liftBoolProgram, Program.eval_gate_last, ih]
      rfl
    · simp only [liftBoolProgram, Program.eval_gate_castSucc, ih]

/-- `programOracleCount` is additive under `Program.append`. -/
theorem programOracleCount_append {n m k g₁ g₂ : ℕ} {ι : Type*}
    (p : Program (oracleSignature n ι) m g₁) (feed : Fin k → Wire m g₁)
    (q : Program (oracleSignature n ι) k g₂) :
    programOracleCount (p.append feed q) =
      programOracleCount p + programOracleCount q := by
  induction q with
  | empty =>
    change programOracleCount p = programOracleCount p + 0
    omega
  | gate q line ih =>
    change programOracleCount (p.append feed q) + opOracleWeight (line.mapWires _).op =
      programOracleCount p + (programOracleCount q + opOracleWeight line.op)
    simp only [Line.mapWires_op, ih]
    omega

/-- `oracleCount` is additive under `Circuit.append`. -/
@[simp]
theorem oracleCount_append {n m p q : ℕ} {ι : Type*}
    (c : Circuit (oracleSignature n ι) m p) (d : Circuit (oracleSignature n ι) m q) :
    oracleCount (c.append d) = oracleCount c + oracleCount d := by
  change programOracleCount (c.program.append Wire.input d.program) =
    programOracleCount c.program + programOracleCount d.program
  exact programOracleCount_append c.program Wire.input d.program

/-- Composing a lifted Boolean post-processing circuit onto an oracle circuit preserves
`oracleCount`. -/
@[simp]
theorem oracleCount_comp_liftBool {n m k p : ℕ} {ι : Type*}
    (d : Circuit Boolean.signature k p) (c : Circuit (oracleSignature n ι) m k) :
    oracleCount ((liftBoolCircuit (n := n) (ι := ι) d).comp c) = oracleCount c := by
  change programOracleCount (c.program.append c.outputs
      (liftBoolProgram (n := n) (ι := ι) d.program)) = programOracleCount c.program
  rw [programOracleCount_append]
  have h0 : programOracleCount (liftBoolProgram (n := n) (ι := ι) d.program) = 0 :=
    oracleCount_liftBoolCircuit (n := n) (ι := ι) d
  rw [h0, add_zero]

/-- Single-oracle circuit evaluating oracle `i` on the `n` original inputs (size `1`,
`oracleCount = 1`). -/
def oracleGateCircuit {n : ℕ} {ι : Type*} (i : ι) : Circuit (oracleSignature n ι) n 1 where
  size := 1
  program := Program.empty.gate ⟨.inr i, fun k ↦ .input k⟩
  outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_one⟩

/-- `oracleGateCircuit i` has size `1`. -/
@[simp]
theorem size_oracleGateCircuit {n : ℕ} {ι : Type*} (i : ι) :
    (oracleGateCircuit (n := n) i).size = 1 := by
  unfold oracleGateCircuit; rfl

/-- `oracleGateCircuit i` has `oracleCount = 1`. -/
@[simp]
theorem oracleCount_oracleGateCircuit {n : ℕ} {ι : Type*} (i : ι) :
    oracleCount (oracleGateCircuit (n := n) i) = 1 := by
  unfold oracleCount oracleGateCircuit programOracleCount; rfl

/-- `oracleGateCircuit i` evaluates to `F i x`. -/
@[simp]
theorem eval_oracleGateCircuit {n : ℕ} {ι : Type*} (i : ι)
    (F : ι → (Fin n → Bool) → Bool) (x : Fin n → Bool) (o : Fin 1) :
    (oracleGateCircuit i).eval (oracleInterpretation F) x o = F i x := by
  unfold oracleGateCircuit Circuit.eval Program.trace Program.eval Line.eval oracleInterpretation
  rfl

private structure SubstState (n g : ℕ) where
  size : ℕ
  program : Program Boolean.signature n size
  gateWire : Fin g → Wire n size

private def substOraclesProgram {n : ℕ} {ι : Type*}
    (impl : ι → Circuit Boolean.signature n 1) :
    {g : ℕ} → Program (oracleSignature n ι) n g → SubstState n g
  | _, .empty => ⟨0, .empty, Fin.elim0⟩
  | _, .gate p line =>
    let st := substOraclesProgram impl p
    let mapW : Wire n _ → Wire n st.size := Wire.elim Wire.input st.gateWire
    match line with
    | ⟨.inl op, wires⟩ =>
      let line' : Line Boolean.signature n st.size := ⟨op, mapW ∘ wires⟩
      ⟨st.size + 1, st.program.gate line',
        Fin.lastCases (.gate (Fin.last st.size)) (fun j ↦ (st.gateWire j).castSucc)⟩
    | ⟨.inr i, wires⟩ =>
      let ci := impl i
      let feed : Fin n → Wire n st.size := fun k ↦ mapW (wires k)
      let prog' := st.program.append feed ci.program
      let outW : Wire n (st.size + ci.size) := Program.appendedWire feed (ci.outputs 0)
      ⟨st.size + ci.size, prog',
        Fin.lastCases outW (fun j ↦ (st.gateWire j).castAdd ci.size)⟩

/-- Concrete oracle substitution: given an oracle-aided circuit `c` and plain Boolean circuits
`impl i` implementing each oracle `i : ι`, produce a plain `Cslib.Circuits.Circuit` computing the
same function. -/
def substOracles {n o : ℕ} {ι : Type*}
    (c : Circuit (oracleSignature n ι) n o)
    (impl : ι → Circuit Boolean.signature n 1) : Circuit Boolean.signature n o :=
  let st := substOraclesProgram impl c.program
  ⟨st.program, fun k ↦ Wire.elim Wire.input st.gateWire (c.outputs k)⟩

/-- Substituting size-`≤ s` Boolean circuits into an oracle-aided circuit of size `t` with `q`
oracle gates yields a plain Boolean circuit of size at most `t + s * q`. -/
theorem size_substOracles_le {n o : ℕ} {ι : Type*}
    (c : Circuit (oracleSignature n ι) n o)
    (impl : ι → Circuit Boolean.signature n 1) (s : ℕ)
    (hs : ∀ i : ι, (impl i).size ≤ s) :
    (substOracles c impl).size ≤ c.size + s * oracleCount c := by
  suffices ∀ {g : ℕ} (p : Program (oracleSignature n ι) n g),
      (substOraclesProgram impl p).size ≤ g + s * programOracleCount p from
    this c.program
  intro g p
  induction p with
  | empty => exact Nat.zero_le 0
  | gate p line ih =>
    rcases line with ⟨op | i, wires⟩
    · simp only [substOraclesProgram, programOracleCount, opOracleWeight, add_zero]
      omega
    · simp only [substOraclesProgram, programOracleCount, opOracleWeight]
      have hsi : (impl i).size ≤ s := hs i
      have hmul : s * (programOracleCount p + 1) = s * programOracleCount p + s := by ring
      omega

private theorem trace_mapW_eq {n g s : ℕ} {ι : Type*}
    (F : ι → (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (p : Program (oracleSignature n ι) n g) (p' : Program Boolean.signature n s)
    (gw : Fin g → Wire n s)
    (ih : ∀ j : Fin g, p'.trace Boolean.interpretation x (gw j) =
      p.eval (oracleInterpretation F) x j)
    (w : Wire n g) :
    p'.trace Boolean.interpretation x (Wire.elim Wire.input gw w) =
      p.trace (oracleInterpretation F) x w := by
  cases w with
  | input inp => rfl
  | gate g0 => exact ih g0

/-- Semantic correctness of oracle substitution: evaluating `substOracles c impl` equals
evaluating `c` with each oracle `i` interpreted by `impl i`. -/
theorem eval_substOracles {n o : ℕ} {ι : Type*}
    (c : Circuit (oracleSignature n ι) n o)
    (impl : ι → Circuit Boolean.signature n 1) (x : Fin n → Bool) :
    (substOracles c impl).eval Boolean.interpretation x =
      c.eval (oracleInterpretation (fun i y ↦ (impl i).eval Boolean.interpretation y 0)) x := by
  let F : ι → (Fin n → Bool) → Bool := fun i y ↦ (impl i).eval Boolean.interpretation y 0
  have hprog : ∀ {g : ℕ} (p : Program (oracleSignature n ι) n g) (j : Fin g),
      (substOraclesProgram impl p).program.trace Boolean.interpretation x
          ((substOraclesProgram impl p).gateWire j) =
        p.eval (oracleInterpretation F) x j := by
    intro g p
    induction p with
    | empty => intro j; exact j.elim0
    | gate p line ih =>
      rcases line with ⟨op | i, wires⟩
      · intro j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [substOraclesProgram, Fin.lastCases_last, Program.eval_gate_last]
          change (Program.gate _ _).eval Boolean.interpretation x (Fin.last _) = _
          rw [Program.eval_gate_last]
          change Boolean.interpretation op _ = Boolean.interpretation op _
          congr 1
          funext a
          exact trace_mapW_eq F x p _ _ ih (wires a)
        · simp only [substOraclesProgram, Fin.lastCases_castSucc, Program.trace_gate_castSucc,
            Program.eval_gate_castSucc]
          exact ih j'
      · intro j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [substOraclesProgram, Fin.lastCases_last, Program.eval_gate_last]
          rw [Program.trace_append_appendedWire]
          change (impl i).eval Boolean.interpretation _ 0 = F i _
          dsimp only [F]
          congr 1
          funext a
          exact trace_mapW_eq F x p _ _ ih (wires a)
        · simp only [substOraclesProgram, Fin.lastCases_castSucc, Program.eval_gate_castSucc]
          rw [Program.trace_append_castAdd]
          exact ih j'
  funext k
  unfold Circuit.eval substOracles
  dsimp only [Function.comp_apply]
  cases hw : c.outputs k with
  | input inp => rfl
  | gate j => exact hprog c.program j

/-- A Boolean function `h` has `(t, q)`-relative circuit complexity with respect to an oracle
family `F` when computed by an oracle-aided circuit of size `≤ t` with `≤ q` oracle gates. -/
@[expose] def HasRelativeComplexity {n o : ℕ} {ι : Type*}
    (F : ι → (Fin n → Bool) → Bool) (h : (Fin n → Bool) → Fin o → Bool) (t q : ℕ) : Prop :=
  ∃ c : Circuit (oracleSignature n ι) n o,
    c.size ≤ t ∧ oracleCount c ≤ q ∧ c.eval (oracleInterpretation F) = h

/-- A `k`-part partition `part : (Fin n → Bool) → Fin k` has `(t, q)`-partition complexity with
respect to `F` when its one-hot membership indicators `fun x j ↦ decide (part x = j)` have
`(t, q)`-relative complexity. -/
@[expose] def HasPartitionComplexity {n k : ℕ} {ι : Type*}
    (F : ι → (Fin n → Bool) → Bool) (part : (Fin n → Bool) → Fin k) (t q : ℕ) : Prop :=
  HasRelativeComplexity F (fun x j ↦ decide (part x = j)) t q

/-- A `K`-state one-hot program: starts in `init : Fin K`, and each step `(j0, j1, gate)` moves
inputs currently in state `j0` to state `j1` whenever `gate` (`none` = constant `true`,
`some i` = `F i x`) fires. -/
@[ext]
structure OneHotProgram (ι : Type*) (K : ℕ) where
  /-- Initial state before any updates. -/
  init : Fin K
  /-- Ordered list of transition commands `(source, target, optional oracle gate)`. -/
  steps : List (Fin K × Fin K × Option ι)

/-- Number of oracle calls made by a `OneHotProgram`. -/
def OneHotProgram.numCalls {ι : Type*} {K : ℕ} (prog : OneHotProgram ι K) : ℕ :=
  (prog.steps.filter fun cmd ↦ cmd.2.2.isSome).length

/-- Oracle calls never exceed total step count. -/
theorem OneHotProgram.numCalls_le_length {ι : Type*} {K : ℕ} (prog : OneHotProgram ι K) :
    prog.numCalls ≤ prog.steps.length :=
  List.length_filter_le _ _

/-- Single-step state transition of a `OneHotProgram`. -/
def oneHotStep {X ι : Type*} {K : ℕ} (F : ι → X → Bool) (x : X)
    (st : Fin K) (cmd : Fin K × Fin K × Option ι) : Fin K :=
  let b := match cmd.2.2 with
    | none => true
    | some i => F i x
  if st = cmd.1 && b then cmd.2.1 else st

/-- Evaluate a `OneHotProgram` on input `x`, returning its final state in `Fin K`. -/
def OneHotProgram.eval {X ι : Type*} {K : ℕ} (F : ι → X → Bool)
    (prog : OneHotProgram ι K) (x : X) : Fin K :=
  prog.steps.foldl (oneHotStep F x) prog.init

/-- Constant-output Boolean circuit of size `1` returning `b` on `n` inputs. -/
def constBoolCircuit (n : ℕ) (b : Bool) : Circuit Boolean.signature n 1 where
  size := 1
  program := Program.empty.gate ⟨.const b, Fin.elim0⟩
  outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_one⟩

/-- `constBoolCircuit` has size `1`. -/
@[simp]
theorem size_constBoolCircuit (n : ℕ) (b : Bool) : (constBoolCircuit n b).size = 1 := by
  unfold constBoolCircuit; rfl

/-- `constBoolCircuit` evaluates to `b`. -/
@[simp]
theorem eval_constBoolCircuit (n : ℕ) (b : Bool) (x : Fin n → Bool) (o : Fin 1) :
    (constBoolCircuit n b).eval Boolean.interpretation x o = b := by
  unfold constBoolCircuit
  rfl

private def initOneHotBoolCircuit (n K : ℕ) (init : Fin K) : Circuit Boolean.signature n K where
  size := 2
  program :=
    ((Program.empty : Program Boolean.signature n 0).gate ⟨Boolean.Op.const true, Fin.elim0⟩).gate
      ⟨Boolean.Op.const false, Fin.elim0⟩
  outputs := fun j ↦ if j = init then .gate ⟨0, by omega⟩ else .gate ⟨1, by omega⟩

private theorem eval_initOneHotBoolCircuit (n K : ℕ) (init : Fin K) (x : Fin n → Bool)
    (j : Fin K) :
    (initOneHotBoolCircuit n K init).eval Boolean.interpretation x j = decide (init = j) := by
  unfold Circuit.eval initOneHotBoolCircuit
  dsimp only [Function.comp_apply]
  by_cases hj : j = init
  · subst hj
    simp only [↓reduceIte, decide_true]
    change (Program.gate _ _).eval Boolean.interpretation x (Fin.castSucc (Fin.last 0)) = true
    rw [Program.eval_gate_castSucc, Program.eval_gate_last]
    rfl
  · simp only [hj, ↓reduceIte, decide_eq_false (Ne.symm hj)]
    change (Program.gate _ _).eval Boolean.interpretation x (Fin.last 1) = false
    rw [Program.eval_gate_last]
    rfl

private def stepProg (K : ℕ) (j0 j1 : Fin K) : Program Boolean.signature (K + 1) 4 :=
  let w0 : Wire (K + 1) 0 := .input j0.castSucc
  let wg : Wire (K + 1) 0 := .input (Fin.last K)
  let p1 : Program Boolean.signature (K + 1) 1 :=
    (Program.empty : Program Boolean.signature (K + 1) 0).gate ⟨Boolean.Op.and, ![w0, wg]⟩
  let p2 : Program Boolean.signature (K + 1) 2 :=
    p1.gate ⟨Boolean.Op.not, ![.gate ⟨0, by omega⟩]⟩
  let p3 : Program Boolean.signature (K + 1) 3 :=
    p2.gate ⟨Boolean.Op.and, ![.input j0.castSucc, .gate ⟨1, by omega⟩]⟩
  p3.gate ⟨Boolean.Op.or, ![.input j1.castSucc, .gate ⟨0, by omega⟩]⟩

private def stepGadget (K : ℕ) (j0 j1 : Fin K) : Circuit Boolean.signature (K + 1) K :=
  if j1 = j0 then
    Circuit.wiring Boolean.signature Fin.castSucc
  else
    ⟨stepProg K j0 j1, fun j ↦
      if j = j0 then .gate ⟨2, by omega⟩
      else if j = j1 then .gate ⟨3, by omega⟩
      else .input j.castSucc⟩

private theorem size_stepGadget_le (K : ℕ) (j0 j1 : Fin K) :
    (stepGadget K j0 j1).size ≤ 4 := by
  unfold stepGadget
  split_ifs <;> simp

private theorem eval_stepProg_two (K : ℕ) (j0 j1 : Fin K) (u : Fin (K + 1) → Bool) :
    (stepProg K j0 j1).eval Boolean.interpretation u ⟨2, by omega⟩ =
      (u j0.castSucc && !(u j0.castSucc && u (Fin.last K))) := by
  unfold stepProg
  change (Program.gate _ _).eval Boolean.interpretation u (Fin.castSucc (Fin.last 2)) = _
  rw [Program.eval_gate_castSucc, Program.eval_gate_last]
  change (u j0.castSucc &&
    (Program.gate _ _).eval Boolean.interpretation u (Fin.last 1)) = _
  rw [Program.eval_gate_last]
  change (u j0.castSucc &&
    !((Program.gate _ _).eval Boolean.interpretation u (Fin.last 0))) = _
  rw [Program.eval_gate_last]
  rfl

private theorem eval_stepProg_three (K : ℕ) (j0 j1 : Fin K) (u : Fin (K + 1) → Bool) :
    (stepProg K j0 j1).eval Boolean.interpretation u ⟨3, by omega⟩ =
      (u j1.castSucc || (u j0.castSucc && u (Fin.last K))) := by
  unfold stepProg
  change (Program.gate _ _).eval Boolean.interpretation u (Fin.last 3) = _
  rw [Program.eval_gate_last]
  change (u j1.castSucc ||
    (Program.gate _ _).eval Boolean.interpretation u (Fin.castSucc (Fin.castSucc (Fin.last 0)))) = _
  rw [Program.eval_gate_castSucc, Program.eval_gate_castSucc, Program.eval_gate_last]
  rfl

private theorem eval_stepGadget (K : ℕ) (j0 j1 st : Fin K) (b : Bool)
    (u : Fin (K + 1) → Bool)
    (hu_st : ∀ j : Fin K, u j.castSucc = decide (st = j))
    (hu_b : u (Fin.last K) = b) (j : Fin K) :
    (stepGadget K j0 j1).eval Boolean.interpretation u j =
      decide ((if st = j0 && b then j1 else st) = j) := by
  unfold stepGadget
  by_cases hjeq : j1 = j0
  · simp only [hjeq, ↓reduceIte, Circuit.eval_wiring, Function.comp_apply, hu_st]
    by_cases hcond : (st = j0 && b) = true
    · have hst : st = j0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).1
      simp [hst]
    · simp [hcond]
  · simp only [hjeq, ↓reduceIte]
    unfold Circuit.eval
    dsimp only [Function.comp_apply]
    by_cases hjj0 : j = j0
    · simp only [hjj0, ↓reduceIte]
      subst hjj0
      change (stepProg K j j1).eval Boolean.interpretation u ⟨2, by omega⟩ = _
      rw [eval_stepProg_two, hu_st j, hu_b]
      by_cases hst : st = j
      · subst hst; cases b <;> simp [hjeq]
      · simp [hst]
    · simp only [hjj0, ↓reduceIte]
      by_cases hjj1 : j = j1
      · simp only [hjj1, ↓reduceIte]
        subst hjj1
        change (stepProg K j0 j).eval Boolean.interpretation u ⟨3, by omega⟩ = _
        rw [eval_stepProg_three, hu_st j, hu_st j0, hu_b]
        by_cases hst0 : st = j0
        · subst hst0; cases b <;> simp
        · simp [hst0]
      · simp only [hjj1, ↓reduceIte]
        change u j.castSucc = _
        rw [hu_st j]
        by_cases hst0 : st = j0
        · subst hst0; cases b <;> simp [Ne.symm hjj0, Ne.symm hjj1]
        · simp [hst0]

private def projectProgram (K : ℕ) (post : Fin K → Bool) :
    (r : ℕ) → r ≤ K → Program Boolean.signature K (r + 1)
  | 0, _ => Program.empty.gate ⟨.const false, Fin.elim0⟩
  | r + 1, hr =>
    let p := projectProgram K post r (by omega)
    let cur : Wire K (r + 1) :=
      if post ⟨r, by omega⟩ then .input ⟨r, by omega⟩ else .gate ⟨0, by omega⟩
    p.gate ⟨.or, ![.gate ⟨r, by omega⟩, cur]⟩

/-- `(K + 1)`-gate Boolean post-processing circuit computing `post st` from a `K`-wire one-hot
bank. -/
def projectGadget (K : ℕ) (post : Fin K → Bool) : Circuit Boolean.signature K 1 where
  size := K + 1
  program := projectProgram K post K le_rfl
  outputs := fun _ ↦ .gate ⟨K, by omega⟩

/-- `projectGadget` has size `K + 1`. -/
@[simp]
theorem size_projectGadget (K : ℕ) (post : Fin K → Bool) :
    (projectGadget K post).size = K + 1 := by
  unfold projectGadget; rfl

private theorem eval_projectProgram_zero (K : ℕ) (post : Fin K → Bool) (u : Fin K → Bool) :
    (r : ℕ) → (hr : r ≤ K) →
      (projectProgram K post r hr).eval Boolean.interpretation u ⟨0, by omega⟩ = false
  | 0, _ => rfl
  | r + 1, hr => by
    change (Program.gate _ _).eval Boolean.interpretation u (Fin.castSucc ⟨0, by omega⟩) = false
    rw [Program.eval_gate_castSucc]
    exact eval_projectProgram_zero K post u r (by omega)

/-- `projectGadget` computes `post st` on the one-hot indicator vector of `st`. -/
theorem eval_projectGadget (K : ℕ) (post : Fin K → Bool) (st : Fin K) (u : Fin K → Bool)
    (hu : ∀ j : Fin K, u j = decide (st = j)) (o : Fin 1) :
    (projectGadget K post).eval Boolean.interpretation u o = post st := by
  have hrow : ∀ (r : ℕ) (hr : r ≤ K),
      (projectProgram K post r hr).eval Boolean.interpretation u ⟨r, by omega⟩ =
        decide (st.val < r ∧ post st = true) := by
    intro r
    induction r with
    | zero =>
      intro hr
      change false = decide (st.val < 0 ∧ post st = true)
      simp
    | succ r ih =>
      intro hr
      have hlast : (⟨r + 1, by omega⟩ : Fin (r + 2)) = Fin.last (r + 1) := rfl
      rw [hlast]
      unfold projectProgram
      rw [Program.eval_gate_last]
      have hprev : (projectProgram K post r (by omega)).eval Boolean.interpretation u
          ⟨r, by omega⟩ = decide (st.val < r ∧ post st = true) := ih (by omega)
      change ((projectProgram K post r (by omega)).eval Boolean.interpretation u ⟨r, by omega⟩ ||
        Wire.elim u ((projectProgram K post r (by omega)).eval Boolean.interpretation u)
          (if post ⟨r, by omega⟩ then Wire.input ⟨r, by omega⟩ else Wire.gate ⟨0, by omega⟩)) = _
      rw [hprev]
      cases hp : post ⟨r, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Wire.elim_gate, eval_projectProgram_zero,
          Bool.or_false]
        by_cases hst : st = ⟨r, by omega⟩
        · subst hst; simp [hp]
        · have hne : st.val ≠ r := fun h ↦ hst (Fin.ext h)
          have hiff : st.val < r ↔ st.val < r + 1 := by omega
          simp [hiff]
      · simp only [↓reduceIte, Wire.elim_input, hu]
        by_cases hst : st = ⟨r, by omega⟩
        · subst hst; simp [hp]
        · have hne : st.val ≠ r := fun h ↦ hst (Fin.ext h)
          have hiff : st.val < r ↔ st.val < r + 1 := by omega
          simp [hst, hiff]
  unfold Circuit.eval projectGadget Program.trace
  dsimp only [Function.comp_apply, Wire.elim_gate]
  rw [hrow K le_rfl]
  cases h : post st <;> simp [st.isLt]

/-- Compile a `OneHotProgram ι K` into an oracle-aided `Cslib.Circuits.Circuit` outputting the
`K` one-hot partition membership wires. -/
def OneHotProgram.compileOracleCircuit {K : ℕ} {ι : Type*} (n : ℕ)
    (prog : OneHotProgram ι K) : Circuit (oracleSignature n ι) n K :=
  prog.steps.foldl
    (fun B cmd ↦
      let gateC : Circuit (oracleSignature n ι) n 1 := match cmd.2.2 with
        | none => liftBoolCircuit (n := n) (constBoolCircuit n true)
        | some i => oracleGateCircuit i
      let stepC : Circuit (oracleSignature n ι) (K + 1) K :=
        liftBoolCircuit (n := n) (stepGadget K cmd.1 cmd.2.1)
      stepC.comp (B.append gateC))
    (liftBoolCircuit (n := n) (initOneHotBoolCircuit n K prog.init))

/-- Semantic correctness of `OneHotProgram.compileOracleCircuit`. -/
theorem OneHotProgram.compileOracleCircuit_eval {K : ℕ} {ι : Type*} (n : ℕ)
    (prog : OneHotProgram ι K) (F : ι → (Fin n → Bool) → Bool) (x : Fin n → Bool) (j : Fin K) :
    (prog.compileOracleCircuit n).eval (oracleInterpretation F) x j =
      decide (prog.eval F x = j) := by
  rcases prog with ⟨init, steps⟩
  unfold OneHotProgram.compileOracleCircuit OneHotProgram.eval
  dsimp only
  induction steps using List.reverseRecOn generalizing j with
  | nil =>
    simp only [List.foldl_nil, eval_liftBoolCircuit]
    exact eval_initOneHotBoolCircuit n K init x j
  | append_singleton l cmd ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [Circuit.eval_comp, eval_liftBoolCircuit]
    set b : Bool := match cmd.2.2 with | none => true | some i => F i x
    have hgate_eval :
        (match cmd.2.2 with
          | none => liftBoolCircuit (n := n) (constBoolCircuit n true)
          | some i => oracleGateCircuit i).eval (oracleInterpretation F) x 0 = b := by
      cases hcmd : cmd.2.2 <;> simp [b, hcmd]
    refine eval_stepGadget K cmd.1 cmd.2.1 (l.foldl (oneHotStep F x) init) b _ ?_ ?_ j
    · intro k
      rw [Circuit.eval_append]
      change Fin.append _ _ (Fin.castAdd 1 k) = _
      rw [Fin.append_left]
      exact ih k
    · rw [Circuit.eval_append]
      change Fin.append _ _ (Fin.natAdd K (0 : Fin 1)) = b
      rw [Fin.append_right]
      exact hgate_eval

/-- Gate-count bound for `OneHotProgram.compileOracleCircuit`: at most `2 + 5 * steps.length`. -/
theorem OneHotProgram.compileOracleCircuit_size {K : ℕ} {ι : Type*} (n : ℕ)
    (prog : OneHotProgram ι K) :
    (prog.compileOracleCircuit n).size ≤ 2 + 5 * prog.steps.length := by
  rcases prog with ⟨init, steps⟩
  unfold OneHotProgram.compileOracleCircuit
  dsimp only
  induction steps using List.reverseRecOn with
  | nil => simp [initOneHotBoolCircuit]
  | append_singleton l cmd ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, Circuit.size_comp, Circuit.size_append, size_liftBoolCircuit]
    have hgate : (match cmd.2.2 with
        | none => liftBoolCircuit (n := n) (constBoolCircuit n true)
        | some i => oracleGateCircuit i).size = 1 := by
      cases cmd.2.2 <;> simp
    have hst : (stepGadget K cmd.1 cmd.2.1).size ≤ 4 := size_stepGadget_le K cmd.1 cmd.2.1
    rw [hgate]
    omega

/-- Oracle-gate bound for `OneHotProgram.compileOracleCircuit`: exactly `prog.numCalls`. -/
theorem OneHotProgram.compileOracleCircuit_oracleCount {K : ℕ} {ι : Type*} (n : ℕ)
    (prog : OneHotProgram ι K) :
    oracleCount (prog.compileOracleCircuit n) = prog.numCalls := by
  rcases prog with ⟨init, steps⟩
  unfold OneHotProgram.compileOracleCircuit OneHotProgram.numCalls
  dsimp only
  induction steps using List.reverseRecOn with
  | nil => simp
  | append_singleton l cmd ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append,
      List.filter_cons, List.filter_nil, List.length_append, oracleCount_comp_liftBool,
      oracleCount_append, ih]
    cases cmd.2.2 <;> simp

/-- Compile a `OneHotProgram ι K` composed with a Boolean post-processor `post : Fin K → Bool`
into a single-output oracle-aided circuit. -/
def OneHotProgram.compilePostOracleCircuit {K : ℕ} {ι : Type*} (n : ℕ)
    (prog : OneHotProgram ι K) (post : Fin K → Bool) : Circuit (oracleSignature n ι) n 1 :=
  (liftBoolCircuit (n := n) (projectGadget K post)).comp (prog.compileOracleCircuit n)

/-- Semantic correctness of `OneHotProgram.compilePostOracleCircuit`. -/
theorem OneHotProgram.compilePostOracleCircuit_eval {K : ℕ} {ι : Type*} (n : ℕ)
    (prog : OneHotProgram ι K) (post : Fin K → Bool)
    (F : ι → (Fin n → Bool) → Bool) (x : Fin n → Bool) (o : Fin 1) :
    (prog.compilePostOracleCircuit n post).eval (oracleInterpretation F) x o =
      post (prog.eval F x) := by
  unfold OneHotProgram.compilePostOracleCircuit
  rw [Circuit.eval_comp, eval_liftBoolCircuit]
  exact eval_projectGadget K post (prog.eval F x) _ (prog.compileOracleCircuit_eval n F x) o

/-- Gate-count bound for `OneHotProgram.compilePostOracleCircuit`. -/
theorem OneHotProgram.compilePostOracleCircuit_size {K : ℕ} {ι : Type*} (n : ℕ)
    (prog : OneHotProgram ι K) (post : Fin K → Bool) :
    (prog.compilePostOracleCircuit n post).size ≤ 2 + 5 * prog.steps.length + (K + 1) := by
  unfold OneHotProgram.compilePostOracleCircuit
  rw [Circuit.size_comp, size_liftBoolCircuit, size_projectGadget]
  have h1 := prog.compileOracleCircuit_size n
  omega

/-- Oracle-gate count of `OneHotProgram.compilePostOracleCircuit` equals `prog.numCalls`. -/
theorem OneHotProgram.compilePostOracleCircuit_oracleCount {K : ℕ} {ι : Type*} (n : ℕ)
    (prog : OneHotProgram ι K) (post : Fin K → Bool) :
    oracleCount (prog.compilePostOracleCircuit n post) = prog.numCalls := by
  unfold OneHotProgram.compilePostOracleCircuit
  rw [oracleCount_comp_liftBool, prog.compileOracleCircuit_oracleCount n]

/-- Compile a `OneHotProgram ι K` with post-processor `post` and concrete Boolean-circuit oracle
implementations `impl : ι → Circuit Boolean.signature n 1` into a plain `Cslib.Circuits.Circuit`. -/
def OneHotProgram.compileBoolCircuit {n K : ℕ} {ι : Type*}
    (impl : ι → Circuit Boolean.signature n 1)
    (prog : OneHotProgram ι K) (post : Fin K → Bool) : Circuit Boolean.signature n 1 :=
  substOracles (prog.compilePostOracleCircuit n post) impl

/-- Semantic correctness of `OneHotProgram.compileBoolCircuit`. -/
theorem OneHotProgram.compileBoolCircuit_eval {n K : ℕ} {ι : Type*}
    (impl : ι → Circuit Boolean.signature n 1)
    (prog : OneHotProgram ι K) (post : Fin K → Bool) (x : Fin n → Bool) :
    (prog.compileBoolCircuit impl post).eval Boolean.interpretation x 0 =
      post (prog.eval (fun i y ↦ (impl i).eval Boolean.interpretation y 0) x) := by
  unfold OneHotProgram.compileBoolCircuit
  rw [eval_substOracles]
  exact prog.compilePostOracleCircuit_eval n post _ x 0

/-- Size bound for `OneHotProgram.compileBoolCircuit`: at most
`2 + (s + 5) * prog.steps.length + (K + 1)` gates when every `impl i` has size `≤ s`. -/
theorem OneHotProgram.compileBoolCircuit_size {n K : ℕ} {ι : Type*}
    (impl : ι → Circuit Boolean.signature n 1)
    (prog : OneHotProgram ι K) (post : Fin K → Bool) (s : ℕ)
    (hs : ∀ i : ι, (impl i).size ≤ s) :
    (prog.compileBoolCircuit impl post).size ≤
      2 + (s + 5) * prog.steps.length + (K + 1) := by
  unfold OneHotProgram.compileBoolCircuit
  have h1 := size_substOracles_le (prog.compilePostOracleCircuit n post) impl s hs
  have h2 := prog.compilePostOracleCircuit_size n post
  have h3 := prog.compilePostOracleCircuit_oracleCount n post
  rw [h3] at h1
  have h4 := prog.numCalls_le_length
  have h5 : s * prog.numCalls ≤ s * prog.steps.length := Nat.mul_le_mul_left s h4
  have hmul : (s + 5) * prog.steps.length = s * prog.steps.length + 5 * prog.steps.length := by ring
  omega

/-- Every `OneHotProgram` witnesses `HasPartitionComplexity`. -/
theorem OneHotProgram.hasPartitionComplexity {n K : ℕ} {ι : Type*}
    (F : ι → (Fin n → Bool) → Bool) (prog : OneHotProgram ι K) :
    HasPartitionComplexity F (prog.eval F) (2 + 5 * prog.steps.length) prog.numCalls :=
  ⟨prog.compileOracleCircuit n, prog.compileOracleCircuit_size n,
    le_of_eq (prog.compileOracleCircuit_oracleCount n),
    funext₂ fun x j ↦ prog.compileOracleCircuit_eval n F x j⟩

/-- Post-processing a `OneHotProgram` partition with `post : Fin K → Bool` adds at most `K + 1`
gates and `0` oracle calls. -/
theorem OneHotProgram.hasRelativeComplexity_post {n K : ℕ} {ι : Type*}
    (F : ι → (Fin n → Bool) → Bool) (prog : OneHotProgram ι K) (post : Fin K → Bool) :
    HasRelativeComplexity F (fun x (_ : Fin 1) ↦ post (prog.eval F x))
      (2 + 5 * prog.steps.length + (K + 1)) prog.numCalls :=
  ⟨prog.compilePostOracleCircuit n post, prog.compilePostOracleCircuit_size n post,
    le_of_eq (prog.compilePostOracleCircuit_oracleCount n post),
    funext₂ fun x o ↦ prog.compilePostOracleCircuit_eval n post F x o⟩

end CslibFrontier.Computability.Circuit
