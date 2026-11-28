module

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Program
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic Circuits with Division Gates and Division Elimination

This module defines single-output commutative arithmetic circuits over a field `K` equipped with
binary addition, binary multiplication, binary division, and scalar constant gates, evaluated
partially in the rational function field `FractionRing (MvPolynomial (Fin n) K)` so that any
division by an identically zero polynomial yields `none`.

It provides:
- The circuit signature `arithDivSignature` and circuit type `ArithDivCircuit`.
- Partial rational-function semantics `evalRat`, well-definedness `WellDefined`, and polynomial
  computation `ComputesPoly`.
- Embedding of division-free circuits (`circuitToDiv`, `computesPoly_circuitToDiv`) and
  numerator-denominator normal form (`ofDivPair`, `evalRat_ofDivPair`,
  `computesPoly_ofDivPair_iff`).
- General Strassen-style division elimination (`divElimPair`), maintaining numerator and
  denominator wires for every gate with size at most `4 * c.size + 1` (`size_divElimPair_le`)
  and exact algebraic correctness (`divElimPair_correct`).
-/

public section

namespace CslibFrontier.Circuits.Arithmetic

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-- Gate operations of an arithmetic circuit with division gates over a field `K`. -/
inductive ArithDivOp (K : Type u) : Type u
  /-- Binary addition gate. -/
  | add
  /-- Binary multiplication gate. -/
  | mul
  /-- Binary division gate. -/
  | div
  /-- Nullary constant gate. -/
  | const (a : K)
  deriving DecidableEq

/-- Arity of each arithmetic-with-division gate operation. -/
abbrev ArithDivOp.arity {K : Type u} : ArithDivOp K → ℕ
  | .add | .mul | .div => 2
  | .const _ => 0

/-- Signature of commutative arithmetic circuits with division gates over `K`. -/
abbrev arithDivSignature (K : Type u) : Signature.{u} :=
  ⟨ArithDivOp K, ArithDivOp.arity⟩

/-- Single-output arithmetic circuit with division gates in `n` variables over `K`. -/
abbrev ArithDivCircuit (K : Type u) (n : ℕ) : Type u :=
  Circuit (arithDivSignature K) n 1

/-- Partial field arithmetic on `Option L` returning `none` upon division by `0` or whenever an
operand is `none`. -/
noncomputable def arithDivOptionInterp {K L : Type*} [Field L] (constant : K → L) :
    Interpretation (arithDivSignature K) (Option L)
  | .add, x => Option.bind (x 0) fun a => Option.map (a + ·) (x 1)
  | .mul, x => Option.bind (x 0) fun a => Option.map (a * ·) (x 1)
  | .div, x => Option.bind (x 0) fun a => Option.bind (x 1) fun b =>
      @ite _ (b = 0) (Classical.propDecidable _) none (some (a / b))
  | .const c, _ => some (constant c)

/-- Partial formal evaluation of a division circuit in the rational function field
`FractionRing (MvPolynomial (Fin n) K)`. Yields `none` if any division gate receives an
identically zero denominator. -/
noncomputable def evalRat {K : Type u} [Field K] {n : ℕ}
    (c : ArithDivCircuit K n) : Option (FractionRing (MvPolynomial (Fin n) K)) :=
  c.eval (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
    (fun i => some (algebraMap (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) (X i))) 0

/-- A division circuit is well-defined when its formal evaluation never divides by zero. -/
@[expose] def WellDefined {K : Type u} [Field K] {n : ℕ} (c : ArithDivCircuit K n) : Prop :=
  (evalRat c).isSome

/-- A division circuit computes a multivariate polynomial `p` when it is well-defined and
evaluates to `p` in the rational function field. -/
@[expose] def ComputesPoly {K : Type u} [Field K] {n : ℕ}
    (c : ArithDivCircuit K n) (p : MvPolynomial (Fin n) K) : Prop :=
  evalRat c = some (algebraMap (MvPolynomial (Fin n) K)
    (FractionRing (MvPolynomial (Fin n) K)) p)

theorem wellDefined_of_computesPoly {K : Type u} [Field K] {n : ℕ}
    {c : ArithDivCircuit K n} {p : MvPolynomial (Fin n) K} (h : ComputesPoly c p) :
    WellDefined c := by
  rw [WellDefined, h]
  rfl

/-- Lift a division-free program line into the division signature. -/
def lineToDiv {K : Type u} {n g : ℕ} (l : Line (arithSignature K) n g) :
    Line (arithDivSignature K) n g :=
  match l with
  | ⟨.add, w⟩ => ⟨.add, w⟩
  | ⟨.mul, w⟩ => ⟨.mul, w⟩
  | ⟨.const a, w⟩ => ⟨.const a, w⟩

/-- Lift a division-free program into the division signature. -/
def programToDiv {K : Type u} {n : ℕ} :
    ∀ {g : ℕ}, Program (arithSignature K) n g → Program (arithDivSignature K) n g
  | _, .empty => .empty
  | _, .gate p l => .gate (programToDiv p) (lineToDiv l)

/-- Lift a division-free arithmetic circuit to a division circuit of identical size. -/
def circuitToDiv {K : Type u} {n m : ℕ} (c : Circuit (arithSignature K) n m) :
    Circuit (arithDivSignature K) n m where
  size := c.size
  program := programToDiv c.program
  outputs := c.outputs

@[simp] theorem size_circuitToDiv {K : Type u} {n m : ℕ}
    (c : Circuit (arithSignature K) n m) : (circuitToDiv c).size = c.size := by rfl

private theorem trace_programToDiv {K : Type u} [Field K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (w : Wire n g) :
    (programToDiv p).trace
      (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
      (fun i => some (algebraMap (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) (X i))) w =
      some (algebraMap (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K))
        (p.trace (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X w)) := by
  induction p with
  | empty =>
    cases w with
    | input i => rfl
    | gate k => exact Fin.elim0 k
  | gate p l ih =>
    cases w with
    | input i => rfl
    | gate k =>
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp only [programToDiv, Program.trace_gate_last]
        cases l with
        | mk op wires =>
          cases op with
          | add =>
            simp only [lineToDiv, arithDivOptionInterp, arithInterpretationWith]
            rw [ih (wires 0), ih (wires 1)]
            simp [map_add]
          | mul =>
            simp only [lineToDiv, arithDivOptionInterp, arithInterpretationWith]
            rw [ih (wires 0), ih (wires 1)]
            simp [map_mul]
          | const a =>
            simp only [lineToDiv, arithDivOptionInterp, arithInterpretationWith]
            congr 1
      · change ((programToDiv p).gate (lineToDiv l)).trace _ _ (Wire.gate j).castSucc =
          some (algebraMap _ _ ((p.gate l).trace _ _ (Wire.gate j).castSucc))
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
        exact ih (Wire.gate j)

/-- A lifted division-free circuit computes its formal polynomial without dividing by zero. -/
theorem computesPoly_circuitToDiv {K : Type u} [Field K] {n : ℕ}
    (c : Circuit (arithSignature K) n 1) :
    ComputesPoly (circuitToDiv c) (c.polynomial 0) :=
  trace_programToDiv c.program (c.outputs 0)

/-- Single binary division gate computing `x 0 / x 1`. -/
def divGateCircuit (K : Type u) : Circuit (arithDivSignature K) 2 1 where
  size := 1
  program := .gate .empty ⟨.div, fun i => .input i⟩
  outputs := fun _ => .gate 0

/-- Construct a single-output division circuit `num / den` with one top division gate from two
division-free arithmetic circuits `num` and `den`. -/
def ofDivPair {K : Type u} {n : ℕ}
    (num den : Circuit (arithSignature K) n 1) : ArithDivCircuit K n :=
  (divGateCircuit K).comp ((circuitToDiv num).append (circuitToDiv den))

theorem size_ofDivPair {K : Type u} {n : ℕ} (num den : Circuit (arithSignature K) n 1) :
    (ofDivPair num den).size = num.size + den.size + 1 := by
  simp [ofDivPair, divGateCircuit, Circuit.size_comp, Circuit.size_append]

/-- Evaluation of `ofDivPair num den` in the rational function field. -/
theorem evalRat_ofDivPair {K : Type u} [Field K] {n : ℕ}
    (num den : Circuit (arithSignature K) n 1) :
    evalRat (ofDivPair num den) =
      @ite _ (den.polynomial 0 = 0) (Classical.propDecidable _) none
        (some (algebraMap (MvPolynomial (Fin n) K)
            (FractionRing (MvPolynomial (Fin n) K)) (num.polynomial 0) /
          algebraMap (MvPolynomial (Fin n) K)
            (FractionRing (MvPolynomial (Fin n) K)) (den.polynomial 0))) := by
  classical
  let φ := algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hnum : evalRat (circuitToDiv num) = some (φ (num.polynomial 0)) :=
    computesPoly_circuitToDiv num
  have hden : evalRat (circuitToDiv den) = some (φ (den.polynomial 0)) :=
    computesPoly_circuitToDiv den
  have h0 : Fin.append
      ((circuitToDiv num).eval
        (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
        (fun i => some (φ (X i))))
      ((circuitToDiv den).eval
        (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
        (fun i => some (φ (X i)))) (0 : Fin 2) = some (φ (num.polynomial 0)) := hnum
  have h1 : Fin.append
      ((circuitToDiv num).eval
        (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
        (fun i => some (φ (X i))))
      ((circuitToDiv den).eval
        (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
        (fun i => some (φ (X i)))) (1 : Fin 2) = some (φ (den.polynomial 0)) := hden
  have hcomp : evalRat (ofDivPair num den) =
      arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))) .div
        (Fin.append
          ((circuitToDiv num).eval
            (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
            (fun i => some (φ (X i))))
          ((circuitToDiv den).eval
            (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
            (fun i => some (φ (X i))))) := by
    simp only [evalRat, ofDivPair, Circuit.eval_comp, Circuit.eval_append]
    rfl
  rw [hcomp]
  simp only [arithDivOptionInterp, h0, h1, Option.bind_some]
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  by_cases hzero : den.polynomial 0 = 0
  · simp [hzero]
  · have hne : φ (den.polynomial 0) ≠ 0 := fun h => hzero (hinj (h.trans (map_zero φ).symm))
    simp [hzero, hne, φ]

/-- `ofDivPair num den` computes `p` iff `den ≠ 0` and `num = den * p`. -/
theorem computesPoly_ofDivPair_iff {K : Type u} [Field K] {n : ℕ}
    (num den : Circuit (arithSignature K) n 1) (p : MvPolynomial (Fin n) K) :
    ComputesPoly (ofDivPair num den) p ↔
      den.polynomial 0 ≠ 0 ∧ num.polynomial 0 = den.polynomial 0 * p := by
  classical
  let φ := algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  rw [ComputesPoly, evalRat_ofDivPair]
  by_cases hd : den.polynomial 0 = 0
  · simp [hd]
  · have hne : φ (den.polynomial 0) ≠ 0 := fun h => hd (hinj (h.trans (map_zero φ).symm))
    simp only [hd, ↓reduceIte, Option.some.injEq, ne_eq, not_false_eq_true, true_and]
    rw [div_eq_iff hne, mul_comm, ← map_mul]
    exact ⟨fun h => hinj h, fun h => congrArg φ h⟩

private structure DivElimState (K : Type u) (n g : ℕ) where
  size : ℕ
  prog : Program (arithSignature K) n size
  numWire : Wire n g → Wire n size
  denWire : Wire n g → Wire n size

private def divElimProg {K : Type u} [One K] {n : ℕ} :
    ∀ {g : ℕ}, Program (arithDivSignature K) n g → DivElimState K n g
  | _, .empty =>
    { size := 1
      prog := .gate .empty ⟨.const 1, Fin.elim0⟩
      numWire := fun w => match w with
        | .input i => .input i
        | .gate k => Fin.elim0 k
      denWire := fun _ => .gate 0 }
  | g + 1, .gate p l =>
    let st := divElimProg p
    match l with
    | ⟨.const a, _⟩ =>
      let p1 := st.prog.gate ⟨.const a, Fin.elim0⟩
      let p2 := p1.gate ⟨.const 1, Fin.elim0⟩
      { size := st.size + 2
        prog := p2
        numWire := fun w => match w with
          | .input i => (st.numWire (.input i)).castAdd 2
          | .gate k => Fin.lastCases (.gate ⟨st.size, by omega⟩)
              (fun j => (st.numWire (.gate j)).castAdd 2) k
        denWire := fun w => match w with
          | .input i => (st.denWire (.input i)).castAdd 2
          | .gate k => Fin.lastCases (.gate ⟨st.size + 1, by omega⟩)
              (fun j => (st.denWire (.gate j)).castAdd 2) k }
    | ⟨.add, ws⟩ =>
      let n0 := st.numWire (ws 0)
      let d0 := st.denWire (ws 0)
      let n1 := st.numWire (ws 1)
      let d1 := st.denWire (ws 1)
      let p1 := st.prog.gate ⟨.mul, ![n0, d1]⟩
      let p2 := p1.gate ⟨.mul, ![n1.castAdd 1, d0.castAdd 1]⟩
      let p3 := p2.gate ⟨.add, ![.gate ⟨st.size, by omega⟩, .gate ⟨st.size + 1, by omega⟩]⟩
      let p4 := p3.gate ⟨.mul, ![d0.castAdd 3, d1.castAdd 3]⟩
      { size := st.size + 4
        prog := p4
        numWire := fun w => match w with
          | .input i => (st.numWire (.input i)).castAdd 4
          | .gate k => Fin.lastCases (.gate ⟨st.size + 2, by omega⟩)
              (fun j => (st.numWire (.gate j)).castAdd 4) k
        denWire := fun w => match w with
          | .input i => (st.denWire (.input i)).castAdd 4
          | .gate k => Fin.lastCases (.gate ⟨st.size + 3, by omega⟩)
              (fun j => (st.denWire (.gate j)).castAdd 4) k }
    | ⟨.mul, ws⟩ =>
      let n0 := st.numWire (ws 0)
      let d0 := st.denWire (ws 0)
      let n1 := st.numWire (ws 1)
      let d1 := st.denWire (ws 1)
      let p1 := st.prog.gate ⟨.mul, ![n0, n1]⟩
      let p2 := p1.gate ⟨.mul, ![d0.castAdd 1, d1.castAdd 1]⟩
      { size := st.size + 2
        prog := p2
        numWire := fun w => match w with
          | .input i => (st.numWire (.input i)).castAdd 2
          | .gate k => Fin.lastCases (.gate ⟨st.size, by omega⟩)
              (fun j => (st.numWire (.gate j)).castAdd 2) k
        denWire := fun w => match w with
          | .input i => (st.denWire (.input i)).castAdd 2
          | .gate k => Fin.lastCases (.gate ⟨st.size + 1, by omega⟩)
              (fun j => (st.denWire (.gate j)).castAdd 2) k }
    | ⟨.div, ws⟩ =>
      let n0 := st.numWire (ws 0)
      let d0 := st.denWire (ws 0)
      let n1 := st.numWire (ws 1)
      let d1 := st.denWire (ws 1)
      let p1 := st.prog.gate ⟨.mul, ![n0, d1]⟩
      let p2 := p1.gate ⟨.mul, ![d0.castAdd 1, n1.castAdd 1]⟩
      { size := st.size + 2
        prog := p2
        numWire := fun w => match w with
          | .input i => (st.numWire (.input i)).castAdd 2
          | .gate k => Fin.lastCases (.gate ⟨st.size, by omega⟩)
              (fun j => (st.numWire (.gate j)).castAdd 2) k
        denWire := fun w => match w with
          | .input i => (st.denWire (.input i)).castAdd 2
          | .gate k => Fin.lastCases (.gate ⟨st.size + 1, by omega⟩)
              (fun j => (st.denWire (.gate j)).castAdd 2) k }

private theorem divElimProg_size_le {K : Type u} [One K] {n : ℕ} :
    ∀ {g : ℕ} (p : Program (arithDivSignature K) n g), (divElimProg p).size ≤ 4 * g + 1
  | _, .empty => by simp [divElimProg]
  | g + 1, .gate p l => by
    have ih := divElimProg_size_le p
    rcases l with ⟨op, ws⟩
    cases op <;> simp only [divElimProg] <;> omega

private theorem trace_castAdd_step {σ : Signature} {U : Type*} {n s : ℕ} (p : Program σ n s)
    (l : Line σ n s) (I : Interpretation σ U) (x : Fin n → U) (w : Wire n s) :
    (p.gate l).trace I x (w.castAdd 1) = p.trace I x w :=
  Program.trace_gate_castSucc p l I x w

private theorem divElimProg_correct {K : Type u} [Field K] {n : ℕ} :
    ∀ {g : ℕ} (p : Program (arithDivSignature K) n g) (w : Wire n g)
      (r : FractionRing (MvPolynomial (Fin n) K)),
      p.trace (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
        (fun i => some (algebraMap (MvPolynomial (Fin n) K)
          (FractionRing (MvPolynomial (Fin n) K)) (X i))) w = some r →
      let st := divElimProg p
      let N := st.prog.trace (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
        X (st.numWire w)
      let D := st.prog.trace (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
        X (st.denWire w)
      D ≠ 0 ∧ r = algebraMap (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) N /
        algebraMap (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) D
  | _, .empty, w, r, hr => by
    cases w with
    | input i =>
      simp only [Program.trace_input, Option.some.injEq] at hr
      subst hr
      dsimp only [divElimProg]
      have h1 : (Program.empty.gate
          (⟨ArithOp.const (1 : K), Fin.elim0⟩ : Line (arithSignature K) n 0)).trace
          (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X (.gate 0) = 1 := by
        change (Program.empty.gate
          (⟨ArithOp.const (1 : K), Fin.elim0⟩ : Line (arithSignature K) n 0)).trace
          (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X (.gate (Fin.last 0)) = 1
        rw [Program.trace_gate_last]
        simp [arithInterpretationWith]
      rw [Program.trace_input, h1]
      simp
    | gate k => exact Fin.elim0 k
  | g + 1, .gate p l, w, r, hr => by
    let φ := algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
    have hinj : Function.Injective φ := IsFractionRing.injective _ _
    have hmap_ne : ∀ q : MvPolynomial (Fin n) K, q ≠ 0 → φ q ≠ 0 :=
      fun q hq h0 => hq (hinj (h0.trans (map_zero φ).symm))
    let I := arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)
    let J := arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K)))
    let xJ : Fin n → Option (FractionRing (MvPolynomial (Fin n) K)) :=
      fun i => some (φ (X i))
    let st := divElimProg p
    have hcast2 : ∀ (l₁ : Line (arithSignature K) n st.size)
        (l₂ : Line (arithSignature K) n (st.size + 1)) (u : Wire n st.size),
        ((st.prog.gate l₁).gate l₂).trace I X (u.castAdd 2) = st.prog.trace I X u := by
      intro l₁ l₂ u
      have hw : u.castAdd 2 = (u.castAdd 1).castAdd 1 := by
        cases u <;> simp [Wire.castAdd, Fin.ext_iff]
      rw [hw, trace_castAdd_step, trace_castAdd_step]
    have hcast4 : ∀ (l₁ : Line (arithSignature K) n st.size)
        (l₂ : Line (arithSignature K) n (st.size + 1))
        (l₃ : Line (arithSignature K) n (st.size + 2))
        (l₄ : Line (arithSignature K) n (st.size + 3)) (u : Wire n st.size),
        ((((st.prog.gate l₁).gate l₂).gate l₃).gate l₄).trace I X (u.castAdd 4) =
          st.prog.trace I X u := by
      intro l₁ l₂ l₃ l₄ u
      have hw : u.castAdd 4 = (((u.castAdd 1).castAdd 1).castAdd 1).castAdd 1 := by
        cases u <;> simp [Wire.castAdd, Fin.ext_iff]
      rw [hw, trace_castAdd_step, trace_castAdd_step, trace_castAdd_step, trace_castAdd_step]
    rcases l with ⟨op, ws⟩
    cases w with
    | input i =>
      rw [Program.trace_input] at hr
      have hr' : p.trace J xJ (.input i) = some r := by rw [Program.trace_input]; exact hr
      have ih := divElimProg_correct p (.input i) r hr'
      cases op <;> dsimp only [divElimProg]
      · rw [hcast4, hcast4]; exact ih
      · rw [hcast2, hcast2]; exact ih
      · rw [hcast2, hcast2]; exact ih
      · rw [hcast2, hcast2]; exact ih
    | gate k =>
      revert hr
      refine Fin.lastCases (fun hr => ?_) (fun j hr => ?_) k
      · rw [Program.trace_gate_last] at hr
        cases op with
        | const a =>
          simp only [arithDivOptionInterp, Option.some.injEq] at hr
          subst hr
          dsimp only [divElimProg]
          simp only [Fin.lastCases_last]
          have hN : ((st.prog.gate ⟨.const a, Fin.elim0⟩).gate ⟨.const 1, Fin.elim0⟩).trace I X
              (.gate ⟨st.size, by omega⟩) = C a := by
            change ((st.prog.gate _).gate _).trace I X (Wire.gate (Fin.last st.size)).castSucc = _
            rw [Program.trace_gate_castSucc, Program.trace_gate_last]
            rfl
          have hD : ((st.prog.gate ⟨.const a, Fin.elim0⟩).gate ⟨.const 1, Fin.elim0⟩).trace I X
              (.gate ⟨st.size + 1, by omega⟩) = C 1 := by
            change ((st.prog.gate _).gate _).trace I X (.gate (Fin.last (st.size + 1))) = _
            rw [Program.trace_gate_last]
            rfl
          rw [hN, hD]
          refine ⟨by simp, ?_⟩
          simp [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)]
        | add =>
          simp only [arithDivOptionInterp] at hr
          cases h0 : p.trace J xJ (ws 0) with
          | none => change ((p.trace J xJ (ws 0)).bind _) = _ at hr; simp [h0] at hr
          | some r0 =>
            cases h1 : p.trace J xJ (ws 1) with
            | none =>
              change ((p.trace J xJ (ws 0)).bind fun a =>
                Option.map (a + ·) (p.trace J xJ (ws 1))) = _ at hr
              simp [h0, h1] at hr
            | some r1 =>
              change ((p.trace J xJ (ws 0)).bind fun a =>
                Option.map (a + ·) (p.trace J xJ (ws 1))) = some r at hr
              simp only [h0, h1, Option.bind_some, Option.map_some, Option.some.injEq] at hr
              subst hr
              obtain ⟨hd0, hr0⟩ := divElimProg_correct p (ws 0) r0 h0
              obtain ⟨hd1, hr1⟩ := divElimProg_correct p (ws 1) r1 h1
              dsimp only [divElimProg]
              simp only [Fin.lastCases_last]
              set n0 := st.prog.trace I X (st.numWire (ws 0))
              set d0 := st.prog.trace I X (st.denWire (ws 0))
              set n1 := st.prog.trace I X (st.numWire (ws 1))
              set d1 := st.prog.trace I X (st.denWire (ws 1))
              set p1 := st.prog.gate ⟨.mul, ![st.numWire (ws 0), st.denWire (ws 1)]⟩
              set p2 := p1.gate ⟨.mul, ![(st.numWire (ws 1)).castAdd 1,
                (st.denWire (ws 0)).castAdd 1]⟩
              set p3 := p2.gate ⟨.add, ![.gate ⟨st.size, by omega⟩,
                .gate ⟨st.size + 1, by omega⟩]⟩
              set p4 := p3.gate ⟨.mul, ![(st.denWire (ws 0)).castAdd 3,
                (st.denWire (ws 1)).castAdd 3]⟩
              have hg1 : p1.trace I X (.gate (Fin.last st.size)) = n0 * d1 := by
                rw [Program.trace_gate_last]; rfl
              have hg2 : p2.trace I X (.gate (Fin.last (st.size + 1))) = n1 * d0 := by
                rw [Program.trace_gate_last]
                change p1.trace I X ((st.numWire (ws 1)).castAdd 1) *
                  p1.trace I X ((st.denWire (ws 0)).castAdd 1) = n1 * d0
                rw [trace_castAdd_step, trace_castAdd_step]
              have hg3 : p3.trace I X (.gate (Fin.last (st.size + 2))) = n0 * d1 + n1 * d0 := by
                rw [Program.trace_gate_last]
                change p2.trace I X (Wire.gate (Fin.last st.size)).castSucc +
                  p2.trace I X (.gate (Fin.last (st.size + 1))) = _
                rw [Program.trace_gate_castSucc, hg1, hg2]
              have hN : p4.trace I X (.gate ⟨st.size + 2, by omega⟩) = n0 * d1 + n1 * d0 := by
                change p4.trace I X (Wire.gate (Fin.last (st.size + 2))).castSucc = _
                rw [Program.trace_gate_castSucc, hg3]
              have hD : p4.trace I X (.gate ⟨st.size + 3, by omega⟩) = d0 * d1 := by
                change p4.trace I X (.gate (Fin.last (st.size + 3))) = _
                rw [Program.trace_gate_last]
                have h3 : ∀ u : Wire n st.size,
                    p3.trace I X (u.castAdd 3) = st.prog.trace I X u := by
                  intro u
                  have hw : u.castAdd 3 = ((u.castAdd 1).castAdd 1).castAdd 1 := by
                    cases u <;> simp [Wire.castAdd, Fin.ext_iff]
                  rw [hw, trace_castAdd_step, trace_castAdd_step, trace_castAdd_step]
                change p3.trace I X ((st.denWire (ws 0)).castAdd 3) *
                  p3.trace I X ((st.denWire (ws 1)).castAdd 3) = _
                rw [h3, h3]
              rw [hN, hD]
              refine ⟨mul_ne_zero hd0 hd1, ?_⟩
              rw [hr0, hr1, div_add_div _ _ (hmap_ne d0 hd0) (hmap_ne d1 hd1)]
              simp only [map_add, map_mul, φ]
              ring
        | mul =>
          simp only [arithDivOptionInterp] at hr
          cases h0 : p.trace J xJ (ws 0) with
          | none => change ((p.trace J xJ (ws 0)).bind _) = _ at hr; simp [h0] at hr
          | some r0 =>
            cases h1 : p.trace J xJ (ws 1) with
            | none =>
              change ((p.trace J xJ (ws 0)).bind fun a =>
                Option.map (a * ·) (p.trace J xJ (ws 1))) = _ at hr
              simp [h0, h1] at hr
            | some r1 =>
              change ((p.trace J xJ (ws 0)).bind fun a =>
                Option.map (a * ·) (p.trace J xJ (ws 1))) = some r at hr
              simp only [h0, h1, Option.bind_some, Option.map_some, Option.some.injEq] at hr
              subst hr
              obtain ⟨hd0, hr0⟩ := divElimProg_correct p (ws 0) r0 h0
              obtain ⟨hd1, hr1⟩ := divElimProg_correct p (ws 1) r1 h1
              dsimp only [divElimProg]
              simp only [Fin.lastCases_last]
              set n0 := st.prog.trace I X (st.numWire (ws 0))
              set d0 := st.prog.trace I X (st.denWire (ws 0))
              set n1 := st.prog.trace I X (st.numWire (ws 1))
              set d1 := st.prog.trace I X (st.denWire (ws 1))
              set p1 := st.prog.gate ⟨.mul, ![st.numWire (ws 0), st.numWire (ws 1)]⟩
              set p2 := p1.gate ⟨.mul, ![(st.denWire (ws 0)).castAdd 1,
                (st.denWire (ws 1)).castAdd 1]⟩
              have hN : p2.trace I X (.gate ⟨st.size, by omega⟩) = n0 * n1 := by
                change p2.trace I X (Wire.gate (Fin.last st.size)).castSucc = _
                rw [Program.trace_gate_castSucc, Program.trace_gate_last]; rfl
              have hD : p2.trace I X (.gate ⟨st.size + 1, by omega⟩) = d0 * d1 := by
                change p2.trace I X (.gate (Fin.last (st.size + 1))) = _
                rw [Program.trace_gate_last]
                change p1.trace I X ((st.denWire (ws 0)).castAdd 1) *
                  p1.trace I X ((st.denWire (ws 1)).castAdd 1) = _
                rw [trace_castAdd_step, trace_castAdd_step]
              rw [hN, hD]
              refine ⟨mul_ne_zero hd0 hd1, ?_⟩
              rw [hr0, hr1, div_mul_div_comm]
              simp only [map_mul]
        | div =>
          simp only [arithDivOptionInterp] at hr
          cases h0 : p.trace J xJ (ws 0) with
          | none => change ((p.trace J xJ (ws 0)).bind _) = _ at hr; simp [h0] at hr
          | some r0 =>
            cases h1 : p.trace J xJ (ws 1) with
            | none =>
              change ((p.trace J xJ (ws 0)).bind fun a =>
                (p.trace J xJ (ws 1)).bind _) = _ at hr
              simp [h0, h1] at hr
            | some r1 =>
              dsimp only [J, xJ, φ] at h0 h1
              rw [h0, h1] at hr
              simp only [Option.bind_some] at hr
              by_cases hr1z : r1 = 0
              · simp [hr1z] at hr
              · simp only [hr1z, ↓reduceIte, Option.some.injEq] at hr
                subst hr
                obtain ⟨hd0, hr0⟩ := divElimProg_correct p (ws 0) r0 h0
                obtain ⟨hd1, hr1⟩ := divElimProg_correct p (ws 1) r1 h1
                have hn1 : st.prog.trace I X (st.numWire (ws 1)) ≠ 0 := by
                  intro hzero
                  apply hr1z
                  rw [hr1, hzero, map_zero, zero_div]
                dsimp only [divElimProg]
                simp only [Fin.lastCases_last]
                set n0 := st.prog.trace I X (st.numWire (ws 0))
                set d0 := st.prog.trace I X (st.denWire (ws 0))
                set n1 := st.prog.trace I X (st.numWire (ws 1))
                set d1 := st.prog.trace I X (st.denWire (ws 1))
                set p1 := st.prog.gate ⟨.mul, ![st.numWire (ws 0), st.denWire (ws 1)]⟩
                set p2 := p1.gate ⟨.mul, ![(st.denWire (ws 0)).castAdd 1,
                  (st.numWire (ws 1)).castAdd 1]⟩
                have hN : p2.trace I X (.gate ⟨st.size, by omega⟩) = n0 * d1 := by
                  change p2.trace I X (Wire.gate (Fin.last st.size)).castSucc = _
                  rw [Program.trace_gate_castSucc, Program.trace_gate_last]; rfl
                have hD : p2.trace I X (.gate ⟨st.size + 1, by omega⟩) = d0 * n1 := by
                  change p2.trace I X (.gate (Fin.last (st.size + 1))) = _
                  rw [Program.trace_gate_last]
                  change p1.trace I X ((st.denWire (ws 0)).castAdd 1) *
                    p1.trace I X ((st.numWire (ws 1)).castAdd 1) = _
                  rw [trace_castAdd_step, trace_castAdd_step]
                rw [hN, hD]
                refine ⟨mul_ne_zero hd0 hn1, ?_⟩
                rw [hr0, hr1, div_div_div_eq]
                simp only [map_mul]
      · change ((p.gate _).trace _ _ (Wire.gate j).castSucc) = some r at hr
        rw [Program.trace_gate_castSucc] at hr
        have ih := divElimProg_correct p (.gate j) r hr
        cases op <;> dsimp only [divElimProg] <;> simp only [Fin.lastCases_castSucc]
        · rw [hcast4, hcast4]; exact ih
        · rw [hcast2, hcast2]; exact ih
        · rw [hcast2, hcast2]; exact ih
        · rw [hcast2, hcast2]; exact ih

/-- Eliminate all internal division gates from `c : ArithDivCircuit K n`, returning a pair of
division-free circuits `(num, den)` of size at most `4 * c.size + 1` each. -/
def divElimPair {K : Type u} [One K] {n : ℕ} (c : ArithDivCircuit K n) :
    Circuit (arithSignature K) n 1 × Circuit (arithSignature K) n 1 :=
  let st := divElimProg c.program
  ({ size := st.size, program := st.prog, outputs := fun _ => st.numWire (c.outputs 0) },
   { size := st.size, program := st.prog, outputs := fun _ => st.denWire (c.outputs 0) })

theorem size_divElimPair_le {K : Type u} [One K] {n : ℕ} (c : ArithDivCircuit K n) :
    (divElimPair c).1.size ≤ 4 * c.size + 1 ∧ (divElimPair c).2.size ≤ 4 * c.size + 1 :=
  ⟨divElimProg_size_le c.program, divElimProg_size_le c.program⟩

/-- Correctness of division elimination: if `c` computes `p`, then `divElimPair c` produces
division-free circuits `(num, den)` with `den ≠ 0` and `num = den * p`. -/
theorem divElimPair_correct {K : Type u} [Field K] {n : ℕ} {c : ArithDivCircuit K n}
    {p : MvPolynomial (Fin n) K} (hc : ComputesPoly c p) :
    (divElimPair c).2.polynomial 0 ≠ 0 ∧
      (divElimPair c).1.polynomial 0 = (divElimPair c).2.polynomial 0 * p := by
  obtain ⟨hd, hrat⟩ := divElimProg_correct c.program (c.outputs 0) _ hc
  refine ⟨hd, ?_⟩
  let φ := algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hne : φ ((divElimPair c).2.polynomial 0) ≠ 0 :=
    fun h => hd (hinj (h.trans (map_zero φ).symm))
  have hmul : φ ((divElimPair c).1.polynomial 0) =
      φ ((divElimPair c).2.polynomial 0) * φ p :=
    ((eq_div_iff hne).mp hrat).symm.trans (mul_comm _ _)
  rw [← map_mul] at hmul
  exact hinj hmul

end CslibFrontier.Circuits.Arithmetic

end
