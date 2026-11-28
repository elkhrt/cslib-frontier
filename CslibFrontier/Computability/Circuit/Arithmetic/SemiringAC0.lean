module

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Depth
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Circuit.Formula
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Constant-Depth Unbounded-Fan-In Arithmetic Circuits over Semirings

This module defines unbounded-fan-in arithmetic circuits over arbitrary commutative semirings `K`
extended by relational comparison gates (`=`, `≠`, `≤`, `≰`) or arbitrary binary relation gates,
built on `Cslib.Circuits.Circuit`. It formalizes the constant-depth polynomial-size function
classes `FAC⁰_K`, `FAC⁰_K[O]`, and `FAC⁰_K[R]`, defines layered fan-out-1 arithmetic tree
circuits (`LayeredTree`), and proves that every constant-depth polynomial-size arithmetic circuit
family with bounded fan-in can be unrolled into a polynomial-size constant-depth family of
layered tree circuits preserving semantics.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.RelOp`, `BranchOrder`: binary comparison
  operators and unordered/ordered branching modes over a semiring `K`.
* `CslibFrontier.Computability.Circuit.Arithmetic.SemiringArithOp`, `semiringArithSignature`,
  `semiringArithInterpretation`: unbounded-fan-in `+`, `×`, constant, and comparison gates.
* `CslibFrontier.Computability.Circuit.Arithmetic.SemiringCircuit`, `SemiringCircuitFamily`,
  `InFAC0With`, `InFAC0`, `InFAC0WithRel`: constant-depth polynomial-size arithmetic circuit
  families over `K`.
* `CslibFrontier.Computability.Circuit.Arithmetic.LayeredTree`: layered fan-out-1 arithmetic tree
  circuits where every input leaf lies at depth `0` and every edge goes between adjacent layers.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.exists_layeredTree_family_of_mem_FAC0With`:
  every function in `FAC⁰_K[O]` is computed by a polynomial-size constant-depth family of layered
  fan-out-1 tree circuits (and equivalently constant-depth polynomial-size formulas).
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

universe u

open Cslib.Circuits

/-- Binary comparison operators `{=, ≠, ≤, ≰}` available as threshold/comparison gates. -/
inductive RelOp : Type
  /-- Equality `=`. -/
  | eq
  /-- Disequality `≠`. -/
  | neq
  /-- Order `≤`. -/
  | le
  /-- Negated order `≰`. -/
  | nle
  deriving DecidableEq

/-- Branching/comparison mode of a semiring `K`: either `.unordered` (no order assumed) or
`.ordered` (carrying a `PartialOrder K`). -/
inductive BranchOrder (K : Type u) : Type u
  /-- Unordered semiring mode. -/
  | unordered
  /-- Ordered semiring mode with a `PartialOrder K`. -/
  | ordered [PartialOrder K]

namespace BranchOrder

/-- Evaluate a comparison operator `op` on `a, b : K` under `bo`. -/
def evalRel {K : Type u} (bo : BranchOrder K) (op : RelOp) (a b : K) : Prop :=
  match bo, op with
  | _, .eq => a = b
  | _, .neq => a ≠ b
  | @ordered _ inst, .le => @LE.le K inst.toLE a b
  | @ordered _ inst, .nle => ¬ @LE.le K inst.toLE a b
  | .unordered, .le => False
  | .unordered, .nle => False

/-- Characteristic value in `{0, 1} ⊆ K` of the binary comparison `op` on `a, b : K`. -/
noncomputable def relChar {K : Type u} [Semiring K] (bo : BranchOrder K) (op : RelOp) (a b : K) :
    K := by
  classical
  exact if bo.evalRel op a b then 1 else 0

end BranchOrder

/-- Operations of an unbounded-fan-in arithmetic circuit over `K` with comparison gates in `O`. -/
inductive SemiringArithOp (K : Type u) (O : Set RelOp) : Type u
  /-- Constant gate labelled by `c ∈ K` (indegree 0). -/
  | const (c : K)
  /-- Unbounded-fan-in addition gate of indegree `k`. -/
  | add (k : ℕ)
  /-- Unbounded-fan-in multiplication gate of indegree `k`. -/
  | mul (k : ℕ)
  /-- Binary comparison gate computing the characteristic function `K² → {0, 1}`. -/
  | rel (op : RelOp) (hop : op ∈ O)

/-- Arity (indegree) of each gate type. -/
abbrev SemiringArithOp.arity {K : Type u} {O : Set RelOp} : SemiringArithOp K O → ℕ
  | .const _ => 0
  | .add k => k
  | .mul k => k
  | .rel _ _ => 2

/-- The `Cslib.Circuits.Signature` of unbounded-fan-in arithmetic circuits over `K` with comparison
gates in `O`. -/
abbrev semiringArithSignature (K : Type u) (O : Set RelOp) : Signature.{u} where
  Op := SemiringArithOp K O
  Arity := SemiringArithOp.arity

/-- Standard semantics of `semiringArithSignature K O` over a commutative semiring `K`. -/
noncomputable def semiringArithInterpretation (K : Type u) [CommSemiring K] (bo : BranchOrder K)
    (O : Set RelOp) : Interpretation (semiringArithSignature K O) K :=
  fun op => match op with
  | .const c => fun _ => c
  | .add _ => fun x => ∑ i, x i
  | .mul _ => fun x => ∏ i, x i
  | .rel op _ => fun x => bo.relChar op (x (0 : Fin 2)) (x (1 : Fin 2))

@[simp]
theorem semiringArithInterpretation_const {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    (O : Set RelOp) (c : K) (x : Fin 0 → K) :
    semiringArithInterpretation K bo O (.const c) x = c := by rfl

@[simp]
theorem semiringArithInterpretation_add {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    (O : Set RelOp) (k : ℕ) (x : Fin k → K) :
    semiringArithInterpretation K bo O (.add k) x = ∑ i, x i := by rfl

@[simp]
theorem semiringArithInterpretation_mul {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    (O : Set RelOp) (k : ℕ) (x : Fin k → K) :
    semiringArithInterpretation K bo O (.mul k) x = ∏ i, x i := by rfl

@[simp]
theorem semiringArithInterpretation_rel {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    (O : Set RelOp) (op : RelOp) (hop : op ∈ O) (x : Fin 2 → K) :
    semiringArithInterpretation K bo O (.rel op hop) x = bo.relChar op (x 0) (x 1) := by rfl

/-- An arithmetic circuit over `K` with `n` input gates, `m` output gates, and comparison gates
in `O`. -/
abbrev SemiringCircuit (K : Type u) (O : Set RelOp) (n m : ℕ) : Type u :=
  Circuit (semiringArithSignature K O) n m

/-- A non-uniform single-output arithmetic circuit family over `K`. -/
structure SemiringCircuitFamily (K : Type u) (O : Set RelOp) : Type u where
  /-- The `n`-input arithmetic circuit `C_n`. -/
  circuit : ∀ n : ℕ, SemiringCircuit K O n 1

namespace SemiringCircuitFamily

variable {K : Type u} {O : Set RelOp}

/-- Function `K^* → K` computed by the circuit family `C`. -/
noncomputable def eval [CommSemiring K] (bo : BranchOrder K) (C : SemiringCircuitFamily K O)
    (xs : List K) : K :=
  (C.circuit xs.length).eval (semiringArithInterpretation K bo O) (fun i => xs[i.1]) 0

/-- Polynomial size condition on a circuit family. -/
@[expose] def HasPolySize (C : SemiringCircuitFamily K O) : Prop :=
  Cslib.PolynomiallyBounded fun n => (C.circuit n).size

/-- Gate fan-in bounded by the total number of gates plus inputs. -/
@[expose] def HasBoundedFanIn (C : SemiringCircuitFamily K O) : Prop :=
  ∀ n : ℕ, (C.circuit n).FanInAtMost ((C.circuit n).size + n + 1)

/-- Constant depth condition on a circuit family. -/
@[expose] def HasConstDepth (C : SemiringCircuitFamily K O) : Prop :=
  ∃ d : ℕ, ∀ n : ℕ, (C.circuit n).depth ≤ d

end SemiringCircuitFamily

/-- The constant-depth polynomial-size arithmetic circuit class `FAC⁰_K[O]`. -/
@[expose] def InFAC0With (K : Type u) [CommSemiring K] (bo : BranchOrder K) (O : Set RelOp)
    (f : List K → K) : Prop :=
  ∃ C : SemiringCircuitFamily K O,
    C.HasPolySize ∧ C.HasBoundedFanIn ∧ C.HasConstDepth ∧ ∀ xs, C.eval bo xs = f xs

/-- The pure arithmetic constant-depth class `FAC⁰_K` (`O = ∅`). -/
@[expose] def InFAC0 (K : Type u) [CommSemiring K] (f : List K → K) : Prop :=
  InFAC0With K .unordered ∅ f

/-- Operations of an arithmetic circuit extended with a single arbitrary binary relation gate. -/
inductive SemiringRelOp (K : Type u) : Type u
  /-- Constant gate `c ∈ K`. -/
  | const (c : K)
  /-- Unbounded-fan-in addition gate of arity `k`. -/
  | add (k : ℕ)
  /-- Unbounded-fan-in multiplication gate of arity `k`. -/
  | mul (k : ℕ)
  /-- Binary relation gate computing the `{0, 1}` characteristic function of a relation `R`. -/
  | relGate

/-- Arity of `SemiringRelOp`. -/
abbrev SemiringRelOp.arity {K : Type u} : SemiringRelOp K → ℕ
  | .const _ => 0
  | .add k => k
  | .mul k => k
  | .relGate => 2

/-- Signature for arithmetic circuits with a single binary relation gate. -/
abbrev semiringRelSignature (K : Type u) : Signature.{u} where
  Op := SemiringRelOp K
  Arity := SemiringRelOp.arity

/-- Interpretation of `semiringRelSignature K` for a binary relation `R : K → K → Prop`. -/
noncomputable def semiringRelInterpretation (K : Type u) [CommSemiring K] (R : K → K → Prop) :
    Interpretation (semiringRelSignature K) K :=
  fun op => match op with
  | .const c => fun _ => c
  | .add _ => fun x => ∑ i, x i
  | .mul _ => fun x => ∏ i, x i
  | .relGate => fun x => by
      classical
      exact if R (x (0 : Fin 2)) (x (1 : Fin 2)) then 1 else 0

/-- The class `FAC⁰_K[R]` for an arbitrary binary relation `R : K → K → Prop`. -/
def InFAC0WithRel (K : Type u) [CommSemiring K] (R : K → K → Prop) (f : List K → K) : Prop :=
  ∃ (C : ∀ n : ℕ, Circuit (semiringRelSignature K) n 1) (d : ℕ),
    Cslib.PolynomiallyBounded (fun n => (C n).size) ∧
    (∀ n, (C n).FanInAtMost ((C n).size + n + 1)) ∧
    (∀ n, (C n).depth ≤ d) ∧
    ∀ xs : List K,
      (C xs.length).eval (semiringRelInterpretation K R) (fun i => xs[i.1]) 0 = f xs

/-- A layered fan-out-1 arithmetic tree circuit of exact depth `d`: every input leaf lies at depth
`0` and every child of a gate at depth `d + 1` lies at exact depth `d`. -/
inductive LayeredTree (K : Type u) (O : Set RelOp) (n : ℕ) : ℕ → Type u
  /-- Input leaf `i ∈ Fin n` at depth `0`. -/
  | input (i : Fin n) : LayeredTree K O n 0
  /-- Constant gate `c ∈ K` at depth `d + 1`. -/
  | const {d : ℕ} (c : K) : LayeredTree K O n (d + 1)
  /-- Addition gate at depth `d + 1` summing `k` children at depth `d`. -/
  | add {d : ℕ} (k : ℕ) (args : Fin k → LayeredTree K O n d) : LayeredTree K O n (d + 1)
  /-- Multiplication gate at depth `d + 1` multiplying `k` children at depth `d`. -/
  | mul {d : ℕ} (k : ℕ) (args : Fin k → LayeredTree K O n d) : LayeredTree K O n (d + 1)
  /-- Comparison gate `op ∈ O` at depth `d + 1` comparing two children at depth `d`. -/
  | rel {d : ℕ} (op : RelOp) (hop : op ∈ O)
      (lhs rhs : LayeredTree K O n d) : LayeredTree K O n (d + 1)

namespace LayeredTree

variable {K : Type u} {O : Set RelOp} {n : ℕ}

/-- Evaluate a layered tree on input valuation `x : Fin n → K`. -/
noncomputable def eval [CommSemiring K] (bo : BranchOrder K) :
    ∀ {d : ℕ}, LayeredTree K O n d → (Fin n → K) → K
  | _, .input i, x => x i
  | _, .const c, _ => c
  | _, .add _ args, x => ∑ j, (args j).eval bo x
  | _, .mul _ args, x => ∏ j, (args j).eval bo x
  | _, .rel op _ lhs rhs, x => bo.relChar op (lhs.eval bo x) (rhs.eval bo x)

/-- Total number of nodes (including input leaves and constant gates) in a `LayeredTree`. -/
def nodeCount : ∀ {d : ℕ}, LayeredTree K O n d → ℕ
  | _, .input _ => 1
  | _, .const _ => 1
  | _, .add _ args => 1 + ∑ j, (args j).nodeCount
  | _, .mul _ args => 1 + ∑ j, (args j).nodeCount
  | _, .rel _ _ lhs rhs => 1 + lhs.nodeCount + rhs.nodeCount

/-- Pad a layered tree by `k` unary identity (`add 1`) layers without changing its value. -/
def padAdd : ∀ {d : ℕ} (k : ℕ), LayeredTree K O n d → LayeredTree K O n (d + k)
  | _, 0, t => t
  | _, k + 1, t => .add 1 (fun _ => padAdd k t)

/-- Pad a layered tree from depth `d₁` to any target depth `d₂ ≥ d₁`. -/
def padTo {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (t : LayeredTree K O n d₁) : LayeredTree K O n d₂ :=
  (Nat.add_sub_cancel' h) ▸ padAdd (d₂ - d₁) t

@[simp]
theorem eval_padAdd [CommSemiring K] (bo : BranchOrder K) {d : ℕ} (k : ℕ)
    (t : LayeredTree K O n d) (x : Fin n → K) :
    (t.padAdd k).eval bo x = t.eval bo x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [padAdd, eval, ih]

private theorem eval_eqRec [CommSemiring K] (bo : BranchOrder K) {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (t : LayeredTree K O n d₁) (x : Fin n → K) :
    (h ▸ t).eval bo x = t.eval bo x := by
  cases h; rfl

private theorem nodeCount_eqRec {d₁ d₂ : ℕ} (h : d₁ = d₂) (t : LayeredTree K O n d₁) :
    (h ▸ t).nodeCount = t.nodeCount := by
  cases h; rfl

@[simp]
theorem eval_padTo [CommSemiring K] (bo : BranchOrder K) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (t : LayeredTree K O n d₁) (x : Fin n → K) :
    (t.padTo h).eval bo x = t.eval bo x := by
  rw [padTo, eval_eqRec, eval_padAdd]

theorem nodeCount_padAdd {d : ℕ} (k : ℕ) (t : LayeredTree K O n d) :
    (t.padAdd k).nodeCount = t.nodeCount + k := by
  induction k with
  | zero => simp [padAdd]
  | succ k ih => simp [padAdd, nodeCount, ih]; omega

theorem nodeCount_padTo {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (t : LayeredTree K O n d₁) :
    (t.padTo h).nodeCount = t.nodeCount + (d₂ - d₁) := by
  rw [padTo, nodeCount_eqRec, nodeCount_padAdd]

/-- Convert a `LayeredTree` into a `Cslib.Circuits.Formula` preserving semantics, size, and depth.
-/
def toFormula : ∀ {d : ℕ}, LayeredTree K O n d → Formula (semiringArithSignature K O) n
  | _, .input i => .input i
  | _, .const c => .gate (.const c) Fin.elim0
  | _, .add k args => .gate (.add k) fun j => (args j).toFormula
  | _, .mul k args => .gate (.mul k) fun j => (args j).toFormula
  | _, .rel op hop lhs rhs => .gate (.rel op hop) ![lhs.toFormula, rhs.toFormula]

@[simp]
theorem eval_toFormula [CommSemiring K] (bo : BranchOrder K) :
    ∀ {d : ℕ} (t : LayeredTree K O n d) (x : Fin n → K),
      t.toFormula.eval (semiringArithInterpretation K bo O) x = t.eval bo x
  | _, .input _i, _ => by rfl
  | _, .const _, _ => by rfl
  | _, .add _ args, x => by
    unfold toFormula
    rw [Formula.eval_gate, semiringArithInterpretation_add]
    exact Finset.sum_congr rfl fun j _ => eval_toFormula bo (args j) x
  | _, .mul _ args, x => by
    unfold toFormula
    rw [Formula.eval_gate, semiringArithInterpretation_mul]
    exact Finset.prod_congr rfl fun j _ => eval_toFormula bo (args j) x
  | _, .rel op hop lhs rhs, x => by
    unfold toFormula
    rw [Formula.eval_gate, semiringArithInterpretation_rel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eval]
    rw [eval_toFormula bo lhs x, eval_toFormula bo rhs x]

theorem size_toFormula_le :
    ∀ {d : ℕ} (t : LayeredTree K O n d), t.toFormula.size ≤ t.nodeCount
  | _, .input _ => by simp [toFormula, nodeCount]
  | _, .const _ => by unfold toFormula nodeCount; rw [Formula.size_gate]; simp
  | _, .add _ args => by
    unfold toFormula nodeCount; rw [Formula.size_gate]
    have hsum : ∑ j, (args j).toFormula.size ≤ ∑ j, (args j).nodeCount :=
      Finset.sum_le_sum fun j _ => size_toFormula_le (args j)
    simpa only [add_comm] using Nat.add_le_add_right hsum 1
  | _, .mul _ args => by
    unfold toFormula nodeCount; rw [Formula.size_gate]
    have hsum : ∑ j, (args j).toFormula.size ≤ ∑ j, (args j).nodeCount :=
      Finset.sum_le_sum fun j _ => size_toFormula_le (args j)
    simpa only [add_comm] using Nat.add_le_add_right hsum 1
  | _, .rel _ _ lhs rhs => by
    unfold toFormula nodeCount; rw [Formula.size_gate]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 := size_toFormula_le lhs
    have h2 := size_toFormula_le rhs
    omega

theorem depth_toFormula_le :
    ∀ {d : ℕ} (t : LayeredTree K O n d), t.toFormula.depth ≤ d
  | _, .input _ => le_rfl
  | _, .const _ => by unfold toFormula; rw [Formula.depth_gate]; simp
  | d + 1, .add _ args => by
    unfold toFormula; rw [Formula.depth_gate]
    exact Nat.add_le_add_right (Finset.sup_le fun j _ => depth_toFormula_le (args j)) 1
  | d + 1, .mul _ args => by
    unfold toFormula; rw [Formula.depth_gate]
    exact Nat.add_le_add_right (Finset.sup_le fun j _ => depth_toFormula_le (args j)) 1
  | d + 1, .rel _ _ lhs rhs => by
    unfold toFormula; rw [Formula.depth_gate]
    have hsup : Finset.univ.sup (fun j : Fin 2 => (![lhs.toFormula, rhs.toFormula] j).depth) ≤ d :=
      Finset.sup_le fun j _ => by
        fin_cases j
        · exact depth_toFormula_le lhs
        · exact depth_toFormula_le rhs
    exact Nat.add_le_add_right hsup 1

private theorem fin_foldl_max_eq_max_sup :
    ∀ {n : ℕ} (f : Fin n → ℕ) (a : ℕ),
      Fin.foldl n (fun acc k => max acc (f k)) a = max a (Finset.univ.sup f)
  | 0, f, a => by simp
  | n + 1, f, a => by
    rw [Fin.foldl_succ, fin_foldl_max_eq_max_sup (fun k => f k.succ) (max a (f 0)),
      Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
    exact max_assoc a (f 0) _

private theorem fin_foldl_max_zero_eq_sup {n : ℕ} (f : Fin n → ℕ) :
    Fin.foldl n (fun acc k => max acc (f k)) 0 = Finset.univ.sup f := by
  rw [fin_foldl_max_eq_max_sup, Nat.zero_max]

/-- Unroll every wire of a straight-line `Program` into a `LayeredTree` paired with its exact
depth (`p.wireDepths w`). -/
def unrollProgram {n : ℕ} :
    ∀ {g : ℕ}, Program (semiringArithSignature K O) n g → Wire n g →
      Σ d : ℕ, LayeredTree K O n d
  | 0, .empty, .input i => ⟨0, .input i⟩
  | 0, .empty, .gate j => Fin.elim0 j
  | _ + 1, .gate _ _, .input i => ⟨0, .input i⟩
  | g + 1, .gate p line, .gate j =>
    if h : j.val < g then
      unrollProgram p (.gate ⟨j.val, h⟩)
    else
      let sub (a : Fin (SemiringArithOp.arity line.op)) := unrollProgram p (line.wires a)
      let d : ℕ := Finset.univ.sup fun a => (sub a).1
      have hle (a : Fin (SemiringArithOp.arity line.op)) : (sub a).1 ≤ d :=
        Finset.le_sup (f := fun a => (sub a).1) (Finset.mem_univ a)
      ⟨d + 1,
        match hop : line.op with
        | .const c => .const c
        | .add k => .add k fun a => ((sub (hop ▸ a)).2).padTo (hle (hop ▸ a))
        | .mul k => .mul k fun a => ((sub (hop ▸ a)).2).padTo (hle (hop ▸ a))
        | .rel op hmem =>
          .rel op hmem
            (((sub (hop ▸ (0 : Fin 2))).2).padTo (hle (hop ▸ (0 : Fin 2))))
            (((sub (hop ▸ (1 : Fin 2))).2).padTo (hle (hop ▸ (1 : Fin 2))))⟩

private theorem unrollProgram_gate_input {n g : ℕ}
    (p : Program (semiringArithSignature K O) n g) (line : Line (semiringArithSignature K O) n g)
    (i : Fin n) :
    unrollProgram (p.gate line) (.input i) = ⟨0, .input i⟩ := rfl

private theorem unrollProgram_gate_castSucc {n g : ℕ}
    (p : Program (semiringArithSignature K O) n g) (line : Line (semiringArithSignature K O) n g)
    (j' : Fin g) :
    unrollProgram (p.gate line) (.gate j'.castSucc) = unrollProgram p (.gate j') := by
  simp [unrollProgram, j'.isLt]

private theorem unrollProgram_gate_last {n g : ℕ}
    (p : Program (semiringArithSignature K O) n g) (line : Line (semiringArithSignature K O) n g) :
    unrollProgram (p.gate line) (.gate (Fin.last g)) =
      let sub (a : Fin (SemiringArithOp.arity line.op)) := unrollProgram p (line.wires a)
      let d : ℕ := Finset.univ.sup fun a => (sub a).1
      have hle (a : Fin (SemiringArithOp.arity line.op)) : (sub a).1 ≤ d :=
        Finset.le_sup (f := fun a => (sub a).1) (Finset.mem_univ a)
      ⟨d + 1,
        match hop : line.op with
        | .const c => .const c
        | .add k => .add k fun a => ((sub (hop ▸ a)).2).padTo (hle (hop ▸ a))
        | .mul k => .mul k fun a => ((sub (hop ▸ a)).2).padTo (hle (hop ▸ a))
        | .rel op hmem =>
          .rel op hmem
            (((sub (hop ▸ (0 : Fin 2))).2).padTo (hle (hop ▸ (0 : Fin 2))))
            (((sub (hop ▸ (1 : Fin 2))).2).padTo (hle (hop ▸ (1 : Fin 2))))⟩ := by
  simp [unrollProgram]

theorem fst_unrollProgram {n : ℕ} :
    ∀ {g : ℕ} (p : Program (semiringArithSignature K O) n g) (w : Wire n g),
      (unrollProgram p w).1 = p.wireDepths w
  | 0, .empty, .input _ => by rfl
  | 0, .empty, .gate j => Fin.elim0 j
  | _ + 1, .gate _ _, .input _ => by rfl
  | g + 1, .gate p line, .gate j => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [unrollProgram_gate_last]
      change (Finset.univ.sup fun a => (unrollProgram p (line.wires a)).1) + 1 =
        (p.gate line).depths (Fin.last g)
      rw [Program.depths_gate_last, Line.depth, fin_foldl_max_zero_eq_sup]
      exact congrArg Nat.succ (Finset.sup_congr rfl fun a _ => fst_unrollProgram p (line.wires a))
    · rw [unrollProgram_gate_castSucc]
      change _ = (p.gate line).wireDepths (Wire.castSucc (.gate j'))
      rw [Program.wireDepths_gate_castSucc]
      exact fst_unrollProgram p (.gate j')

theorem eval_unrollProgram [CommSemiring K] (bo : BranchOrder K) {n : ℕ} :
    ∀ {g : ℕ} (p : Program (semiringArithSignature K O) n g) (w : Wire n g) (x : Fin n → K),
      (unrollProgram p w).2.eval bo x = p.trace (semiringArithInterpretation K bo O) x w
  | 0, .empty, .input _, _ => by rfl
  | 0, .empty, .gate j, _ => Fin.elim0 j
  | _ + 1, .gate _ _, .input _, _ => by rfl
  | g + 1, .gate p line, .gate j, x => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [unrollProgram_gate_last]
      change _ = (p.gate line).eval (semiringArithInterpretation K bo O) x (Fin.last g)
      rw [Program.eval_gate_last, Line.eval]
      rcases line with ⟨op, wires⟩
      cases op with
      | const c => rfl
      | add k =>
        simp only [eval, semiringArithInterpretation_add]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [eval_padTo, eval_unrollProgram bo p (wires a) x]; rfl
      | mul k =>
        simp only [eval, semiringArithInterpretation_mul]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [eval_padTo, eval_unrollProgram bo p (wires a) x]; rfl
      | rel op hmem =>
        simp only [eval, semiringArithInterpretation_rel]
        rw [eval_padTo, eval_padTo, eval_unrollProgram bo p (wires 0) x,
          eval_unrollProgram bo p (wires 1) x]
        rfl
    · rw [unrollProgram_gate_castSucc, eval_unrollProgram bo p (.gate j') x]
      exact (Program.trace_gate_castSucc p line (semiringArithInterpretation K bo O) x
        (.gate j')).symm

theorem nodeCount_unrollProgram_le {n : ℕ} :
    ∀ {g : ℕ} (p : Program (semiringArithSignature K O) n g) {F D : ℕ},
      p.FanInAtMost F → p.depth ≤ D → ∀ (w : Wire n g),
      (unrollProgram p w).2.nodeCount ≤ (D + 1) * (2 * F + 2) ^ (p.wireDepths w)
  | 0, .empty, _, _, _, _, .input _ => by simp [unrollProgram, nodeCount]
  | 0, .empty, _, _, _, _, .gate j => Fin.elim0 j
  | _ + 1, .gate p line, _, D, _, _, .input i => by
    rw [unrollProgram_gate_input]
    exact Nat.mul_pos (Nat.succ_pos D) (Nat.pow_pos (by omega))
  | g + 1, .gate p line, F, D, hF, hD, .gate j => by
    have hF' : p.FanInAtMost F := hF.1
    have har : SemiringArithOp.arity line.op ≤ F := hF.2
    have hD_gate : line.depth p.wireDepths ≤ D := by
      rw [Program.depth_gate] at hD; exact le_of_max_le_right hD
    have hD' : p.depth ≤ D := by
      rw [Program.depth_gate] at hD; exact le_of_max_le_left hD
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [unrollProgram_gate_last]
      have hdepth_eq : (p.gate line).wireDepths (.gate (Fin.last g)) = line.depth p.wireDepths :=
        Program.depths_gate_last p line
      rw [hdepth_eq]
      set d : ℕ := Finset.univ.sup fun a => (unrollProgram p (line.wires a)).1
      have hd_eq : line.depth p.wireDepths = d + 1 := by
        rw [Line.depth, fin_foldl_max_zero_eq_sup]
        congr 1
        exact Finset.sup_congr rfl fun a _ => (fst_unrollProgram p (line.wires a)).symm
      rw [hd_eq]
      set B : ℕ := (2 * F + 2) ^ d
      have hB_pos : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
      have hchild_bound (a : Fin (SemiringArithOp.arity line.op))
          (hle : (unrollProgram p (line.wires a)).1 ≤ d) :
          ((unrollProgram p (line.wires a)).2.padTo hle).nodeCount ≤ 2 * (D + 1) * B := by
        rw [nodeCount_padTo]
        have hrec := nodeCount_unrollProgram_le p hF' hD' (line.wires a)
        have hfst := fst_unrollProgram p (line.wires a)
        have hpow : (2 * F + 2) ^ (p.wireDepths (line.wires a)) ≤ B :=
          Nat.pow_le_pow_right (by omega) (hfst ▸ hle)
        have h1 : (D + 1) * (2 * F + 2) ^ (p.wireDepths (line.wires a)) ≤ (D + 1) * B :=
          Nat.mul_le_mul_left (D + 1) hpow
        have h2 : d - (unrollProgram p (line.wires a)).1 ≤ (D + 1) * B := by
          have : d - (unrollProgram p (line.wires a)).1 ≤ D + 1 := by omega
          exact this.trans (Nat.le_mul_of_pos_right (D + 1) (by omega))
        have h2B : 2 * (D + 1) * B = (D + 1) * B + (D + 1) * B := by rw [two_mul, add_mul]
        omega
      have hpow_succ : (D + 1) * (2 * F + 2) ^ (d + 1) = (2 * F + 2) * ((D + 1) * B) := by
        rw [pow_succ', mul_left_comm]
      have hDB_pos : 1 ≤ (D + 1) * B := Nat.mul_pos (Nat.succ_pos D) hB_pos
      rcases line with ⟨op, wires⟩
      cases op with
      | const c =>
        simp only [nodeCount]
        rw [hpow_succ]
        have : 1 ≤ (2 * F + 2) * ((D + 1) * B) := Nat.mul_pos (by omega) hDB_pos
        exact this
      | add k =>
        simp only [SemiringArithOp.arity] at har
        simp only [nodeCount]
        have hsum : ∑ a : Fin k,
            ((unrollProgram p (wires a)).2.padTo (d₂ := d)
              (Finset.le_sup (f := fun a : Fin k => (unrollProgram p (wires a)).1)
                (Finset.mem_univ a))).nodeCount ≤ k * (2 * (D + 1) * B) := by
          calc
            _ ≤ ∑ _a : Fin k, (2 * (D + 1) * B) :=
                Finset.sum_le_sum fun a _ => hchild_bound a _
            _ = k * (2 * (D + 1) * B) := by simp
        rw [hpow_succ]
        have hkF : k * (2 * (D + 1) * B) ≤ F * (2 * (D + 1) * B) := Nat.mul_le_mul_right _ har
        have hring : (2 * F + 2) * ((D + 1) * B) = F * (2 * (D + 1) * B) + 2 * ((D + 1) * B) := by
          rw [add_mul, mul_assoc, mul_left_comm 2 F, ← mul_assoc 2 (D + 1) B]
        omega
      | mul k =>
        simp only [SemiringArithOp.arity] at har
        simp only [nodeCount]
        have hsum : ∑ a : Fin k,
            ((unrollProgram p (wires a)).2.padTo (d₂ := d)
              (Finset.le_sup (f := fun a : Fin k => (unrollProgram p (wires a)).1)
                (Finset.mem_univ a))).nodeCount ≤ k * (2 * (D + 1) * B) := by
          calc
            _ ≤ ∑ _a : Fin k, (2 * (D + 1) * B) :=
                Finset.sum_le_sum fun a _ => hchild_bound a _
            _ = k * (2 * (D + 1) * B) := by simp
        rw [hpow_succ]
        have hkF : k * (2 * (D + 1) * B) ≤ F * (2 * (D + 1) * B) := Nat.mul_le_mul_right _ har
        have hring : (2 * F + 2) * ((D + 1) * B) = F * (2 * (D + 1) * B) + 2 * ((D + 1) * B) := by
          rw [add_mul, mul_assoc, mul_left_comm 2 F, ← mul_assoc 2 (D + 1) B]
        omega
      | rel op hmem =>
        simp only [SemiringArithOp.arity] at har
        simp only [nodeCount]
        have hl := hchild_bound (0 : Fin 2)
          (Finset.le_sup (f := fun a : Fin 2 => (unrollProgram p (wires a)).1)
            (Finset.mem_univ (0 : Fin 2)))
        have hr := hchild_bound (1 : Fin 2)
          (Finset.le_sup (f := fun a : Fin 2 => (unrollProgram p (wires a)).1)
            (Finset.mem_univ (1 : Fin 2)))
        rw [hpow_succ]
        have hF2 : 6 * ((D + 1) * B) ≤ (2 * F + 2) * ((D + 1) * B) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : 2 * (D + 1) * B = 2 * ((D + 1) * B) := by rw [mul_assoc]
        dsimp only at hl hr
        omega
    · rw [unrollProgram_gate_castSucc]
      change _ ≤ (D + 1) * (2 * F + 2) ^ (p.gate line).wireDepths (Wire.castSucc (.gate j'))
      rw [Program.wireDepths_gate_castSucc]
      exact nodeCount_unrollProgram_le p hF' hD' (.gate j')

private theorem fst_unroll_output_le_depth {n : ℕ} (C : SemiringCircuit K O n 1) :
    (unrollProgram C.program (C.outputs 0)).1 ≤ C.depth := by
  rw [fst_unrollProgram]
  exact C.outputDepths_le_depth 0

/-- Unroll a single-output `SemiringCircuit` of depth at most `D` into a `LayeredTree` of exact
depth `D`. -/
def unrollCircuit {n D : ℕ} (C : SemiringCircuit K O n 1) (hD : C.depth ≤ D) :
    LayeredTree K O n D :=
  (unrollProgram C.program (C.outputs 0)).2.padTo ((fst_unroll_output_le_depth C).trans hD)

theorem eval_unrollCircuit [CommSemiring K] (bo : BranchOrder K) {n D : ℕ}
    (C : SemiringCircuit K O n 1) (hD : C.depth ≤ D) (x : Fin n → K) :
    (unrollCircuit C hD).eval bo x = C.eval (semiringArithInterpretation K bo O) x 0 := by
  unfold unrollCircuit Circuit.eval
  rw [eval_padTo, eval_unrollProgram]
  rfl

theorem nodeCount_unrollCircuit_le {n F D : ℕ} (C : SemiringCircuit K O n 1)
    (hF : C.FanInAtMost F) (hD : C.depth ≤ D) :
    (unrollCircuit C hD).nodeCount ≤ (C.size + 1) * (2 * F + 2) ^ D + D := by
  unfold unrollCircuit
  rw [nodeCount_padTo]
  have hpd : C.program.depth ≤ C.size := C.program.depth_le_gateCount
  have hrec := nodeCount_unrollProgram_le C.program hF hpd (C.outputs 0)
  have hwd : C.program.wireDepths (C.outputs 0) ≤ D := (C.outputDepths_le_depth 0).trans hD
  have hpow : (2 * F + 2) ^ (C.program.wireDepths (C.outputs 0)) ≤ (2 * F + 2) ^ D :=
    Nat.pow_le_pow_right (by omega) hwd
  have h1 : (C.size + 1) * (2 * F + 2) ^ (C.program.wireDepths (C.outputs 0)) ≤
      (C.size + 1) * (2 * F + 2) ^ D := Nat.mul_le_mul_left _ hpow
  omega

end LayeredTree

/-- Every function in `FAC⁰_K[O]` is computed by a polynomial-size, constant-depth family of
layered fan-out-1 tree circuits (and equivalently constant-depth polynomial-size formulas). -/
theorem exists_layeredTree_family_of_mem_FAC0With {K : Type u} [CommSemiring K]
    (bo : BranchOrder K) (O : Set RelOp) {f : List K → K} (hf : InFAC0With K bo O f) :
    ∃ (D : ℕ) (T : ∀ n : ℕ, LayeredTree K O n D),
      Cslib.PolynomiallyBounded (fun n => (T n).nodeCount) ∧
      (∀ xs : List K, (T xs.length).eval bo (fun i => xs[i.1]) = f xs) ∧
      (∀ n : ℕ, (T n).toFormula.depth ≤ D) ∧
      Cslib.PolynomiallyBounded (fun n => (T n).toFormula.size) := by
  obtain ⟨C, hpoly, hfan, ⟨D, hD⟩, heval⟩ := hf
  refine ⟨D, fun n => LayeredTree.unrollCircuit (C.circuit n) (hD n), ?_, ?_, ?_, ?_⟩
  · have hbound : ∀ n, (LayeredTree.unrollCircuit (C.circuit n) (hD n)).nodeCount ≤
        ((C.circuit n).size + 1) * (2 * ((C.circuit n).size + n + 1) + 2) ^ D + D :=
      fun n => LayeredTree.nodeCount_unrollCircuit_le (C.circuit n) (hfan n) (hD n)
    have hpb : Cslib.PolynomiallyBounded
        (fun n => ((C.circuit n).size + 1) * (2 * ((C.circuit n).size + n + 1) + 2) ^ D + D) := by
      have hs : Cslib.PolynomiallyBounded (fun n => (C.circuit n).size) := hpoly
      fun_prop
    exact hpb.mono_of_le hbound
  · intro xs
    rw [LayeredTree.eval_unrollCircuit]
    exact heval xs
  · intro n
    exact LayeredTree.depth_toFormula_le _
  · have hbound : ∀ n, (LayeredTree.unrollCircuit (C.circuit n) (hD n)).toFormula.size ≤
        ((C.circuit n).size + 1) * (2 * ((C.circuit n).size + n + 1) + 2) ^ D + D := fun n =>
      (LayeredTree.size_toFormula_le _).trans
        (LayeredTree.nodeCount_unrollCircuit_le (C.circuit n) (hfan n) (hD n))
    have hpb : Cslib.PolynomiallyBounded
        (fun n => ((C.circuit n).size + 1) * (2 * ((C.circuit n).size + n + 1) + 2) ^ D + D) := by
      have hs : Cslib.PolynomiallyBounded (fun n => (C.circuit n).size) := hpoly
      fun_prop
    exact hpb.mono_of_le hbound

end CslibFrontier.Computability.Circuit.Arithmetic
