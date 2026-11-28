module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Simulation
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Computability.Circuit.SimulationDepth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Circuit Operations, Wire Size, and Basis Conversions

This module provides compositional operations on unbounded fan-in arithmetic circuits
(`Cslib.Circuits.Arithmetic.SPCircuit`) and formulas (`Cslib.Circuits.Arithmetic.SPFormula`),
wire-plus-gate size and depth bounds, and polynomial-overhead conversions between unbounded fan-in
and fan-in-two arithmetic circuits and formulas.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.sigmaPiWireWeight`,
  `CslibFrontier.Computability.Circuit.Arithmetic.circuitWireSize`: gate-plus-wire size of
  unbounded fan-in arithmetic circuits.
* `CslibFrontier.Computability.Circuit.Arithmetic.spVar`, `spConst`, `spAdd`, `spMul`, `spSumOn`,
  `spProdOn`, `spSubst`, `spCompactSubst`, `spConstInput`, `spAffineInput`, `spShift`,
  `spOfSparse`, `spEvalPoly`: compositional circuit combinators.
* `CslibFrontier.Computability.Circuit.Arithmetic.arithCircuitToSP`, `spCircuitToArith`,
  `arithFormulaToSP`, `spFormulaToArith`: fan-in-two and unbounded fan-in conversions.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.exists_embedding_of_le_enatCard`: existence of
  distinct interpolation points in any finite or infinite field of cardinality at least `m`.
* `CslibFrontier.Computability.Circuit.Arithmetic.card_inputSupport_le`: support cardinality
  bounded by wire size.
* `CslibFrontier.Computability.Circuit.Arithmetic.polynomial_spCompactSubst`,
  `CslibFrontier.Computability.Circuit.Arithmetic.circuitWireSize_spCompactSubst_le`:
  support-pruned substitution with overhead independent of the ambient variable count.
* `CslibFrontier.Computability.Circuit.Arithmetic.polynomial_spCircuitToArith`,
  `CslibFrontier.Computability.Circuit.Arithmetic.eval_spFormulaToArith`: exact basis-conversion
  semantics and bounds.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Finset MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

section FieldCardinality

/-- If a type `K` has cardinality at least `m` in `ℕ∞` (covering both sufficiently large finite
fields and all infinite fields), then there exists an injection `Fin m ↪ K`. -/
theorem exists_embedding_of_le_enatCard {K : Type*} {m : ℕ} (h : (m : ℕ∞) ≤ ENat.card K) :
    Nonempty (Fin m ↪ K) := by
  by_cases hfin : Finite K
  · let _ : Fintype K := Fintype.ofFinite K
    have hm : m ≤ Fintype.card K := by
      simpa [ENat.card_eq_coe_fintype_card] using h
    exact ⟨(Fin.castLEEmb hm).trans (Fintype.equivFin K).symm.toEmbedding⟩
  · have _ : Infinite K := not_finite_iff_infinite.mp hfin
    exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding K)⟩

end FieldCardinality

section WireSize

variable {K : Type*} {n m p : ℕ}

/-- Weight of an unbounded fan-in operation: one for the gate plus one per incoming wire. -/
def sigmaPiWireWeight (op : SigmaPiOp K) : ℕ :=
  op.arity + 1

/-- Gate-plus-wire size of a circuit over `sigmaPiSignature K`. -/
def circuitWireSize (c : Circuit (sigmaPiSignature K) n m) : ℕ :=
  c.program.cost sigmaPiWireWeight

/-- The gate count is at most the gate-plus-wire size. -/
theorem size_le_circuitWireSize (c : Circuit (sigmaPiSignature K) n m) :
    c.size ≤ circuitWireSize c := by
  rw [circuitWireSize]
  calc c.size = 1 * c.size := (one_mul _).symm
    _ = c.program.cost (fun _ => 1) := (Program.cost_const c.program 1).symm
    _ ≤ c.program.cost sigmaPiWireWeight :=
      c.program.cost_mono fun op => Nat.le_add_left 1 op.arity

/-- Pure wiring circuits have zero wire size. -/
@[simp] theorem circuitWireSize_wiring (select : Fin m → Fin n) :
    circuitWireSize (Circuit.wiring (sigmaPiSignature K) select) = 0 := by
  simp [circuitWireSize]

/-- A single gate has wire size equal to its arity plus one. -/
@[simp] theorem circuitWireSize_oneGate (op : SigmaPiOp K) (args : Fin op.arity → Fin n) :
    circuitWireSize (Circuit.oneGate (σ := sigmaPiSignature K) op args) = op.arity + 1 := by
  rw [circuitWireSize, Circuit.cost_program_oneGate, sigmaPiWireWeight]

/-- Sequential composition adds wire sizes. -/
theorem circuitWireSize_comp (d : Circuit (sigmaPiSignature K) m p)
    (c : Circuit (sigmaPiSignature K) n m) :
    circuitWireSize (d.comp c) = circuitWireSize c + circuitWireSize d :=
  Circuit.cost_program_comp d c sigmaPiWireWeight

/-- Parallel composition adds wire sizes. -/
theorem circuitWireSize_append (c : Circuit (sigmaPiSignature K) n m)
    (d : Circuit (sigmaPiSignature K) n p) :
    circuitWireSize (c.append d) = circuitWireSize c + circuitWireSize d :=
  Circuit.cost_program_append c d sigmaPiWireWeight

/-- Side-by-side single-output circuits have wire size equal to the sum of their wire sizes. -/
theorem circuitWireSize_pi (cs : Fin m → SPCircuit K n) :
    circuitWireSize (Circuit.pi cs) = ∑ j, circuitWireSize (cs j) :=
  Circuit.cost_program_pi cs sigmaPiWireWeight

private theorem program_cost_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (cost : σ.Op → ℕ) (prog : Program σ n g) :
    (prog.mapInputs f).cost cost = prog.cost cost := by
  induction prog with
  | empty => rfl
  | gate prog line ih => simp [Program.cost_gate, ih]

/-- Relabeling inputs preserves wire size. -/
@[simp] theorem circuitWireSize_mapInputs {n' : ℕ} (f : Fin n → Fin n')
    (c : Circuit (sigmaPiSignature K) n m) :
    circuitWireSize (c.mapInputs f) = circuitWireSize c := by
  rw [circuitWireSize, circuitWireSize]
  exact program_cost_mapInputs f sigmaPiWireWeight c.program

private theorem wire_mapInputs_castSucc {n n' g : ℕ} (f : Fin n → Fin n') (w : Wire n g) :
    Wire.mapInputs f w.castSucc = (Wire.mapInputs f w).castSucc := by
  cases w <;> rfl

/-- Relabeling inputs preserves depth with arbitrary operation costs. -/
theorem depthWith_mapInputs {σ : Signature} {n n' m : ℕ} (cost : σ.Op → ℕ) (f : Fin n → Fin n')
    (c : Circuit σ n m) : (c.mapInputs f).depthWith cost = c.depthWith cost := by
  have hw : ∀ (g : ℕ) (prog : Program σ n g) (w : Wire n g),
      (prog.mapInputs f).wireDepthsWith cost (w.mapInputs f) = prog.wireDepthsWith cost w := by
    intro g prog
    induction prog with
    | empty =>
      intro w
      cases w with
      | input i => rfl
      | gate j => exact j.elim0
    | gate prog line ih =>
      intro w
      refine Wire.lastCases ?_ (fun w' => ?_) w
      · change ((prog.mapInputs f).gate (line.mapInputs f)).depthsWith cost (Fin.last _) =
          (prog.gate line).depthsWith cost (Fin.last _)
        rw [Program.depthsWith_gate_last, Program.depthsWith_gate_last,
          Line.depthWith_eq_sup, Line.depthWith_eq_sup]
        simp only [Line.mapInputs_op, Line.mapInputs_wires, Function.comp_apply]
        congr 1
        exact Finset.sup_congr rfl fun a _ => ih (line.wires a)
      · rw [Program.mapInputs_gate, wire_mapInputs_castSucc,
          Program.wireDepthsWith_gate_castSucc, Program.wireDepthsWith_gate_castSucc]
        exact ih w'
  rw [Circuit.depthWith_eq_sup, Circuit.depthWith_eq_sup]
  exact Finset.sup_congr rfl fun j _ => hw _ c.program (c.outputs j)

/-- Relabeling inputs preserves circuit depth. -/
@[simp] theorem depth_mapInputs {σ : Signature} {n n' m : ℕ} (f : Fin n → Fin n')
    (c : Circuit σ n m) : (c.mapInputs f).depth = c.depth := by
  simpa only [Circuit.depthWith_one] using depthWith_mapInputs 1 f c

/-- Relabeling inputs preserves product-depth. -/
@[simp] theorem productDepth_mapInputs {n' : ℕ} (f : Fin n → Fin n') (c : SPCircuit K n) :
    SPCircuit.productDepth (c.mapInputs f) = c.productDepth := by
  rw [SPCircuit.productDepth, SPCircuit.productDepth]
  exact depthWith_mapInputs _ f c

private def wireInputSet {n g : ℕ} : Wire n g → Finset (Fin n)
  | .input i => {i}
  | .gate _ => ∅

private theorem card_wireInputSet_le {n g : ℕ} (w : Wire n g) : (wireInputSet w).card ≤ 1 := by
  cases w <;> simp [wireInputSet]

/-- The set of all inputs read by any gate of a program has size at most the wire cost. -/
private theorem card_program_wireSupport_le {g : ℕ} (prog : Program (sigmaPiSignature K) n g) :
    ∃ S : Finset (Fin n),
      (∀ w : Wire n g, prog.wireSupport w ⊆ S ∪ wireInputSet w) ∧
      S.card ≤ prog.cost sigmaPiWireWeight := by
  induction prog with
  | empty =>
    refine ⟨∅, fun w => ?_, by simp⟩
    cases w with
    | input i => simp [wireInputSet]
    | gate j => exact j.elim0
  | @gate g prog line ih =>
    obtain ⟨S, hS, hcard⟩ := ih
    let extra : Finset (Fin n) := Finset.univ.biUnion fun a => wireInputSet (line.wires a)
    refine ⟨S ∪ extra, ?_, ?_⟩
    · intro w
      refine Wire.lastCases ?_ (fun w' => ?_) w
      · intro x hx
        rw [Program.wireSupport_gate_last, Line.mem_inputSupport] at hx
        obtain ⟨a, ha⟩ := hx
        have hsub := hS (line.wires a) ha
        rw [mem_union] at hsub ⊢
        rcases hsub with h | h
        · exact Or.inl (mem_union_left _ h)
        · exact Or.inl (mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ a, h⟩))
      · rw [Program.wireSupport_gate_castSucc]
        intro x hx
        have hsub := hS w' hx
        cases w' with
        | input i =>
          rcases mem_union.mp hsub with h | h
          · exact mem_union_left _ (mem_union_left _ h)
          · exact mem_union_right _ h
        | gate j =>
          rcases mem_union.mp hsub with h | h
          · exact mem_union_left _ (mem_union_left _ h)
          · exact absurd h (notMem_empty x)
    · rw [Program.cost_gate, sigmaPiWireWeight]
      have hextra : extra.card ≤ line.op.arity := by
        calc extra.card
            ≤ ∑ a : Fin line.op.arity, (wireInputSet (line.wires a)).card := card_biUnion_le
          _ ≤ ∑ _a : Fin line.op.arity, 1 :=
              Finset.sum_le_sum fun a _ => card_wireInputSet_le (line.wires a)
          _ = line.op.arity := by simp
      calc (S ∪ extra).card ≤ S.card + extra.card := card_union_le S extra
        _ ≤ prog.cost sigmaPiWireWeight + (line.op.arity + 1) := by omega

/-- A single-output circuit reads at most `circuitWireSize c + 1` distinct inputs. -/
theorem card_inputSupport_le (c : SPCircuit K n) :
    c.inputSupport.card ≤ circuitWireSize c + 1 := by
  obtain ⟨S, hS, hcard⟩ := card_program_wireSupport_le c.program
  have hsub : c.inputSupport ⊆ S ∪ wireInputSet (c.outputs 0) := by
    intro x hx
    rw [Circuit.mem_inputSupport] at hx
    obtain ⟨o, ho⟩ := hx
    rw [Fin.eq_zero o] at ho
    exact hS (c.outputs 0) ho
  have hw := card_wireInputSet_le (c.outputs 0)
  have hle : S.card ≤ circuitWireSize c := hcard
  calc c.inputSupport.card
      ≤ (S ∪ wireInputSet (c.outputs 0)).card := card_le_card hsub
    _ ≤ S.card + (wireInputSet (c.outputs 0)).card := card_union_le _ _
    _ ≤ circuitWireSize c + 1 := by omega

/-- Converting a formula to a circuit produces wire size at most `2 * F.nodeCount`. -/
theorem circuitWireSize_toCircuit_le (F : SPFormula K n) :
    circuitWireSize F.toCircuit ≤ 2 * F.nodeCount := by
  suffices h : circuitWireSize F.toCircuit + 1 ≤ 2 * F.nodeCount by omega
  rw [circuitWireSize, Formula.cost_toCircuit]
  induction F with
  | input i => simp
  | gate op args ih =>
    rw [Formula.cost_gate, Formula.nodeCount_gate, sigmaPiWireWeight]
    have hsum : ∑ j, ((args j).cost sigmaPiWireWeight + 1) ≤ ∑ j, 2 * (args j).nodeCount :=
      Finset.sum_le_sum fun j _ => ih j
    rw [Finset.sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      ← mul_sum] at hsum
    have har : (sigmaPiSignature K).Arity op = op.arity := rfl
    omega

end WireSize

section SPCircuitCombinators

variable {K : Type*} {n m : ℕ}

/-- Evaluating the formal polynomial of an `SPCircuit` in a commutative `K`-algebra agrees with
evaluating the circuit there. -/
theorem spCircuit_aeval_polynomial {R : Type*} [CommSemiring K] [CommSemiring R] [Algebra K R]
    (c : SPCircuit K n) (x : Fin n → R) :
    aeval x c.polynomial = c.eval (sigmaPiInterpretationWith K (algebraMap K R)) x 0 := by
  let h : Homomorphism (sigmaPiInterpretationWith K (MvPolynomial.C : K → MvPolynomial (Fin n) K))
      (sigmaPiInterpretationWith K (algebraMap K R)) :=
    ⟨aeval x, fun op args => by cases op <;> simp [sigmaPiInterpretationWith]⟩
  refine (congrFun (c.map_eval h X) 0).trans ?_
  congr 1 with i : 1
  exact aeval_X x i

/-- Evaluating the formal polynomial of an `SPCircuit` at a point of `K` agrees with evaluating
the circuit under `sigmaPiInterpretation K`. -/
@[simp] theorem spCircuit_eval_polynomial [CommSemiring K] (c : SPCircuit K n) (x : Fin n → K) :
    MvPolynomial.eval x c.polynomial = c.eval (sigmaPiInterpretation K) x 0 := by
  simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_id, sigmaPiInterpretation] using
    spCircuit_aeval_polynomial c x

/-- Input-variable circuit `x_i`. -/
def spVar (i : Fin n) : SPCircuit K n :=
  Circuit.wiring (sigmaPiSignature K) fun _ => i

@[simp] theorem polynomial_spVar [CommSemiring K] (i : Fin n) :
    (spVar (K := K) i).polynomial = X i := by
  simp [spVar, SPCircuit.polynomial]

@[simp] theorem circuitWireSize_spVar (i : Fin n) :
    circuitWireSize (spVar (K := K) i) = 0 := by
  simp [spVar]

@[simp] theorem depth_spVar (i : Fin n) : (spVar (K := K) i).depth = 0 :=
  Circuit.depth_wiring _

@[simp] theorem productDepth_spVar (i : Fin n) : (spVar (K := K) i).productDepth = 0 :=
  Circuit.depthWith_wiring _ _

/-- Constant circuit `a`. -/
def spConst (a : K) : SPCircuit K n :=
  Circuit.oneGate (σ := sigmaPiSignature K) (.const a) Fin.elim0

@[simp] theorem polynomial_spConst [CommSemiring K] (a : K) :
    (spConst (n := n) a).polynomial = MvPolynomial.C a := by
  simp [spConst, SPCircuit.polynomial]

@[simp] theorem circuitWireSize_spConst (a : K) :
    circuitWireSize (spConst (n := n) a) = 1 := by
  simp [spConst]

@[simp] theorem depth_spConst (a : K) : (spConst (n := n) a).depth = 1 :=
  Circuit.depth_oneGate _ _

@[simp] theorem productDepth_spConst (a : K) : (spConst (n := n) a).productDepth = 0 :=
  Circuit.depthWith_oneGate _ _ _

/-- Linear-combination sum gate over `m` subcircuits. -/
def spAdd (coeff : Fin m → K) (G : Fin m → SPCircuit K n) : SPCircuit K n :=
  (Circuit.oneGate (σ := sigmaPiSignature K) (.add m coeff) id).comp (Circuit.pi G)

theorem polynomial_spAdd [CommSemiring K] (coeff : Fin m → K) (G : Fin m → SPCircuit K n) :
    (spAdd coeff G).polynomial = ∑ j, MvPolynomial.C (coeff j) * (G j).polynomial := by
  simp [spAdd, SPCircuit.polynomial]

theorem circuitWireSize_spAdd (coeff : Fin m → K) (G : Fin m → SPCircuit K n) :
    circuitWireSize (spAdd coeff G) = (∑ j, circuitWireSize (G j)) + (m + 1) := by
  rw [spAdd, circuitWireSize_comp, circuitWireSize_pi, circuitWireSize_oneGate]

theorem depth_spAdd_le {D : ℕ} (coeff : Fin m → K) (G : Fin m → SPCircuit K n)
    (h : ∀ j, (G j).depth ≤ D) : (spAdd coeff G).depth ≤ D + 1 := by
  rw [spAdd]
  exact (Circuit.depth_comp_le _ _).trans <| by
    rw [Circuit.depth_oneGate]
    have := Circuit.depth_pi_le G h
    omega

theorem productDepth_spAdd_le {D : ℕ} (coeff : Fin m → K) (G : Fin m → SPCircuit K n)
    (h : ∀ j, (G j).productDepth ≤ D) : (spAdd coeff G).productDepth ≤ D := by
  rw [spAdd]
  exact (Circuit.depthWith_comp_le _ _ _).trans <| by
    rw [Circuit.depthWith_oneGate, SigmaPiOp.mulCost_add, zero_add]
    exact Circuit.depthWith_pi_le _ G h

/-- Unbounded fan-in product gate over `m` subcircuits. -/
def spMul (G : Fin m → SPCircuit K n) : SPCircuit K n :=
  (Circuit.oneGate (σ := sigmaPiSignature K) (.mul m) id).comp (Circuit.pi G)

theorem polynomial_spMul [CommSemiring K] (G : Fin m → SPCircuit K n) :
    (spMul G).polynomial = ∏ j, (G j).polynomial := by
  simp [spMul, SPCircuit.polynomial]

theorem circuitWireSize_spMul (G : Fin m → SPCircuit K n) :
    circuitWireSize (spMul G) = (∑ j, circuitWireSize (G j)) + (m + 1) := by
  rw [spMul, circuitWireSize_comp, circuitWireSize_pi, circuitWireSize_oneGate]

theorem depth_spMul_le {D : ℕ} (G : Fin m → SPCircuit K n)
    (h : ∀ j, (G j).depth ≤ D) : (spMul G).depth ≤ D + 1 := by
  rw [spMul]
  exact (Circuit.depth_comp_le _ _).trans <| by
    rw [Circuit.depth_oneGate]
    have := Circuit.depth_pi_le G h
    omega

theorem productDepth_spMul_le {D : ℕ} (G : Fin m → SPCircuit K n)
    (h : ∀ j, (G j).productDepth ≤ D) : (spMul G).productDepth ≤ D + 1 := by
  rw [spMul]
  exact (Circuit.depthWith_comp_le _ _ _).trans <| by
    rw [Circuit.depthWith_oneGate, SigmaPiOp.mulCost_mul]
    have := Circuit.depthWith_pi_le _ G h
    omega

/-- Sum gate indexed by an arbitrary `Finset`. -/
noncomputable def spSumOn {ι : Type*} (s : Finset ι) (coeff : ι → K) (G : ι → SPCircuit K n) :
    SPCircuit K n :=
  spAdd (fun j => coeff (s.equivFin.symm j)) fun j => G (s.equivFin.symm j)

theorem polynomial_spSumOn {ι : Type*} [CommSemiring K] (s : Finset ι) (coeff : ι → K)
    (G : ι → SPCircuit K n) :
    (spSumOn s coeff G).polynomial = ∑ i ∈ s, MvPolynomial.C (coeff i) * (G i).polynomial := by
  rw [spSumOn, polynomial_spAdd, ← sum_coe_sort s]
  exact s.equivFin.symm.sum_comp fun i : s => MvPolynomial.C (coeff i) * (G i).polynomial

theorem circuitWireSize_spSumOn {ι : Type*} (s : Finset ι) (coeff : ι → K)
    (G : ι → SPCircuit K n) :
    circuitWireSize (spSumOn s coeff G) = (∑ i ∈ s, circuitWireSize (G i)) + (s.card + 1) := by
  rw [spSumOn, circuitWireSize_spAdd, ← sum_coe_sort s]
  congr 1
  exact s.equivFin.symm.sum_comp fun i : s => circuitWireSize (G i)

theorem depth_spSumOn_le {ι : Type*} {D : ℕ} (s : Finset ι) (coeff : ι → K)
    (G : ι → SPCircuit K n) (h : ∀ i ∈ s, (G i).depth ≤ D) :
    (spSumOn s coeff G).depth ≤ D + 1 :=
  depth_spAdd_le _ _ fun j => h _ (s.equivFin.symm j).2

theorem productDepth_spSumOn_le {ι : Type*} {D : ℕ} (s : Finset ι) (coeff : ι → K)
    (G : ι → SPCircuit K n) (h : ∀ i ∈ s, (G i).productDepth ≤ D) :
    (spSumOn s coeff G).productDepth ≤ D :=
  productDepth_spAdd_le _ _ fun j => h _ (s.equivFin.symm j).2

/-- Product gate indexed by an arbitrary `Finset`. -/
noncomputable def spProdOn {ι : Type*} (s : Finset ι) (G : ι → SPCircuit K n) :
    SPCircuit K n :=
  spMul fun j => G (s.equivFin.symm j)

theorem polynomial_spProdOn {ι : Type*} [CommSemiring K] (s : Finset ι)
    (G : ι → SPCircuit K n) :
    (spProdOn s G).polynomial = ∏ i ∈ s, (G i).polynomial := by
  rw [spProdOn, polynomial_spMul, ← prod_coe_sort s]
  exact s.equivFin.symm.prod_comp fun i : s => (G i).polynomial

theorem circuitWireSize_spProdOn {ι : Type*} (s : Finset ι) (G : ι → SPCircuit K n) :
    circuitWireSize (spProdOn s G) = (∑ i ∈ s, circuitWireSize (G i)) + (s.card + 1) := by
  rw [spProdOn, circuitWireSize_spMul, ← sum_coe_sort s]
  congr 1
  exact s.equivFin.symm.sum_comp fun i : s => circuitWireSize (G i)

theorem depth_spProdOn_le {ι : Type*} {D : ℕ} (s : Finset ι) (G : ι → SPCircuit K n)
    (h : ∀ i ∈ s, (G i).depth ≤ D) : (spProdOn s G).depth ≤ D + 1 :=
  depth_spMul_le _ fun j => h _ (s.equivFin.symm j).2

theorem productDepth_spProdOn_le {ι : Type*} {D : ℕ} (s : Finset ι) (G : ι → SPCircuit K n)
    (h : ∀ i ∈ s, (G i).productDepth ≤ D) : (spProdOn s G).productDepth ≤ D + 1 :=
  productDepth_spMul_le _ fun j => h _ (s.equivFin.symm j).2

/-- Substitute subcircuits `G i` for every input `i` of `c`. -/
def spSubst (G : Fin n → SPCircuit K m) (c : SPCircuit K n) : SPCircuit K m :=
  c.comp (Circuit.pi G)

theorem polynomial_spSubst [CommSemiring K] (G : Fin n → SPCircuit K m) (c : SPCircuit K n) :
    (spSubst G c).polynomial = aeval (fun i => (G i).polynomial) c.polynomial := by
  rw [spCircuit_aeval_polynomial, algebraMap_eq]
  simp [spSubst, SPCircuit.polynomial]

theorem circuitWireSize_spSubst (G : Fin n → SPCircuit K m) (c : SPCircuit K n) :
    circuitWireSize (spSubst G c) = (∑ i, circuitWireSize (G i)) + circuitWireSize c := by
  rw [spSubst, circuitWireSize_comp, circuitWireSize_pi]

theorem depth_spSubst_le {D : ℕ} (G : Fin n → SPCircuit K m) (c : SPCircuit K n)
    (h : ∀ i, (G i).depth ≤ D) : (spSubst G c).depth ≤ c.depth + D :=
  (Circuit.depth_comp_le _ _).trans (Nat.add_le_add_left (Circuit.depth_pi_le G h) _)

theorem productDepth_spSubst_le {D : ℕ} (G : Fin n → SPCircuit K m) (c : SPCircuit K n)
    (h : ∀ i, (G i).productDepth ≤ D) : (spSubst G c).productDepth ≤ c.productDepth + D :=
  (Circuit.depthWith_comp_le _ _ _).trans
    (Nat.add_le_add_left (Circuit.depthWith_pi_le _ G h) _)

/-- Support-pruned substitution: only evaluates `G i` on the inputs in `c.inputSupport`, so the
size overhead depends only on `circuitWireSize c` and not on the ambient variable count `n`. -/
noncomputable def spCompactSubst [Zero K] (G : Fin n → SPCircuit K m) (c : SPCircuit K n) :
    SPCircuit K m := by
  classical
  let S := c.inputSupport
  let e : S ≃ Fin S.card := S.equivFin
  let r : Fin n → Fin (S.card + 1) := fun i =>
    if hi : i ∈ S then (e ⟨i, hi⟩).castSucc else Fin.last S.card
  let G' : Fin (S.card + 1) → SPCircuit K m :=
    Fin.lastCases (spConst 0) fun j => G (e.symm j)
  exact spSubst G' (c.mapInputs r)

theorem polynomial_spCompactSubst [CommSemiring K] (G : Fin n → SPCircuit K m)
    (c : SPCircuit K n) :
    (spCompactSubst G c).polynomial = aeval (fun i => (G i).polynomial) c.polynomial := by
  classical
  rw [spCompactSubst, polynomial_spSubst, spCircuit_aeval_polynomial, spCircuit_aeval_polynomial,
    algebraMap_eq]
  change (c.mapInputs _).eval (sigmaPiInterpretationWith K MvPolynomial.C) _ 0 = _
  rw [Circuit.eval_mapInputs]
  refine congrFun (c.dependsOn_eval (sigmaPiInterpretationWith K MvPolynomial.C) ?_) 0
  intro i hi
  have hi' : i ∈ c.inputSupport := Finset.mem_coe.mp hi
  simp only [Function.comp_apply, hi', ↓reduceDIte, Fin.lastCases_castSucc, Equiv.symm_apply_apply]

theorem circuitWireSize_spCompactSubst_le [Zero K] {W : ℕ} (G : Fin n → SPCircuit K m)
    (c : SPCircuit K n) (hG : ∀ i, circuitWireSize (G i) ≤ W) :
    circuitWireSize (spCompactSubst G c) ≤
      (circuitWireSize c + 1) * W + circuitWireSize c + 1 := by
  classical
  rw [spCompactSubst, circuitWireSize_spSubst, circuitWireSize_mapInputs, Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, circuitWireSize_spConst]
  have hsum : ∑ j : Fin c.inputSupport.card,
      circuitWireSize (G ((c.inputSupport.equivFin.symm j) : Fin n)) ≤
      c.inputSupport.card * W := by
    calc _ ≤ ∑ _j : Fin c.inputSupport.card, W := Finset.sum_le_sum fun j _ => hG _
      _ = c.inputSupport.card * W := by simp
  have hcard := card_inputSupport_le c
  nlinarith

theorem depth_spCompactSubst_le [Zero K] {D : ℕ} (G : Fin n → SPCircuit K m)
    (c : SPCircuit K n) (hG : ∀ i, (G i).depth ≤ D) :
    (spCompactSubst G c).depth ≤ c.depth + max D 1 := by
  classical
  rw [spCompactSubst]
  refine (depth_spSubst_le (D := max D 1) _ _ fun j => ?_).trans (by rw [depth_mapInputs])
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · simp only [Fin.lastCases_castSucc]
    exact (hG _).trans (le_max_left D 1)

theorem productDepth_spCompactSubst_le [Zero K] {D : ℕ} (G : Fin n → SPCircuit K m)
    (c : SPCircuit K n) (hG : ∀ i, (G i).productDepth ≤ D) :
    (spCompactSubst G c).productDepth ≤ c.productDepth + D := by
  classical
  rw [spCompactSubst]
  refine (productDepth_spSubst_le (D := D) _ _ fun j => ?_).trans
    (by rw [productDepth_mapInputs])
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · simp only [Fin.lastCases_castSucc]
    exact hG _

/-- Input-or-constant circuit `ρ i` (variable or scalar). -/
def spConstInput (ρ : Fin n → Fin m ⊕ K) (i : Fin n) : SPCircuit K m :=
  (ρ i).elim spVar spConst

@[simp] theorem polynomial_spConstInput [CommSemiring K] (ρ : Fin n → Fin m ⊕ K) (i : Fin n) :
    (spConstInput ρ i).polynomial = (ρ i).elim X MvPolynomial.C := by
  rw [spConstInput]; cases ρ i <;> simp

theorem circuitWireSize_spConstInput_le (ρ : Fin n → Fin m ⊕ K) (i : Fin n) :
    circuitWireSize (spConstInput ρ i) ≤ 1 := by
  rw [spConstInput]; cases ρ i <;> simp

theorem depth_spConstInput_le (ρ : Fin n → Fin m ⊕ K) (i : Fin n) :
    (spConstInput ρ i).depth ≤ 1 := by
  rw [spConstInput]; cases ρ i <;> simp

@[simp] theorem productDepth_spConstInput (ρ : Fin n → Fin m ⊕ K) (i : Fin n) :
    (spConstInput ρ i).productDepth = 0 := by
  rw [spConstInput]; cases ρ i <;> simp

/-- Affine form circuit `a i * x_{ρ i} + b i`. -/
def spAffineInput [One K] (ρ : Fin n → Fin m) (a b : Fin n → K) (i : Fin n) : SPCircuit K m :=
  spAdd ![a i, b i] ![spVar (ρ i), spConst 1]

@[simp] theorem polynomial_spAffineInput [CommSemiring K] (ρ : Fin n → Fin m) (a b : Fin n → K)
    (i : Fin n) :
    (spAffineInput ρ a b i).polynomial = MvPolynomial.C (a i) * X (ρ i) + MvPolynomial.C (b i) := by
  simp [spAffineInput, polynomial_spAdd, Fin.sum_univ_two]

@[simp] theorem circuitWireSize_spAffineInput [One K] (ρ : Fin n → Fin m) (a b : Fin n → K)
    (i : Fin n) : circuitWireSize (spAffineInput ρ a b i) = 4 := by
  simp [spAffineInput, circuitWireSize_spAdd, Fin.sum_univ_two]

theorem depth_spAffineInput_le [One K] (ρ : Fin n → Fin m) (a b : Fin n → K) (i : Fin n) :
    (spAffineInput ρ a b i).depth ≤ 2 :=
  depth_spAdd_le _ _ fun j => by fin_cases j <;> simp

theorem productDepth_spAffineInput [One K] (ρ : Fin n → Fin m) (a b : Fin n → K) (i : Fin n) :
    (spAffineInput ρ a b i).productDepth = 0 :=
  Nat.eq_zero_of_le_zero <| productDepth_spAdd_le _ _ fun j => by fin_cases j <;> simp

/-- Shift a circuit's inputs by `x_i ↦ x_i + a i`. -/
noncomputable def spShift [CommSemiring K] (a : Fin n → K) (c : SPCircuit K n) : SPCircuit K n :=
  spCompactSubst (spAffineInput id (fun _ => 1) a) c

theorem polynomial_spShift [CommSemiring K] (a : Fin n → K) (c : SPCircuit K n) :
    (spShift a c).polynomial = MvPolynomial.shift a c.polynomial := by
  rw [spShift, polynomial_spCompactSubst]
  simp only [polynomial_spAffineInput, id, C_1, one_mul]
  rfl

theorem circuitWireSize_spShift_le [CommSemiring K] (a : Fin n → K) (c : SPCircuit K n) :
    circuitWireSize (spShift a c) ≤ 5 * circuitWireSize c + 5 := by
  rw [spShift]
  have := circuitWireSize_spCompactSubst_le (W := 4) (spAffineInput id (fun _ => 1) a) c
    (fun i => by simp)
  omega

theorem depth_spShift_le [CommSemiring K] (a : Fin n → K) (c : SPCircuit K n) :
    (spShift a c).depth ≤ c.depth + 2 :=
  depth_spCompactSubst_le (D := 2) _ c (depth_spAffineInput_le _ _ _)

theorem productDepth_spShift_le [CommSemiring K] (a : Fin n → K) (c : SPCircuit K n) :
    (spShift a c).productDepth ≤ c.productDepth := by
  rw [spShift]
  simpa using productDepth_spCompactSubst_le (D := 0) (spAffineInput id (fun _ => 1) a) c fun i =>
    (productDepth_spAffineInput _ _ _ i).le

/-- Sparse sum-of-monomials circuit for a polynomial `p`. -/
noncomputable def spOfSparse [CommSemiring K] (p : MvPolynomial (Fin n) K) : SPCircuit K n :=
  (SPFormula.ofSparse p).toCircuit

@[simp] theorem polynomial_spOfSparse [CommSemiring K] (p : MvPolynomial (Fin n) K) :
    (spOfSparse p).polynomial = p := by
  rw [spOfSparse, SPCircuit.polynomial_toCircuit, SPFormula.polynomial_ofSparse]

theorem circuitWireSize_spOfSparse_le [CommSemiring K] (p : MvPolynomial (Fin n) K) :
    circuitWireSize (spOfSparse p) ≤ 2 * (p.support.card * (p.totalDegree + 1) + 1) :=
  (circuitWireSize_toCircuit_le _).trans
    (Nat.mul_le_mul_left 2 (SPFormula.nodeCount_ofSparse_le p))

theorem depth_spOfSparse_le [CommSemiring K] (p : MvPolynomial (Fin n) K) :
    (spOfSparse p).depth ≤ 2 := by
  refine (Formula.depth_toCircuit_le _).trans ?_
  rw [SPFormula.ofSparse, SPFormula.sumOn, SPFormula.add, Formula.depth_gate]
  refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) 1
  rw [SPFormula.prodOn, SPFormula.mul, Formula.depth_gate]
  exact Nat.add_le_add_right (Finset.sup_le fun _ _ => le_rfl) 1

theorem productDepth_spOfSparse_le [CommSemiring K] (p : MvPolynomial (Fin n) K) :
    (spOfSparse p).productDepth ≤ 1 :=
  (SPCircuit.productDepth_toCircuit_le _).trans (SPFormula.productDepth_ofSparse_le p)

/-- Constant-depth circuit computing a univariate polynomial `p ∈ K[X]` evaluated at `c`. -/
noncomputable def spEvalPoly [CommSemiring K] (p : Polynomial K) (c : SPCircuit K n) :
    SPCircuit K n :=
  spSumOn (range (p.natDegree + 1)) (fun k => p.coeff k) fun k =>
    spProdOn (range k) fun _ => c

theorem polynomial_spEvalPoly [CommSemiring K] (p : Polynomial K) (c : SPCircuit K n) :
    (spEvalPoly p c).polynomial = Polynomial.aeval c.polynomial p := by
  rw [spEvalPoly, polynomial_spSumOn, Polynomial.aeval_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [polynomial_spProdOn, prod_const, card_range, smul_eq_C_mul]

theorem circuitWireSize_spEvalPoly_le [CommSemiring K] (p : Polynomial K) (c : SPCircuit K n) :
    circuitWireSize (spEvalPoly p c) ≤
      (p.natDegree + 1) ^ 2 * (circuitWireSize c + 2) + p.natDegree + 2 := by
  rw [spEvalPoly, circuitWireSize_spSumOn, card_range]
  have hterm : ∀ k ∈ range (p.natDegree + 1),
      circuitWireSize (spProdOn (range k) fun _ => c) ≤
        (p.natDegree + 1) * (circuitWireSize c + 2) := by
    intro k hk
    rw [circuitWireSize_spProdOn, sum_const, card_range, smul_eq_mul]
    have hk' : k ≤ p.natDegree := mem_range_succ_iff.mp hk
    nlinarith
  have hsum := (sum_le_card_nsmul _ _ _ hterm).trans_eq (by rw [card_range, smul_eq_mul])
  nlinarith

theorem depth_spEvalPoly_le [CommSemiring K] (p : Polynomial K) (c : SPCircuit K n) :
    (spEvalPoly p c).depth ≤ c.depth + 2 :=
  depth_spSumOn_le _ _ _ fun _ _ => depth_spProdOn_le _ _ fun _ _ => le_rfl

theorem productDepth_spEvalPoly_le [CommSemiring K] (p : Polynomial K) (c : SPCircuit K n) :
    (spEvalPoly p c).productDepth ≤ c.productDepth + 1 :=
  productDepth_spSumOn_le _ _ _ fun _ _ => productDepth_spProdOn_le _ _ fun _ _ => le_rfl

end SPCircuitCombinators

section BasisConversions

variable {K : Type*} [CommSemiring K] {n : ℕ}

/-- Embed a fan-in-two arithmetic circuit into an unbounded fan-in `SPCircuit`. -/
def arithCircuitToSP (c : Circuit (arithSignature K) n 1) : SPCircuit K n :=
  c.simulate fun
    | .add => Circuit.oneGate (.add 2 ![1, 1]) id
    | .mul => Circuit.oneGate (.mul 2) id
    | .const a => Circuit.oneGate (.const a) Fin.elim0

theorem polynomial_arithCircuitToSP (c : Circuit (arithSignature K) n 1) :
    (arithCircuitToSP c).polynomial = c.polynomial 0 := by
  change (c.simulate _).eval (sigmaPiInterpretationWith K MvPolynomial.C) X 0 = _
  rw [Circuit.eval_simulate (I := arithInterpretationWith K MvPolynomial.C)]
  · rfl
  · rintro (_ | _ | a) x
    · funext j; simp [Fin.sum_univ_two]
    · funext j; simp [Fin.prod_univ_two]
    · funext j; simp

theorem circuitWireSize_arithCircuitToSP_le (c : Circuit (arithSignature K) n 1) :
    circuitWireSize (arithCircuitToSP c) ≤ 3 * c.size := by
  rw [arithCircuitToSP, circuitWireSize, Circuit.cost_program_simulate]
  exact c.program.cost_le_mul fun
    | .add => by rw [Circuit.cost_program_oneGate, sigmaPiWireWeight]
    | .mul => by rw [Circuit.cost_program_oneGate, sigmaPiWireWeight]
    | .const _ => by rw [Circuit.cost_program_oneGate, sigmaPiWireWeight]; simp

theorem depth_arithCircuitToSP_le (c : Circuit (arithSignature K) n 1) :
    (arithCircuitToSP c).depth ≤ c.depth := by
  rw [arithCircuitToSP]
  refine (Circuit.depth_simulate_le c _).trans ?_
  refine c.depthWith_le_depth fun op => ?_
  cases op <;> simp

private theorem formula_size_rename {σ : Signature} {a b : ℕ} (f : Fin a → Fin b)
    (F : Formula σ a) : (F.rename f).size = F.size := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    rw [Formula.rename, Formula.gate_bind, Formula.size_gate, Formula.size_gate]
    congr 1
    exact Finset.sum_congr rfl fun j _ => ih j

/-- Compile a linear combination of `m` inputs into a fan-in-two arithmetic formula. -/
private def arithLinearCombFormula : {m : ℕ} → (Fin m → K) → Formula (arithSignature K) m
  | 0, _ => .gate (.const 0) Fin.elim0
  | m + 1, coeff =>
      .gate₂ .add rfl
        ((arithLinearCombFormula (coeff ∘ Fin.castSucc)).rename Fin.castSucc)
        (.gate₂ .mul rfl (.gate (.const (coeff (Fin.last m))) Fin.elim0) (.input (Fin.last m)))

private theorem eval_arithLinearCombFormula {R : Type*} [CommSemiring R] (constant : K → R)
    (h0 : constant 0 = 0) {m : ℕ} (coeff : Fin m → K) (x : Fin m → R) :
    (arithLinearCombFormula coeff).eval (arithInterpretationWith K constant) x =
      ∑ j, constant (coeff j) * x j := by
  induction m with
  | zero => simp [arithLinearCombFormula, h0]
  | succ m ih =>
    rw [arithLinearCombFormula, Formula.eval_gate₂, Formula.eval_gate₂, Formula.eval_rename,
      Fin.sum_univ_castSucc]
    simp [arithInterpretationWith, Formula.eval, ih, Function.comp_def]

private theorem size_arithLinearCombFormula {m : ℕ} (coeff : Fin m → K) :
    (arithLinearCombFormula coeff).size = 3 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [arithLinearCombFormula, Formula.size_gate₂, Formula.size_gate₂, formula_size_rename, ih]
    simp [Formula.size]
    omega

/-- Compile a product of `m` inputs into a fan-in-two arithmetic formula. -/
private def arithProdFormula :
    (m : ℕ) → Formula (arithSignature K) m
  | 0 => .gate (.const 1) Fin.elim0
  | m + 1 =>
      .gate₂ .mul rfl ((arithProdFormula m).rename Fin.castSucc) (.input (Fin.last m))

private theorem eval_arithProdFormula {R : Type*} [CommSemiring R] (constant : K → R)
    (h1 : constant 1 = 1) {m : ℕ} (x : Fin m → R) :
    (arithProdFormula (K := K) m).eval (arithInterpretationWith K constant) x = ∏ j, x j := by
  induction m with
  | zero => simp [arithProdFormula, h1]
  | succ m ih =>
    rw [arithProdFormula, Formula.eval_gate₂, Formula.eval_rename, Fin.prod_univ_castSucc]
    simp [arithInterpretationWith, Formula.eval, ih, Function.comp_def]

private theorem size_arithProdFormula (m : ℕ) :
    (arithProdFormula (K := K) m).size = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [arithProdFormula, Formula.size_gate₂, formula_size_rename, ih]
    simp

/-- Compile an unbounded fan-in `SPCircuit` to a fan-in-two arithmetic circuit of size
`≤ 3 * circuitWireSize c`. -/
def spCircuitToArith (c : SPCircuit K n) : Circuit (arithSignature K) n 1 :=
  c.simulate fun
    | .add _ coeff => (arithLinearCombFormula coeff).toCircuit
    | .mul m => (arithProdFormula (K := K) m).toCircuit
    | .const a => Circuit.oneGate (.const a) Fin.elim0

theorem polynomial_spCircuitToArith (c : SPCircuit K n) :
    (spCircuitToArith c).polynomial 0 = c.polynomial := by
  change (c.simulate _).eval (arithInterpretationWith K MvPolynomial.C) X 0 = _
  rw [Circuit.eval_simulate (I := sigmaPiInterpretationWith K MvPolynomial.C)]
  · rfl
  · rintro (⟨m, coeff⟩ | ⟨m⟩ | ⟨a⟩) x
    · funext j
      rw [Formula.eval_toCircuit]
      exact eval_arithLinearCombFormula (K := K) MvPolynomial.C (map_zero _) coeff x
    · funext j
      rw [Formula.eval_toCircuit]
      exact eval_arithProdFormula (K := K) MvPolynomial.C (map_one _) x
    · funext j; simp

theorem size_spCircuitToArith_le (c : SPCircuit K n) :
    (spCircuitToArith c).size ≤ 3 * circuitWireSize c := by
  rw [spCircuitToArith, Circuit.size_simulate, circuitWireSize, Program.cost_eq_sum,
    Program.cost_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  cases (c.program.lines k).op with
  | add m coeff =>
    rw [Formula.size_toCircuit, size_arithLinearCombFormula, sigmaPiWireWeight]
    simp
  | mul m =>
    rw [Formula.size_toCircuit, size_arithProdFormula, sigmaPiWireWeight]
    simp
  | const a =>
    simp [sigmaPiWireWeight]

/-- Embed a fan-in-two arithmetic formula into an unbounded fan-in `SPFormula`. -/
def arithFormulaToSP : Formula (arithSignature K) n → SPFormula K n
  | .input i => .input i
  | .gate .add args => SPFormula.add ![1, 1] fun j => arithFormulaToSP (args j)
  | .gate .mul args => SPFormula.mul fun j => arithFormulaToSP (args j)
  | .gate (.const a) _ => SPFormula.const a

theorem polynomial_arithFormulaToSP (F : Formula (arithSignature K) n) :
    (arithFormulaToSP F).polynomial = F.eval (arithInterpretationWith K MvPolynomial.C) X := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | add => simp [arithFormulaToSP, Fin.sum_univ_two, ih]
    | mul => simp [arithFormulaToSP, Fin.prod_univ_two, ih]
    | const a => simp [arithFormulaToSP]

theorem nodeCount_arithFormulaToSP_eq (F : Formula (arithSignature K) n) :
    (arithFormulaToSP F).nodeCount = F.nodeCount := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    cases op <;> simp [arithFormulaToSP, Formula.nodeCount_gate, ih]

/-- Compile an unbounded fan-in `SPFormula` to a fan-in-two arithmetic formula. -/
def spFormulaToArith : SPFormula K n → Formula (arithSignature K) n
  | .input i => .input i
  | .gate (.add _ coeff) args =>
      (arithLinearCombFormula coeff).bind fun j => spFormulaToArith (args j)
  | .gate (.mul m) args =>
      (arithProdFormula (K := K) m).bind fun j => spFormulaToArith (args j)
  | .gate (.const a) _ => .gate (.const a) Fin.elim0

theorem eval_spFormulaToArith (F : SPFormula K n) :
    (spFormulaToArith F).eval (arithInterpretationWith K MvPolynomial.C) X = F.polynomial := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | add m coeff =>
      rw [spFormulaToArith, Formula.eval_bind, eval_arithLinearCombFormula _ (map_zero _)]
      simp [ih]
    | mul m =>
      rw [spFormulaToArith, Formula.eval_bind, eval_arithProdFormula _ (map_one _)]
      simp [ih]
    | const a =>
      simp [spFormulaToArith, SPFormula.polynomial, sigmaPiInterpretationWith]

private theorem size_bind_arithLinearComb {m : ℕ} (coeff : Fin m → K)
    (G : Fin m → Formula (arithSignature K) n) :
    ((arithLinearCombFormula coeff).bind G).size = (∑ j, (G j).size) + (3 * m + 1) := by
  induction m with
  | zero => simp [arithLinearCombFormula]
  | succ m ih =>
    rw [arithLinearCombFormula, Formula.gate₂, Formula.gate_bind, Formula.size_gate,
      Fin.sum_univ_two, Fin.sum_univ_castSucc]
    simp only [Fin.cast_refl, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Formula.rename, Formula.bind_assoc, Formula.input_bind, Function.comp_def]
    rw [ih]
    simp [Formula.gate₂, Formula.size_gate, Fin.sum_univ_two]
    omega

private theorem size_bind_arithProd {m : ℕ} (G : Fin m → Formula (arithSignature K) n) :
    ((arithProdFormula (K := K) m).bind G).size = (∑ j, (G j).size) + (m + 1) := by
  induction m with
  | zero => simp [arithProdFormula]
  | succ m ih =>
    rw [arithProdFormula, Formula.gate₂, Formula.gate_bind, Formula.size_gate,
      Fin.sum_univ_two, Fin.sum_univ_castSucc]
    simp only [Fin.cast_refl, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Formula.rename, Formula.bind_assoc, Formula.input_bind]
    rw [ih]
    omega

theorem size_spFormulaToArith_le (F : SPFormula K n) :
    (spFormulaToArith F).size ≤ 4 * F.nodeCount := by
  suffices h : (spFormulaToArith F).size + 3 ≤ 4 * F.nodeCount by omega
  induction F with
  | input i => simp [spFormulaToArith]
  | gate op args ih =>
    cases op with
    | add m coeff =>
      rw [spFormulaToArith, size_bind_arithLinearComb, Formula.nodeCount_gate]
      have hsum : ∑ j : Fin m, ((spFormulaToArith (args j)).size + 3) ≤
          ∑ j : Fin m, 4 * (args j).nodeCount :=
        Finset.sum_le_sum fun j _ => ih j
      rw [Finset.sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        ← mul_sum] at hsum
      have heq : ∑ i : Fin m, (args i).nodeCount = ∑ j, (args j).nodeCount := rfl
      omega
    | mul m =>
      rw [spFormulaToArith, size_bind_arithProd, Formula.nodeCount_gate]
      have hsum : ∑ j : Fin m, ((spFormulaToArith (args j)).size + 3) ≤
          ∑ j : Fin m, 4 * (args j).nodeCount :=
        Finset.sum_le_sum fun j _ => ih j
      rw [Finset.sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        ← mul_sum] at hsum
      have heq : ∑ i : Fin m, (args i).nodeCount = ∑ j, (args j).nodeCount := rfl
      omega
    | const a => simp [spFormulaToArith, Formula.nodeCount_gate]

end BasisConversions

end CslibFrontier.Computability.Circuit.Arithmetic
