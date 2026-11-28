module
-- upstream: candidate

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Program
public import CslibFrontier.Computability.Circuit.WireNumber
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import CslibFrontier.Computability.Circuit.Depth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card

/-!
# Syntactic Degree Vectors and Multi-$k$-ic Arithmetic Circuits

Core definitions for syntactically multi-$k$-ic and syntactically multilinear algebraic circuits
built on `Cslib.Circuits.Circuit`, `Cslib.Circuits.arithSignature`, and
`Cslib.Circuits.Arithmetic.SPCircuit`.

## Main definitions

* `CslibFrontier.Circuits.Arithmetic.Multilinear.edgeCountProgram`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.edgeCount`: number of incoming wire edges in a
  straight-line program or circuit.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.reachableWires`: wires reachable from a given
  wire.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.ArithGate`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.lineGate`: non-dependent view of a line in a
  binary arithmetic program.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.arithVarVec`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.spVarVec`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.varWeight`: syntactic variable-degree vectors and
  their $\ell_1$-weights.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.IsArithMultiKic`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.IsSPMultiKic`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.IsArithMultilinear`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.IsSPMultilinear`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.HasDisjointProductVarsArith`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.HasDisjointProductVarsSP`: syntactically
  multi-$k$-ic and syntactically multilinear circuit predicates and their equivalence at `k = 1`.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.gatePoly`: formal polynomial computed at a wire.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.IsRightHeavy`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.makeRightHeavy`: right-heavy normalization of
  binary arithmetic programs.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.IsBalancedSP`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.AddFanInAtMost`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.IsSigmaPiDelta`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.IsSPSPBounded`: balanced circuits,
  $(\Sigma\Pi)^\Delta$ circuits, and depth-4 $\Sigma\Pi(\Sigma\Pi)_t$ circuits.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.FlatProgram`: cast-free topological specification
  compiling to `Cslib.Circuits.Program`.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic.Multilinear

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial Function

/-! ### Edge counts and reachable wires -/

/-- The number of edges (total incoming wire ports across all gates) in a straight-line program. -/
def edgeCountProgram {σ : Signature} {n g : ℕ} (p : Program σ n g) : ℕ :=
  ∑ k : Fin g, σ.Arity (p.lines k).op

/-- The number of edges (incoming wire ports) in a circuit. -/
def edgeCount {σ : Signature} {n m : ℕ} (c : Circuit σ n m) : ℕ :=
  edgeCountProgram c.program

/-- Expansion of `edgeCount` as `edgeCountProgram c.program`. -/
@[simp] theorem edgeCount_eq {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    edgeCount c = edgeCountProgram c.program := by rfl

/-- The empty program has zero edges. -/
@[simp] theorem edgeCountProgram_empty {σ : Signature} {n : ℕ} :
    edgeCountProgram (Program.empty : Program σ n 0) = 0 := by
  simp [edgeCountProgram]

/-- Appending a gate adds its arity to the edge count of the program. -/
@[simp] theorem edgeCountProgram_gate {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (l : Line σ n g) :
    edgeCountProgram (p.gate l) = edgeCountProgram p + σ.Arity l.op := by
  simp only [edgeCountProgram, Fin.sum_univ_castSucc, Program.lines_gate_castSucc,
    Program.lines_gate_last, Line.mapWires_op]

/-- Every wire read by a gate `k` has strictly smaller wire number than `Wire.gate k`. -/
theorem wire_toNat_lt_gate {σ : Signature} {n g : ℕ} (p : Program σ n g) (k : Fin g)
    (a : Fin (σ.Arity (p.lines k).op)) :
    ((p.lines k).wires a).toNat < (Wire.gate k : Wire n g).toNat := by
  cases hw : (p.lines k).wires a with
  | input i =>
    simp only [Wire.toNat_input, Wire.toNat_gate]
    omega
  | gate j =>
    have hlt := p.lt_of_lines_wires_eq_gate k a j hw
    simp only [Wire.toNat_gate]
    omega

/-- The finite set of wires reachable from a wire `w` in a straight-line program `p`. -/
def reachableWires {σ : Signature} {n : ℕ} :
    ∀ {g : ℕ}, Program σ n g → Wire n g → Finset (Wire n g)
  | _, .empty, w => {w}
  | _, .gate q line, w =>
    w.lastCases
      (insert (.gate (Fin.last _))
        (Finset.univ.biUnion fun a ↦ (reachableWires q (line.wires a)).image Wire.castSucc))
      (fun w' ↦ (reachableWires q w').image Wire.castSucc)

/-- Reachable wires in the empty program consist solely of the wire itself. -/
@[simp] theorem reachableWires_empty {σ : Signature} {n : ℕ} (w : Wire n 0) :
    reachableWires (Program.empty : Program σ n 0) w = {w} := by rfl

/-- Appending a gate maps earlier reachable wires via `Wire.castSucc`. -/
@[simp] theorem reachableWires_gate_castSucc {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (line : Line σ n g) (w : Wire n g) :
    reachableWires (p.gate line) w.castSucc = (reachableWires p w).image Wire.castSucc := by
  cases w with
  | input i => rfl
  | gate j => simp [reachableWires, Wire.lastCases]

/-- Reachable wires from the newly appended last gate. -/
@[simp] theorem reachableWires_gate_last {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (line : Line σ n g) :
    reachableWires (p.gate line) (.gate (Fin.last g)) =
      insert (.gate (Fin.last g))
        (Finset.univ.biUnion fun a ↦ (reachableWires p (line.wires a)).image Wire.castSucc) := by
  simp [reachableWires, Wire.lastCases]

/-- Every wire is reachable from itself. -/
theorem self_mem_reachableWires {σ : Signature} {n g : ℕ} (p : Program σ n g) (w : Wire n g) :
    w ∈ reachableWires p w := by
  induction p with
  | empty => simp [reachableWires]
  | gate q line ih =>
    induction w using Wire.lastCases with
    | last => simp [reachableWires_gate_last]
    | castSucc w' =>
      rw [reachableWires_gate_castSucc]
      exact Finset.mem_image_of_mem _ (ih w')

/-- The reachable wires of an input wire consist solely of that input wire. -/
@[simp] theorem reachableWires_input {σ : Signature} {n g : ℕ} (p : Program σ n g) (i : Fin n) :
    reachableWires p (.input i) = {.input i} := by
  induction p with
  | empty => rfl
  | gate q line ih =>
    have h := reachableWires_gate_castSucc q line (.input i)
    simp only [Wire.castSucc_input] at h
    rw [h, ih]
    simp

/-- Every wire in `reachableWires p w` is either `w` itself or read by some gate of `p`. -/
theorem reachableWires_subset_insert_children {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (w : Wire n g) :
    reachableWires p w ⊆
      insert w (Finset.univ.biUnion fun k : Fin g ↦ Finset.univ.image (p.lines k).wires) := by
  induction p with
  | empty =>
    intro u hu
    simp only [reachableWires, Finset.mem_singleton] at hu
    simp [hu]
  | @gate g q line ih =>
    have hchild_cast : ∀ (k : Fin g) (u₀ : Wire n g),
        u₀ ∈ Finset.univ.image (q.lines k).wires →
        u₀.castSucc ∈ Finset.univ.image ((q.gate line).lines k.castSucc).wires := by
      intro k u₀ hk
      rw [Program.lines_gate_castSucc]
      rcases Finset.mem_image.mp hk with ⟨b, -, rfl⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, by simp⟩
    induction w using Wire.lastCases with
    | last =>
      intro u hu
      rw [reachableWires_gate_last] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rcases Finset.mem_biUnion.mp hu' with ⟨a, -, hua⟩
        rcases Finset.mem_image.mp hua with ⟨u₀, hu₀, rfl⟩
        rcases Finset.mem_insert.mp (ih (line.wires a) hu₀) with rfl | hchild
        · refine Finset.mem_biUnion.mpr ⟨Fin.last g, Finset.mem_univ _, ?_⟩
          rw [Program.lines_gate_last]
          exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simp⟩
        · rcases Finset.mem_biUnion.mp hchild with ⟨k, -, hk⟩
          exact Finset.mem_biUnion.mpr ⟨k.castSucc, Finset.mem_univ _, hchild_cast k u₀ hk⟩
    | castSucc w' =>
      intro u hu
      rw [reachableWires_gate_castSucc] at hu
      rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
      rcases Finset.mem_insert.mp (ih w' hu₀) with rfl | hchild
      · exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rcases Finset.mem_biUnion.mp hchild with ⟨k, -, hk⟩
        exact Finset.mem_biUnion.mpr ⟨k.castSucc, Finset.mem_univ _, hchild_cast k u₀ hk⟩

/-- The number of wires reachable from `w` is at most `1 + edgeCountProgram p`. -/
theorem card_reachableWires_le {σ : Signature} {n g : ℕ} (p : Program σ n g) (w : Wire n g) :
    (reachableWires p w).card ≤ 1 + edgeCountProgram p := by
  calc
    (reachableWires p w).card
        ≤ (insert w (Finset.univ.biUnion fun k : Fin g ↦
            Finset.univ.image (p.lines k).wires)).card :=
          Finset.card_le_card (reachableWires_subset_insert_children p w)
    _ ≤ 1 + (Finset.univ.biUnion fun k : Fin g ↦
            Finset.univ.image (p.lines k).wires).card := by
          simpa [Nat.add_comm] using Finset.card_insert_le w _
    _ ≤ 1 + ∑ k : Fin g, (Finset.univ.image (p.lines k).wires).card :=
          Nat.add_le_add_left Finset.card_biUnion_le 1
    _ ≤ 1 + ∑ k : Fin g, (Finset.univ : Finset (Fin (σ.Arity (p.lines k).op))).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le) 1
    _ = 1 + edgeCountProgram p := by
          simp [edgeCountProgram]

/-- Every input in `p.wireSupport w` appears as an input wire in `reachableWires p w`. -/
theorem input_mem_reachableWires_of_mem_wireSupport {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (w : Wire n g) {i : Fin n} (hi : i ∈ p.wireSupport w) :
    Wire.input i ∈ reachableWires p w := by
  induction p with
  | empty =>
    cases w with
    | input j =>
      simp only [Program.wireSupport_input, Finset.mem_singleton] at hi
      simp [reachableWires, hi]
    | gate k => exact k.elim0
  | @gate g q line ih =>
    induction w using Wire.lastCases with
    | last =>
      rw [Program.wireSupport_gate_last, Line.mem_inputSupport] at hi
      rcases hi with ⟨a, ha⟩
      rw [reachableWires_gate_last]
      apply Finset.mem_insert_of_mem
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩
      exact Finset.mem_image.mpr ⟨.input i, ih (line.wires a) ha, rfl⟩
    | castSucc w' =>
      rw [Program.wireSupport_gate_castSucc] at hi
      rw [reachableWires_gate_castSucc]
      exact Finset.mem_image.mpr ⟨.input i, ih w' hi, rfl⟩

/-- The number of input variables supporting a wire `w` is at most `1 + edgeCountProgram p`. -/
theorem card_wireSupport_le {σ : Signature} {n g : ℕ} (p : Program σ n g) (w : Wire n g) :
    (p.wireSupport w).card ≤ 1 + edgeCountProgram p := by
  have hsub : (p.wireSupport w).image (Wire.input : Fin n → Wire n g) ⊆ reachableWires p w := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    exact input_mem_reachableWires_of_mem_wireSupport p w hi
  have hinj : Function.Injective (Wire.input : Fin n → Wire n g) := fun _ _ h ↦ by cases h; rfl
  calc
    (p.wireSupport w).card = ((p.wireSupport w).image Wire.input).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (reachableWires p w).card := Finset.card_le_card hsub
    _ ≤ 1 + edgeCountProgram p := card_reachableWires_le p w

/-- If a gate `.gate k` is reachable from `w`, then every wire read by `k` is reachable from `w`. -/
theorem child_mem_reachableWires {σ : Signature} {n g : ℕ} (p : Program σ n g)
    {w : Wire n g} {k : Fin g} (hk : Wire.gate k ∈ reachableWires p w)
    (a : Fin (σ.Arity (p.lines k).op)) :
    (p.lines k).wires a ∈ reachableWires p w := by
  induction p with
  | empty => exact k.elim0
  | @gate g q line ih =>
    induction w using Wire.lastCases with
    | last =>
      rw [reachableWires_gate_last] at hk ⊢
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k hk a
      · intro _ a'
        apply Finset.mem_insert_of_mem
        revert a'
        rw [Program.lines_gate_last]
        intro a'
        refine Finset.mem_biUnion.mpr ⟨a', Finset.mem_univ _, ?_⟩
        exact Finset.mem_image_of_mem _ (self_mem_reachableWires q _)
      · intro hk' a'
        rcases Finset.mem_insert.mp hk' with heq | hmem
        · exfalso
          have hlt := k'.isLt
          have hval : k'.val = g := congrArg Fin.val (Wire.gate.inj heq)
          omega
        · rcases Finset.mem_biUnion.mp hmem with ⟨b, -, hb⟩
          rcases Finset.mem_image.mp hb with ⟨u₀, hu₀, hu₀eq⟩
          have hu₀k : u₀ = .gate k' := by
            cases u₀ with
            | input _ => cases hu₀eq
            | gate j =>
              exact congrArg Wire.gate (Fin.castSucc_injective _ (Wire.gate.inj hu₀eq))
          subst hu₀k
          apply Finset.mem_insert_of_mem
          refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, ?_⟩
          revert a'
          rw [Program.lines_gate_castSucc]
          intro a'
          exact Finset.mem_image_of_mem _ (ih hu₀ a')
    | castSucc w' =>
      rw [reachableWires_gate_castSucc] at hk ⊢
      rcases Finset.mem_image.mp hk with ⟨u₀, hu₀, hu₀eq⟩
      cases u₀ with
      | input _ => cases hu₀eq
      | gate k' =>
        have hk' : k'.castSucc = k := Wire.gate.inj hu₀eq
        subst hk'
        revert a
        rw [Program.lines_gate_castSucc]
        intro a
        exact Finset.mem_image_of_mem _ (ih hu₀ a)

/-! ### Unpacked binary arithmetic gate view -/

/-- Decoupled non-dependent view of a line in a binary arithmetic program (`arithSignature K`). -/
inductive ArithGate (K : Type*) (n g : ℕ) where
  /-- Constant gate with value `c`. -/
  | const (c : K)
  /-- Addition gate summing `w₀` and `w₁`. -/
  | add (w₀ w₁ : Wire n g)
  /-- Multiplication gate multiplying `wL` (left) and `wR` (right). -/
  | mul (wL wR : Wire n g)

/-- Boolean test whether an `ArithGate` is a constant gate. -/
def ArithGate.isConst {K : Type*} {n g : ℕ} : ArithGate K n g → Bool
  | .const _ => true
  | .add _ _ => false
  | .mul _ _ => false

/-- `isConst` on `.const` is `true`. -/
@[simp] theorem ArithGate.isConst_const {K : Type*} {n g : ℕ} (c : K) :
    (ArithGate.const c : ArithGate K n g).isConst = true := by rfl

/-- `isConst` on `.add` is `false`. -/
@[simp] theorem ArithGate.isConst_add {K : Type*} {n g : ℕ} (w₀ w₁ : Wire n g) :
    (ArithGate.add w₀ w₁ : ArithGate K n g).isConst = false := by rfl

/-- `isConst` on `.mul` is `false`. -/
@[simp] theorem ArithGate.isConst_mul {K : Type*} {n g : ℕ} (wL wR : Wire n g) :
    (ArithGate.mul wL wR : ArithGate K n g).isConst = false := by rfl

/-- Convert a `Line (arithSignature K) n g` into an `ArithGate K n g`. -/
def lineGate {K : Type*} {n g : ℕ} (l : Line (arithSignature K) n g) : ArithGate K n g :=
  match l with
  | ⟨.const c, _⟩ => .const c
  | ⟨.add, w⟩ => .add (w 0) (w 1)
  | ⟨.mul, w⟩ => .mul (w 0) (w 1)

/-- `lineGate` on a constant line. -/
@[simp] theorem lineGate_const {K : Type*} {n g : ℕ} (c : K) (w : Fin 0 → Wire n g) :
    lineGate (⟨.const c, w⟩ : Line (arithSignature K) n g) = .const c := by rfl

/-- `lineGate` on an addition line. -/
@[simp] theorem lineGate_add {K : Type*} {n g : ℕ} (w : Fin 2 → Wire n g) :
    lineGate (⟨.add, w⟩ : Line (arithSignature K) n g) = .add (w 0) (w 1) := by rfl

/-- `lineGate` on a multiplication line. -/
@[simp] theorem lineGate_mul {K : Type*} {n g : ℕ} (w : Fin 2 → Wire n g) :
    lineGate (⟨.mul, w⟩ : Line (arithSignature K) n g) = .mul (w 0) (w 1) := by rfl

/-- The children of an addition gate have strictly smaller wire number than the gate itself. -/
theorem lineGate_add_toNat_lt {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    {k : Fin g} {w₀ w₁ : Wire n g} (h : lineGate (p.lines k) = .add w₀ w₁) :
    w₀.toNat < (Wire.gate k : Wire n g).toNat ∧ w₁.toNat < (Wire.gate k : Wire n g).toNat := by
  have h0 := wire_toNat_lt_gate p k
  rcases hl : p.lines k with ⟨op, wires⟩
  rw [hl] at h h0
  cases op with
  | const _ => cases h
  | mul => cases h
  | add =>
    cases h
    exact ⟨h0 0, h0 1⟩

/-- The children of a multiplication gate have strictly smaller wire number than the gate itself. -/
theorem lineGate_mul_toNat_lt {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    {k : Fin g} {wL wR : Wire n g} (h : lineGate (p.lines k) = .mul wL wR) :
    wL.toNat < (Wire.gate k : Wire n g).toNat ∧ wR.toNat < (Wire.gate k : Wire n g).toNat := by
  have h0 := wire_toNat_lt_gate p k
  rcases hl : p.lines k with ⟨op, wires⟩
  rw [hl] at h h0
  cases op with
  | const _ => cases h
  | add => cases h
  | mul =>
    cases h
    exact ⟨h0 0, h0 1⟩

/-- Non-dependent induction over wires of a binary arithmetic program using `lineGate`. -/
theorem arith_wire_induction {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    {P : Wire n g → Prop}
    (input : ∀ i, P (.input i))
    (const : ∀ k c, lineGate (p.lines k) = .const c → P (.gate k))
    (add : ∀ k w₀ w₁, lineGate (p.lines k) = .add w₀ w₁ → P w₀ → P w₁ → P (.gate k))
    (mul : ∀ k wL wR, lineGate (p.lines k) = .mul wL wR → P wL → P wR → P (.gate k))
    (w : Wire n g) : P w := by
  suffices h : ∀ (m : ℕ) (w : Wire n g), w.toNat = m → P w from h w.toNat w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hw
    cases w with
    | input i => exact input i
    | gate k =>
      rcases hl : lineGate (p.lines k) with c | ⟨w₀, w₁⟩ | ⟨wL, wR⟩
      · exact const k c hl
      · have hlt := lineGate_add_toNat_lt p hl
        exact add k w₀ w₁ hl (ih w₀.toNat (hw ▸ hlt.1) w₀ rfl) (ih w₁.toNat (hw ▸ hlt.2) w₁ rfl)
      · have hlt := lineGate_mul_toNat_lt p hl
        exact mul k wL wR hl (ih wL.toNat (hw ▸ hlt.1) wL rfl) (ih wR.toNat (hw ▸ hlt.2) wR rfl)

/-! ### Syntactic `Var` vector and multi-$k$-ic / multilinear predicates -/

/-- Interpretation computing the syntactic $\mathrm{Var}$ degree vector in `Fin n → ℕ` for binary
arithmetic circuits: `+` takes coordinatewise `max`, `×` adds coordinatewise, constants give `0`. -/
def varOpArith (K : Type*) (n : ℕ) : Interpretation (arithSignature K) (Fin n → ℕ)
  | .add, v => fun i ↦ max (v 0 i) (v 1 i)
  | .mul, v => fun i ↦ v 0 i + v 1 i
  | .const _, _ => fun _ ↦ 0

/-- Syntactic variable-degree vector $\mathrm{Var}(w) \in \mathbb{N}^n$ for a wire `w` of a binary
arithmetic program. -/
def arithVarVec {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g) :
    Wire n g → (Fin n → ℕ) :=
  p.trace (varOpArith K n) (fun i j ↦ if i = j then 1 else 0)

/-- Interpretation computing the syntactic $\mathrm{Var}$ degree vector in `Fin n → ℕ` for unbounded
fan-in
$\Sigma\Pi$ circuits: sum gates take coordinatewise `sup`, product gates sum coordinatewise,
constants give `0`. -/
def varOpSP (K : Type*) (n : ℕ) : Interpretation (sigmaPiSignature K) (Fin n → ℕ)
  | .add _ _, v => fun i ↦ Finset.univ.sup (fun j ↦ v j i)
  | .mul _, v => fun i ↦ ∑ j, v j i
  | .const _, _ => fun _ ↦ 0

/-- Syntactic variable-degree vector $\mathrm{Var}(w) \in \mathbb{N}^n$ for a wire `w` of an
unbounded
fan-in $\Sigma\Pi$ program. -/
def spVarVec {K : Type*} {n g : ℕ} (p : Program (sigmaPiSignature K) n g) :
    Wire n g → (Fin n → ℕ) :=
  p.trace (varOpSP K n) (fun i j ↦ if i = j then 1 else 0)

/-- The $\ell_1$-weight $|\vec{d}| = \sum_i d_i$ of a degree vector. -/
def varWeight {n : ℕ} (d : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, d i

/-- Expansion of `varWeight` as a finite sum over coordinates. -/
theorem varWeight_eq_sum {n : ℕ} (d : Fin n → ℕ) :
    varWeight d = ∑ i : Fin n, d i := by rfl

/-- `varOpSP` on `.const` is `0`. -/
@[simp] theorem varOpSP_const {K : Type*} {n : ℕ} (c : K) (v : Fin 0 → Fin n → ℕ) :
    varOpSP K n (.const c) v = 0 := by rfl

/-- `varOpSP` on `.add` is coordinatewise `Finset.univ.sup`. -/
@[simp] theorem varOpSP_add {K : Type*} {n m : ℕ} (c : Fin m → K) (v : Fin m → Fin n → ℕ)
    (i : Fin n) :
    varOpSP K n (.add m c) v i = Finset.univ.sup (fun j ↦ v j i) := by rfl

/-- `varOpSP` on `.mul` is coordinatewise sum. -/
@[simp] theorem varOpSP_mul {K : Type*} {n m : ℕ} (v : Fin m → Fin n → ℕ) (i : Fin n) :
    varOpSP K n (.mul m) v i = ∑ j, v j i := by rfl

/-- Trace expansion of `arithVarVec`. -/
theorem arithVarVec_eq_trace {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    (w : Wire n g) :
    arithVarVec p w = p.trace (varOpArith K n) (fun i j ↦ if i = j then 1 else 0) w := by rfl

/-- Trace expansion of `spVarVec`. -/
theorem spVarVec_eq_trace {K : Type*} {n g : ℕ} (p : Program (sigmaPiSignature K) n g)
    (w : Wire n g) :
    spVarVec p w = p.trace (varOpSP K n) (fun i j ↦ if i = j then 1 else 0) w := by rfl

/-- Weight of the zero vector is zero. -/
@[simp] theorem varWeight_zero {n : ℕ} : varWeight (0 : Fin n → ℕ) = 0 := by
  simp [varWeight]

/-- Weight is additive on degree vectors. -/
@[simp] theorem varWeight_add {n : ℕ} (d₁ d₂ : Fin n → ℕ) :
    varWeight (d₁ + d₂) = varWeight d₁ + varWeight d₂ := by
  simp [varWeight, Finset.sum_add_distrib]

/-- Weight is monotone under coordinatewise inequality `≤`. -/
@[gcongr] theorem varWeight_mono {n : ℕ} {d₁ d₂ : Fin n → ℕ} (h : d₁ ≤ d₂) :
    varWeight d₁ ≤ varWeight d₂ :=
  Finset.sum_le_sum fun i _ ↦ h i

/-- Weight of a single basis vector `if i = · then 1 else 0` is `1`. -/
@[simp] theorem varWeight_single {n : ℕ} (i : Fin n) :
    varWeight (fun j : Fin n ↦ if i = j then 1 else 0) = 1 := by
  simp [varWeight]

/-- `arithVarVec` of an input wire `.input i`. -/
@[simp] theorem arithVarVec_input {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    (i : Fin n) :
    arithVarVec p (.input i) = fun j ↦ if i = j then 1 else 0 := by
  rfl

/-- Appending a gate preserves `arithVarVec` on earlier wires. -/
@[simp] theorem arithVarVec_gate_castSucc {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (line : Line (arithSignature K) n g) (w : Wire n g) :
    arithVarVec (p.gate line) w.castSucc = arithVarVec p w :=
  p.trace_gate_castSucc line (varOpArith K n) _ w

/-- `arithVarVec` of the newly appended last gate. -/
@[simp] theorem arithVarVec_gate_last {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (line : Line (arithSignature K) n g) :
    arithVarVec (p.gate line) (.gate (Fin.last g)) =
      varOpArith K n line.op (fun a ↦ arithVarVec p (line.wires a)) :=
  p.trace_gate_last line (varOpArith K n) _

/-- `varOpArith` on `.const` is `0`. -/
@[simp] theorem varOpArith_const {K : Type*} {n : ℕ} (c : K) (v : Fin 0 → Fin n → ℕ) :
    varOpArith K n (.const c) v = 0 := by rfl

/-- `varOpArith` on `.add` is coordinatewise `max`. -/
@[simp] theorem varOpArith_add {K : Type*} {n : ℕ} (v : Fin 2 → Fin n → ℕ) (i : Fin n) :
    varOpArith K n .add v i = max (v 0 i) (v 1 i) := by rfl

/-- `varOpArith` on `.mul` is coordinatewise `+`. -/
@[simp] theorem varOpArith_mul {K : Type*} {n : ℕ} (v : Fin 2 → Fin n → ℕ) (i : Fin n) :
    varOpArith K n .mul v i = v 0 i + v 1 i := by rfl

/-- `arithVarVec` of a constant gate is `0`. -/
theorem arithVarVec_const {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    {k : Fin g} {c : K} (h : lineGate (p.lines k) = .const c) :
    arithVarVec p (.gate k) = 0 := by
  rw [arithVarVec, Program.trace_gate]
  rcases hl : p.lines k with ⟨op, wires⟩
  rw [hl] at h
  cases op with
  | const c' => rfl
  | add => cases h
  | mul => cases h

/-- `arithVarVec` of an addition gate is the coordinatewise maximum of its children. -/
theorem arithVarVec_add {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    {k : Fin g} {w₀ w₁ : Wire n g} (h : lineGate (p.lines k) = .add w₀ w₁) :
    arithVarVec p (.gate k) = fun i ↦ max (arithVarVec p w₀ i) (arithVarVec p w₁ i) := by
  rw [arithVarVec, Program.trace_gate]
  rcases hl : p.lines k with ⟨op, wires⟩
  rw [hl] at h
  cases op with
  | const _ => cases h
  | mul => cases h
  | add => cases h; rfl

/-- `arithVarVec` of a multiplication gate is the coordinatewise sum of its children. -/
theorem arithVarVec_mul {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    {k : Fin g} {wL wR : Wire n g} (h : lineGate (p.lines k) = .mul wL wR) :
    arithVarVec p (.gate k) = arithVarVec p wL + arithVarVec p wR := by
  rw [arithVarVec, Program.trace_gate]
  rcases hl : p.lines k with ⟨op, wires⟩
  rw [hl] at h
  cases op with
  | const _ => cases h
  | add => cases h
  | mul => cases h; rfl

/-- `spVarVec` of an input wire `.input i`. -/
@[simp] theorem spVarVec_input {K : Type*} {n g : ℕ} (p : Program (sigmaPiSignature K) n g)
    (i : Fin n) :
    spVarVec p (.input i) = fun j ↦ if i = j then 1 else 0 := by
  rfl

/-- `spVarVec` of a gate wire equals `varOpSP` applied to its children. -/
theorem spVarVec_gate {K : Type*} {n g : ℕ} (p : Program (sigmaPiSignature K) n g) (k : Fin g) :
    spVarVec p (.gate k) =
      varOpSP K n (p.lines k).op (fun a ↦ spVarVec p ((p.lines k).wires a)) :=
  p.trace_gate (varOpSP K n) _ k

/-- Appending a gate preserves `spVarVec` on earlier wires. -/
@[simp] theorem spVarVec_gate_castSucc {K : Type*} {n g : ℕ} (p : Program (sigmaPiSignature K) n g)
    (line : Line (sigmaPiSignature K) n g) (w : Wire n g) :
    spVarVec (p.gate line) w.castSucc = spVarVec p w :=
  p.trace_gate_castSucc line (varOpSP K n) _ w

/-- `spVarVec` of the newly appended last gate. -/
@[simp] theorem spVarVec_gate_last {K : Type*} {n g : ℕ} (p : Program (sigmaPiSignature K) n g)
    (line : Line (sigmaPiSignature K) n g) :
    spVarVec (p.gate line) (.gate (Fin.last g)) =
      varOpSP K n line.op (fun a ↦ spVarVec p (line.wires a)) :=
  p.trace_gate_last line (varOpSP K n) _

/-- Positive entries of `arithVarVec p w` are exactly the variables in `p.wireSupport w`. -/
theorem arithVarVec_pos_iff_mem_wireSupport {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (w : Wire n g) (i : Fin n) :
    0 < arithVarVec p w i ↔ i ∈ p.wireSupport w := by
  induction p with
  | empty =>
    cases w with
    | input j =>
      simp only [arithVarVec_input, Program.wireSupport_input, Finset.mem_singleton]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    | gate k => exact k.elim0
  | @gate g q line ih =>
    induction w using Wire.lastCases with
    | last =>
      rw [Program.wireSupport_gate_last, Line.mem_inputSupport]
      change 0 < (q.gate line).trace (varOpArith K n) _ (.gate (Fin.last g)) i ↔ _
      rw [Program.trace_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const c => simp [varOpArith]
      | add =>
        simp only [varOpArith, lt_max_iff, arithSignature, ArithOp.arity, Fin.exists_fin_two]
        exact or_congr (ih (wires 0)) (ih (wires 1))
      | mul =>
        simp only [varOpArith, Nat.add_pos_iff_pos_or_pos, arithSignature, ArithOp.arity,
          Fin.exists_fin_two]
        exact or_congr (ih (wires 0)) (ih (wires 1))
    | castSucc w' =>
      rw [Program.wireSupport_gate_castSucc]
      change 0 < (q.gate line).trace (varOpArith K n) _ w'.castSucc i ↔ _
      rw [Program.trace_gate_castSucc]
      exact ih w'

/-- Positive entries of `spVarVec p w` are exactly the variables in `p.wireSupport w`. -/
theorem spVarVec_pos_iff_mem_wireSupport {K : Type*} {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (w : Wire n g) (i : Fin n) :
    0 < spVarVec p w i ↔ i ∈ p.wireSupport w := by
  induction p with
  | empty =>
    cases w with
    | input j =>
      simp only [spVarVec_input, Program.wireSupport_input, Finset.mem_singleton]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    | gate k => exact k.elim0
  | @gate g q line ih =>
    induction w using Wire.lastCases with
    | last =>
      rw [Program.wireSupport_gate_last, Line.mem_inputSupport, spVarVec_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const c => simp [varOpSP]
      | add m c =>
        simp only [varOpSP, Finset.lt_sup_iff, Finset.mem_univ, true_and]
        exact exists_congr fun j ↦ ih (wires j)
      | mul m =>
        simp only [varOpSP, Finset.sum_pos_iff, Finset.mem_univ, true_and]
        exact exists_congr fun j ↦ ih (wires j)
    | castSucc w' =>
      rw [Program.wireSupport_gate_castSucc, spVarVec_gate_castSucc]
      exact ih w'

/-- A binary arithmetic circuit is syntactically multi-$k$-ic if $\mathrm{Var}(w) \in \{0, \ldots,
k\}^n$
for all wires `w`. -/
def IsArithMultiKic {K : Type*} {n : ℕ} (k : ℕ) (C : Circuit (arithSignature K) n 1) : Prop :=
  ∀ (w : Wire n C.size) (i : Fin n), arithVarVec C.program w i ≤ k

/-- A binary arithmetic circuit is syntactically multilinear if it is syntactically multi-$1$-ic
(equivalently, syntactically multi-1-ic). -/
def IsArithMultilinear {K : Type*} {n : ℕ} (C : Circuit (arithSignature K) n 1) : Prop :=
  IsArithMultiKic 1 C

/-- Disjoint-variables characterization of syntactic multilinearity for binary arithmetic circuits
via disjoint product supports: at every product gate, its children have disjoint variable
supports. -/
def HasDisjointProductVarsArith {K : Type*} {n : ℕ} (C : Circuit (arithSignature K) n 1) : Prop :=
  ∀ (g : Fin C.size) (wL wR : Wire n C.size),
    lineGate (C.program.lines g) = .mul wL wR →
    Disjoint (C.program.wireSupport wL) (C.program.wireSupport wR)

/-- Equivalence of disjoint-product multilinearity and syntactic multi-1-icity for binary
arithmetic circuits. -/
theorem isArithMultilinear_iff_hasDisjointProductVars {K : Type*} {n : ℕ}
    (C : Circuit (arithSignature K) n 1) :
    IsArithMultilinear C ↔ HasDisjointProductVarsArith C := by
  constructor
  · intro hml g wL wR hmul
    rw [Finset.disjoint_left]
    intro i hiL hiR
    have hL : 0 < arithVarVec C.program wL i :=
      (arithVarVec_pos_iff_mem_wireSupport C.program wL i).mpr hiL
    have hR : 0 < arithVarVec C.program wR i :=
      (arithVarVec_pos_iff_mem_wireSupport C.program wR i).mpr hiR
    have hle := hml (.gate g) i
    rw [arithVarVec_mul C.program hmul, Pi.add_apply] at hle
    omega
  · intro hdisj w
    refine arith_wire_induction C.program (P := fun w ↦ ∀ i, arithVarVec C.program w i ≤ 1)
      ?_ ?_ ?_ ?_ w
    · intro j i
      simp only [arithVarVec_input]
      split_ifs <;> omega
    · intro g c hl i
      rw [arithVarVec_const C.program hl]; exact Nat.zero_le 1
    · intro g w₀ w₁ hl ih₀ ih₁ i
      rw [arithVarVec_add C.program hl]
      exact max_le (ih₀ i) (ih₁ i)
    · intro g wL wR hl ihL ihR i
      rw [arithVarVec_mul C.program hl, Pi.add_apply]
      have hd := hdisj g wL wR hl
      have hL1 := ihL i
      have hR1 := ihR i
      by_cases hL0 : 0 < arithVarVec C.program wL i
      · have hiL := (arithVarVec_pos_iff_mem_wireSupport C.program wL i).mp hL0
        have hiR : i ∉ C.program.wireSupport wR := Finset.disjoint_left.mp hd hiL
        have hR0 : ¬ 0 < arithVarVec C.program wR i :=
          mt (arithVarVec_pos_iff_mem_wireSupport C.program wR i).mp hiR
        omega
      · omega

/-- An unbounded fan-in $\Sigma\Pi$ circuit is syntactically multi-$k$-ic if
$\mathrm{Var}(w) \in \{0, \ldots, k\}^n$ for every wire `w`. -/
def IsSPMultiKic {K : Type*} {n : ℕ} (k : ℕ) (C : SPCircuit K n) : Prop :=
  ∀ (w : Wire n C.size) (i : Fin n), spVarVec C.program w i ≤ k

/-- An unbounded fan-in $\Sigma\Pi$ circuit is syntactically multilinear if it is syntactically
multi-$1$-ic. -/
def IsSPMultilinear {K : Type*} {n : ℕ} (C : SPCircuit K n) : Prop :=
  IsSPMultiKic 1 C

/-- Disjoint-variables characterization of syntactic multilinearity for unbounded fan-in
$\Sigma\Pi$ circuits. -/
def HasDisjointProductVarsSP {K : Type*} {n : ℕ} (C : SPCircuit K n) : Prop :=
  ∀ (g : Fin C.size) (m : ℕ),
    (C.program.lines g).op = .mul m →
    Pairwise (Disjoint on fun a ↦ C.program.wireSupport ((C.program.lines g).wires a))

/-- Equivalence of disjoint-product multilinearity and syntactic multi-1-icity for $\Sigma\Pi$
circuits. -/
theorem isSPMultilinear_iff_hasDisjointProductVars {K : Type*} {n : ℕ} (C : SPCircuit K n) :
    IsSPMultilinear C ↔ HasDisjointProductVarsSP C := by
  constructor
  · intro hml g m hop
    have hle := fun i ↦ hml (.gate g) i
    revert hop
    rcases hl : C.program.lines g with ⟨op, wires⟩
    intro hop a b hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hia hib
    have hle' := hle i
    rw [spVarVec_gate, hl] at hle'
    cases hop
    have ha : 0 < spVarVec C.program (wires a) i :=
      (spVarVec_pos_iff_mem_wireSupport C.program _ i).mpr hia
    have hb : 0 < spVarVec C.program (wires b) i :=
      (spVarVec_pos_iff_mem_wireSupport C.program _ i).mpr hib
    simp only [varOpSP] at hle'
    have hsum : spVarVec C.program (wires a) i + spVarVec C.program (wires b) i ≤
        ∑ j : Fin m, spVarVec C.program (wires j) i := by
      have hpair : ({a, b} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have h2 := Finset.sum_le_sum_of_subset (f := fun j ↦ spVarVec C.program (wires j) i) hpair
      rwa [Finset.sum_pair hab] at h2
    have hle'' : ∑ j : Fin m, spVarVec C.program (wires j) i ≤ 1 := hle'
    omega
  · intro hdisj w
    refine C.program.wire_induction (P := fun w ↦ ∀ i, spVarVec C.program w i ≤ 1) ?_ ?_ w
    · intro j i
      simp only [spVarVec_input]
      split_ifs <;> omega
    · intro g ih i
      rw [spVarVec_gate]
      have hd_g := hdisj g
      revert ih hd_g
      rcases hl : C.program.lines g with ⟨op, wires⟩
      intro ih hd_g
      cases op with
      | const c => simp [varOpSP]
      | add m c =>
        simp only [varOpSP]
        exact Finset.sup_le fun j _ ↦ ih j i
      | mul m =>
        simp only [varOpSP]
        have hd := hd_g m rfl
        have hterm : ∀ j : Fin m, spVarVec C.program (wires j) i ≤ 1 := fun j ↦ ih j i
        have hcard : (Finset.univ.filter fun j : Fin m ↦
            0 < spVarVec C.program (wires j) i).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
          by_contra hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have ha' := (spVarVec_pos_iff_mem_wireSupport C.program (wires a) i).mp ha
          have hb' := (spVarVec_pos_iff_mem_wireSupport C.program (wires b) i).mp hb
          exact Finset.disjoint_left.mp (hd hab) ha' hb'
        calc
          ∑ j : Fin m, spVarVec C.program (wires j) i
              = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 0 < spVarVec C.program (wires j) i),
                  spVarVec C.program (wires j) i := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
                  Nat.le_zero] at hj
                exact hj
          _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin m ↦ 0 < spVarVec C.program (wires j) i),
                1 := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (Finset.univ.filter fun j : Fin m ↦ 0 < spVarVec C.program (wires j) i).card := by
                simp
          _ ≤ 1 := hcard

/-! ### Gate polynomials and right-heavy binary arithmetic circuits -/

/-- The formal polynomial `[u]` computed at wire `u` of a binary arithmetic program. -/
noncomputable def gatePoly {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) : MvPolynomial (Fin n) K :=
  p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X u

/-- Trace expansion of `gatePoly`. -/
theorem gatePoly_eq_trace {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) :
    gatePoly p u = p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X u := by rfl

/-- Gate polynomial at an input wire is `X i`. -/
@[simp] theorem gatePoly_input {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (i : Fin n) :
    gatePoly p (.input i) = X i := by
  rfl

/-- Gate polynomial at a constant gate is `C c`. -/
theorem gatePoly_const {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) {k : Fin g} {c : K}
    (h : lineGate (p.lines k) = .const c) :
    gatePoly p (.gate k) = C c := by
  rw [gatePoly, Program.trace_gate]
  rcases hl : p.lines k with ⟨op, wires⟩
  rw [hl] at h
  cases op with
  | const c' => cases h; rfl
  | add => cases h
  | mul => cases h

/-- Gate polynomial at an addition gate is the sum of its children's polynomials. -/
theorem gatePoly_add {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) {k : Fin g} {w₀ w₁ : Wire n g}
    (h : lineGate (p.lines k) = .add w₀ w₁) :
    gatePoly p (.gate k) = gatePoly p w₀ + gatePoly p w₁ := by
  rw [gatePoly, Program.trace_gate]
  rcases hl : p.lines k with ⟨op, wires⟩
  rw [hl] at h
  cases op with
  | const _ => cases h
  | mul => cases h
  | add => cases h; rfl

/-- Gate polynomial at a multiplication gate is the product of its children's polynomials. -/
theorem gatePoly_mul {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) {k : Fin g} {wL wR : Wire n g}
    (h : lineGate (p.lines k) = .mul wL wR) :
    gatePoly p (.gate k) = gatePoly p wL * gatePoly p wR := by
  rw [gatePoly, Program.trace_gate]
  rcases hl : p.lines k with ⟨op, wires⟩
  rw [hl] at h
  cases op with
  | const _ => cases h
  | add => cases h
  | mul => cases h; rfl

/-- A binary arithmetic program is *right-heavy* if at every multiplication gate `w = wL × wR`,
`varWeight (arithVarVec p wL) ≤ varWeight (arithVarVec p wR)`. -/
def IsRightHeavy {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g) : Prop :=
  ∀ (k : Fin g) (wL wR : Wire n g),
    lineGate (p.lines k) = .mul wL wR →
    varWeight (arithVarVec p wL) ≤ varWeight (arithVarVec p wR)

/-- Characterization of `IsRightHeavy`. -/
theorem isRightHeavy_iff {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g) :
    IsRightHeavy p ↔
      ∀ (k : Fin g) (wL wR : Wire n g),
        lineGate (p.lines k) = .mul wL wR →
        varWeight (arithVarVec p wL) ≤ varWeight (arithVarVec p wR) := by rfl

/-- Swap the children of a multiplication line if its left child has strictly larger `varWeight`
than its right child. -/
private def makeRightHeavyLine {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    (l : Line (arithSignature K) n g) : Line (arithSignature K) n g :=
  match l with
  | ⟨.mul, wires⟩ =>
    if varWeight (arithVarVec p (wires 0)) ≤ varWeight (arithVarVec p (wires 1)) then
      ⟨.mul, wires⟩
    else
      ⟨.mul, fun j ↦ wires (1 - j)⟩
  | other => other

/-- Make a binary arithmetic program right-heavy by swapping left/right children of multiplication
gates when needed, preserving gate count, edge count, `arithVarVec`, and computed polynomials. -/
def makeRightHeavy {K : Type*} {n : ℕ} :
    ∀ {g : ℕ}, Program (arithSignature K) n g → Program (arithSignature K) n g
  | _, .empty => .empty
  | _, .gate p line =>
    let p' := makeRightHeavy p
    p'.gate (makeRightHeavyLine p' line)

/-- `makeRightHeavy` preserves the edge count. -/
theorem edgeCountProgram_makeRightHeavy {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) :
    edgeCountProgram (makeRightHeavy p) = edgeCountProgram p := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [makeRightHeavy, edgeCountProgram_gate, ih]
    rcases line with ⟨op, wires⟩
    cases op with
    | const _ => rfl
    | add => rfl
    | mul =>
      dsimp only [makeRightHeavyLine]
      split_ifs <;> rfl

/-- `makeRightHeavy` preserves `arithVarVec` on every wire. -/
theorem arithVarVec_makeRightHeavy {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (w : Wire n g) :
    arithVarVec (makeRightHeavy p) w = arithVarVec p w := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    induction w using Wire.lastCases with
    | last =>
      change (makeRightHeavy p |>.gate (makeRightHeavyLine (makeRightHeavy p) line)).trace
          (varOpArith K n) _ (.gate (Fin.last _)) =
        (p.gate line).trace (varOpArith K n) _ (.gate (Fin.last _))
      rw [Program.trace_gate_last, Program.trace_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const c => rfl
      | add =>
        funext i
        simp only [makeRightHeavyLine, varOpArith]
        change max (arithVarVec (makeRightHeavy p) (wires 0) i)
            (arithVarVec (makeRightHeavy p) (wires 1) i) =
          max (arithVarVec p (wires 0) i) (arithVarVec p (wires 1) i)
        rw [ih, ih]
      | mul =>
        dsimp only [makeRightHeavyLine]
        by_cases hle : varWeight (arithVarVec (makeRightHeavy p) (wires 0)) ≤
            varWeight (arithVarVec (makeRightHeavy p) (wires 1))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
          funext i
          change arithVarVec (makeRightHeavy p) (wires 0) i +
              arithVarVec (makeRightHeavy p) (wires 1) i =
            arithVarVec p (wires 0) i + arithVarVec p (wires 1) i
          rw [ih, ih]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)]
          funext i
          change arithVarVec (makeRightHeavy p) (wires (1 - 0)) i +
              arithVarVec (makeRightHeavy p) (wires (1 - 1)) i =
            arithVarVec p (wires 0) i + arithVarVec p (wires 1) i
          simp only [sub_zero, sub_self, ih]
          exact Nat.add_comm _ _
    | castSucc w' =>
      change (makeRightHeavy p |>.gate _).trace (varOpArith K n) _ w'.castSucc =
        (p.gate line).trace (varOpArith K n) _ w'.castSucc
      rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      exact ih w'

/-- `makeRightHeavy` preserves the formal polynomial computed at every wire. -/
theorem gatePoly_makeRightHeavy {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (w : Wire n g) :
    gatePoly (makeRightHeavy p) w = gatePoly p w := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    induction w using Wire.lastCases with
    | last =>
      change (makeRightHeavy p |>.gate (makeRightHeavyLine (makeRightHeavy p) line)).trace
          (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X (.gate (Fin.last _)) =
        (p.gate line).trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X
          (.gate (Fin.last _))
      rw [Program.trace_gate_last, Program.trace_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const c => rfl
      | add =>
        simp only [makeRightHeavyLine, arithInterpretationWith_add]
        change gatePoly (makeRightHeavy p) (wires 0) + gatePoly (makeRightHeavy p) (wires 1) =
          gatePoly p (wires 0) + gatePoly p (wires 1)
        rw [ih, ih]
      | mul =>
        dsimp only [makeRightHeavyLine]
        by_cases hle : varWeight (arithVarVec (makeRightHeavy p) (wires 0)) ≤
            varWeight (arithVarVec (makeRightHeavy p) (wires 1))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
          change gatePoly (makeRightHeavy p) (wires 0) * gatePoly (makeRightHeavy p) (wires 1) =
            gatePoly p (wires 0) * gatePoly p (wires 1)
          rw [ih, ih]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)]
          change gatePoly (makeRightHeavy p) (wires (1 - 0)) *
              gatePoly (makeRightHeavy p) (wires (1 - 1)) =
            gatePoly p (wires 0) * gatePoly p (wires 1)
          simp only [sub_zero, sub_self, ih]
          exact mul_comm _ _
    | castSucc w' =>
      change (makeRightHeavy p |>.gate _).trace
          (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w'.castSucc =
        (p.gate line).trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w'.castSucc
      rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      exact ih w'

/-- `makeRightHeavy p` is right-heavy. -/
theorem isRightHeavy_makeRightHeavy {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) :
    IsRightHeavy (makeRightHeavy p) := by
  induction p with
  | empty => intro k; exact k.elim0
  | @gate g q line ih =>
    intro k wL wR hmul
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k hmul
    · intro hlast
      simp only [makeRightHeavy, Program.lines_gate_last] at hlast
      rcases line with ⟨op, wires⟩
      cases op with
      | const _ => cases hlast
      | add => cases hlast
      | mul =>
        dsimp only [makeRightHeavyLine] at hlast
        split_ifs at hlast with hle
        · cases hlast
          simpa [makeRightHeavy, arithVarVec, Program.trace_gate_castSucc] using hle
        · cases hlast
          have hge : varWeight (arithVarVec (makeRightHeavy q) (wires 1)) ≤
              varWeight (arithVarVec (makeRightHeavy q) (wires 0)) := by omega
          simpa [makeRightHeavy, arithVarVec, Program.trace_gate_castSucc] using hge
    · intro hcast
      simp only [makeRightHeavy, Program.lines_gate_castSucc] at hcast
      rcases hql : (makeRightHeavy q).lines k' with ⟨op, wires⟩
      rw [hql] at hcast
      cases op with
      | const _ => cases hcast
      | add => cases hcast
      | mul =>
        cases hcast
        have hle := ih k' (wires 0) (wires 1) (by rw [hql]; rfl)
        simpa [makeRightHeavy, arithVarVec, Program.trace_gate_castSucc] using hle

/-! ### Balanced circuits, $(\Sigma\Pi)^\Delta$, and $\Sigma\Pi(\Sigma\Pi)_t$ circuits -/

/-- A $\Sigma\Pi$ circuit is *balanced* if
every multiplication gate `g` has fan-in at most `5` and every child `h` of `g` satisfies
`2 * |\mathrm{Var}(h)| ≤ |\mathrm{Var}(g)|` (i.e., `|\mathrm{Var}(h)| ≤ |\mathrm{Var}(g)| / 2`). -/
def IsBalancedSP {K : Type*} {n : ℕ} (C : SPCircuit K n) : Prop :=
  ∀ (k : Fin C.size) (m : ℕ),
    (C.program.lines k).op = .mul m →
    m ≤ 5 ∧
      ∀ a, 2 * varWeight (spVarVec C.program ((C.program.lines k).wires a)) ≤
        varWeight (spVarVec C.program (.gate k))

/-- Characterization of `IsBalancedSP`. -/
theorem isBalancedSP_iff {K : Type*} {n : ℕ} (C : SPCircuit K n) :
    IsBalancedSP C ↔
      ∀ (k : Fin C.size) (m : ℕ),
        (C.program.lines k).op = .mul m →
        m ≤ 5 ∧
          ∀ a, 2 * varWeight (spVarVec C.program ((C.program.lines k).wires a)) ≤
            varWeight (spVarVec C.program (.gate k)) := by rfl

/-- All addition gates in a $\Sigma\Pi$ circuit have fan-in at most `B`. -/
def AddFanInAtMost {K : Type*} {n : ℕ} (B : ℕ) (C : SPCircuit K n) : Prop :=
  ∀ (k : Fin C.size) (m : ℕ) (c : Fin m → K),
    (C.program.lines k).op = .add m c → m ≤ B

/-- Characterization of `AddFanInAtMost`. -/
theorem addFanInAtMost_iff {K : Type*} {n : ℕ} (B : ℕ) (C : SPCircuit K n) :
    AddFanInAtMost B C ↔
      ∀ (k : Fin C.size) (m : ℕ) (c : Fin m → K),
        (C.program.lines k).op = .add m c → m ≤ B := by rfl

/-- A $(\Sigma\Pi)^\Delta$ circuit: an unbounded fan-in $\Sigma\Pi$ circuit of product-depth at
most `Δ` and depth at most `2 * Δ`. -/
def IsSigmaPiDelta {K : Type*} {n : ℕ} (Δ : ℕ) (C : SPCircuit K n) : Prop :=
  C.productDepth ≤ Δ ∧ C.depth ≤ 2 * Δ

/-- Characterization of `IsSigmaPiDelta`. -/
theorem isSigmaPiDelta_iff {K : Type*} {n : ℕ} (Δ : ℕ) (C : SPCircuit K n) :
    IsSigmaPiDelta Δ C ↔ C.productDepth ≤ Δ ∧ C.depth ≤ 2 * Δ := by rfl

/-- Characterization of `IsArithMultiKic`. -/
theorem isArithMultiKic_iff {K : Type*} {n : ℕ} (k : ℕ) (C : Circuit (arithSignature K) n 1) :
    IsArithMultiKic k C ↔ ∀ (w : Wire n C.size) (i : Fin n), arithVarVec C.program w i ≤ k := by
  rfl

/-- Characterization of `IsArithMultilinear`. -/
theorem isArithMultilinear_iff {K : Type*} {n : ℕ} (C : Circuit (arithSignature K) n 1) :
    IsArithMultilinear C ↔ IsArithMultiKic 1 C := by rfl

/-- Characterization of `HasDisjointProductVarsArith`. -/
theorem hasDisjointProductVarsArith_iff {K : Type*} {n : ℕ}
    (C : Circuit (arithSignature K) n 1) :
    HasDisjointProductVarsArith C ↔
      ∀ (g : Fin C.size) (wL wR : Wire n C.size),
        lineGate (C.program.lines g) = .mul wL wR →
        Disjoint (C.program.wireSupport wL) (C.program.wireSupport wR) := by rfl

/-- Characterization of `IsSPMultiKic`. -/
theorem isSPMultiKic_iff {K : Type*} {n : ℕ} (k : ℕ) (C : SPCircuit K n) :
    IsSPMultiKic k C ↔ ∀ (w : Wire n C.size) (i : Fin n), spVarVec C.program w i ≤ k := by rfl

/-- Characterization of `IsSPMultilinear`. -/
theorem isSPMultilinear_iff {K : Type*} {n : ℕ} (C : SPCircuit K n) :
    IsSPMultilinear C ↔ IsSPMultiKic 1 C := by rfl

/-- Characterization of `HasDisjointProductVarsSP`. -/
theorem hasDisjointProductVarsSP_iff {K : Type*} {n : ℕ} (C : SPCircuit K n) :
    HasDisjointProductVarsSP C ↔
      ∀ (g : Fin C.size) (m : ℕ),
        (C.program.lines g).op = .mul m →
        Pairwise (Disjoint on fun a ↦ C.program.wireSupport ((C.program.lines g).wires a)) := by
  rfl

/-- A $\Sigma\Pi(\Sigma\Pi)_t$ circuit with top fan-in `topFanIn`: a depth-4
($\Sigma\Pi\Sigma\Pi$, product-depth $\le 2$) circuit whose top gate is a sum gate of fan-in
`topFanIn` over product gates whose children are bottom sum gates with `|\mathrm{Var}| ≤ t`, and
whose
bottom sum-gate polynomials are all drawn from the set `S`. -/
structure IsSPSPBounded {K : Type*} [CommSemiring K] {n : ℕ} (t topFanIn : ℕ)
    (S : Set (MvPolynomial (Fin n) K)) (C : SPCircuit K n) : Prop where
  /-- Product-depth is at most `2` (a $\Sigma\Pi\Sigma\Pi$ circuit). -/
  productDepth_le : C.productDepth ≤ 2
  /-- Total depth is at most `4`. -/
  depth_le : C.depth ≤ 4
  /-- The circuit's output is a top sum gate of fan-in `topFanIn` over product gates of bottom
  sum gates of $|\mathrm{Var}| \le t$ computing polynomials in `S`. -/
  exists_top_layer :
    ∃ (topK : Fin C.size) (topC : Fin topFanIn → K),
      C.outputs 0 = .gate topK ∧
      (C.program.lines topK).op = .add topFanIn topC ∧
      ∀ i : Fin (sigmaPiSignature K |>.Arity (C.program.lines topK).op),
        ∃ (prodK : Fin C.size) (r : ℕ),
          (C.program.lines topK).wires i = .gate prodK ∧
          (C.program.lines prodK).op = .mul r ∧
          ∀ j : Fin (sigmaPiSignature K |>.Arity (C.program.lines prodK).op),
            ∃ (botK : Fin C.size) (bm : ℕ) (bc : Fin bm → K),
              (C.program.lines prodK).wires j = .gate botK ∧
              (C.program.lines botK).op = .add bm bc ∧
              varWeight (spVarVec C.program (.gate botK)) ≤ t ∧
              C.program.trace (sigmaPiInterpretationWith K MvPolynomial.C)
                MvPolynomial.X (.gate botK) ∈ S

/-! ### Flat topological program compiler -/

/-- A topologically ordered flat specification of a straight-line program over signature `σ`,
avoiding dependent wire-widening casts during multi-layer circuit constructions. -/
structure FlatProgram (σ : Signature) (n : ℕ) where
  /-- Number of gates in the program. -/
  size : ℕ
  /-- Operation symbol at each gate `k : Fin size`. -/
  op : Fin size → σ.Op
  /-- Input wires read by each gate `k : Fin size`. -/
  wires : (k : Fin size) → Fin (σ.Arity (op k)) → Wire n size
  /-- Topological acyclicity: every gate wire read by gate `k` has strictly smaller index. -/
  acyclic : ∀ (k : Fin size) (a : Fin (σ.Arity (op k))) (j : Fin size),
    wires k a = .gate j → j < k

/-- Narrow a wire referencing only gates `< m` into `Wire n m`. -/
private def narrowWire {n size m : ℕ} (w : Wire n size)
    (hw : ∀ j : Fin size, w = .gate j → j.val < m) : Wire n m :=
  match w with
  | .input i => .input i
  | .gate j => .gate ⟨j.val, hw j rfl⟩

/-- Prefix compilation of the first `m ≤ fp.size` gates of a `FlatProgram`. -/
private def flatProgramPrefix {σ : Signature} {n : ℕ} (fp : FlatProgram σ n) :
    ∀ (m : ℕ), m ≤ fp.size → Program σ n m
  | 0, _ => .empty
  | m + 1, hm =>
    let k : Fin fp.size := ⟨m, hm⟩
    let prev := flatProgramPrefix fp m (Nat.le_of_succ_le hm)
    let line : Line σ n m :=
      { op := fp.op k
        wires := fun a ↦ narrowWire (fp.wires k a) fun j hj ↦ fp.acyclic k a j hj }
    prev.gate line

/-- Compile a `FlatProgram σ n` into a genuine `Cslib.Circuits.Program σ n fp.size`. -/
def FlatProgram.toProgram {σ : Signature} {n : ℕ} (fp : FlatProgram σ n) :
    Program σ n fp.size :=
  flatProgramPrefix fp fp.size le_rfl

/-- Widening a narrowed wire by `castSucc` is narrowing to `m + 1`. -/
private theorem narrowWire_castSucc {n size m : ℕ} (w : Wire n size)
    (hw : ∀ j : Fin size, w = .gate j → j.val < m) :
    (narrowWire w hw).castSucc =
      narrowWire w (fun j hj ↦ Nat.lt_succ_of_lt (hw j hj)) := by
  cases w <;> rfl

/-- Narrowing a wire to its own size is the identity. -/
private theorem narrowWire_self {n size : ℕ} (w : Wire n size)
    (hw : ∀ j : Fin size, w = .gate j → j.val < size) :
    narrowWire w hw = w := by
  cases w <;> rfl

/-- Helper identifying every line of `flatProgramPrefix fp m hm`. -/
private theorem flatProgramPrefix_lines {σ : Signature} {n : ℕ} (fp : FlatProgram σ n)
    (m : ℕ) (hm : m ≤ fp.size) (k : Fin m) :
    (flatProgramPrefix fp m hm).lines k =
      ⟨fp.op ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩, fun a ↦
        narrowWire (fp.wires ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ a)
          fun j hj ↦ Nat.lt_trans (fp.acyclic _ a j hj) k.isLt⟩ := by
  induction m with
  | zero => exact k.elim0
  | succ m ih =>
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · change ((flatProgramPrefix fp m _).gate _).lines (Fin.last m) = _
      rw [Program.lines_gate_last]
      refine Line.ext rfl ?_
      funext a
      exact narrowWire_castSucc (fp.wires ⟨m, hm⟩ a) _
    · change ((flatProgramPrefix fp m _).gate _).lines k'.castSucc = _
      rw [Program.lines_gate_castSucc, ih (Nat.le_of_succ_le hm) k']
      refine Line.ext rfl ?_
      funext a
      exact narrowWire_castSucc (fp.wires ⟨k'.val, Nat.lt_of_lt_of_le k'.castSucc.isLt hm⟩ a) _

/-- Gate `k` of `fp.toProgram` equals `⟨fp.op k, fp.wires k⟩`. -/
theorem FlatProgram.lines_toProgram {σ : Signature} {n : ℕ} (fp : FlatProgram σ n)
    (k : Fin fp.size) :
    fp.toProgram.lines k = ⟨fp.op k, fp.wires k⟩ := by
  rw [FlatProgram.toProgram, flatProgramPrefix_lines]
  refine Line.ext rfl ?_
  funext a
  exact narrowWire_self (fp.wires k a) _

/-- Evaluation of `fp.toProgram` at gate `k` satisfies the gate equation of `fp`. -/
theorem FlatProgram.trace_toProgram_gate {σ : Signature} {n : ℕ} {U : Type*}
    (fp : FlatProgram σ n) (I : Interpretation σ U) (x : Fin n → U) (k : Fin fp.size) :
    fp.toProgram.trace I x (.gate k) =
      I (fp.op k) (fun a ↦ fp.toProgram.trace I x (fp.wires k a)) := by
  rw [Program.trace_gate, fp.lines_toProgram]

/-- Edge count of `fp.toProgram` is the sum of arities `σ.Arity (fp.op k)`. -/
@[simp] theorem FlatProgram.edgeCountProgram_toProgram {σ : Signature} {n : ℕ}
    (fp : FlatProgram σ n) :
    edgeCountProgram fp.toProgram = ∑ k : Fin fp.size, σ.Arity (fp.op k) := by
  simp [edgeCountProgram, fp.lines_toProgram]

/-- Weighted depth of gate `k` in `fp.toProgram`. -/
theorem FlatProgram.depthsWith_toProgram {σ : Signature} {n : ℕ} (fp : FlatProgram σ n)
    (cost : σ.Op → ℕ) (k : Fin fp.size) :
    fp.toProgram.depthsWith cost k =
      (Finset.univ.sup fun a ↦ fp.toProgram.wireDepthsWith cost (fp.wires k a)) +
        cost (fp.op k) := by
  rw [Program.depthsWith_eq_depthWith_lines, fp.lines_toProgram, Line.depthWith_eq_sup]

end CslibFrontier.Circuits.Arithmetic.Multilinear
