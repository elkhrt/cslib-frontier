module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Multilinear.ProofTree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.TakeDrop

/-!
# Balanced $\Sigma\Pi$ Program Builder and Constant-1 Padding Gadgets

Provides an append-only balanced $\Sigma\Pi$ circuit builder and balanced constant-1 padding
gadgets realizing arbitrary nonzero syntactic degree vectors over any commutative ring.

## Main definitions

* `CslibFrontier.Circuits.Arithmetic.Multilinear.spPoly`: formal polynomial computed at a wire of
  an `SPCircuit`.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.liftWire`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.ProgExtends`: monotonic program extension
  preserving all wire traces.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.BalancedState`: append-only balanced $\Sigma\Pi$
  builder maintaining `IsBalancedSP`, coordinatewise `spVarVec ≤ V`, and `AddFanInAtMost B`.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.buildSmallPad`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.buildZeroPad`: balanced constant-1 padding
  gadgets realizing any nonzero degree vector $\vec{\delta} \in \mathbb{N}^n$.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic.Multilinear

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Formal polynomials at wires of $\Sigma\Pi$ programs -/

/-- The formal polynomial computed at wire `w` of an unbounded fan-in $\Sigma\Pi$ program. -/
noncomputable def spPoly {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (w : Wire n g) : MvPolynomial (Fin n) K :=
  p.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X w

/-- `spPoly` at an input wire is `X i`. -/
@[simp] theorem spPoly_input {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (i : Fin n) :
    spPoly p (.input i) = X i := by rfl

/-- `spPoly` at a gate wire equals `sigmaPiInterpretationWith` applied to its children. -/
theorem spPoly_gate {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (k : Fin g) :
    spPoly p (.gate k) =
      sigmaPiInterpretationWith K MvPolynomial.C (p.lines k).op
        (fun a ↦ spPoly p ((p.lines k).wires a)) :=
  p.trace_gate (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X k

/-- Appending a gate preserves `spPoly` on earlier wires. -/
@[simp] theorem spPoly_gate_castSucc {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (line : Line (sigmaPiSignature K) n g)
    (w : Wire n g) :
    spPoly (p.gate line) w.castSucc = spPoly p w :=
  p.trace_gate_castSucc line (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X w

/-- `spPoly` of the newly appended last gate. -/
@[simp] theorem spPoly_gate_last {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (line : Line (sigmaPiSignature K) n g) :
    spPoly (p.gate line) (.gate (Fin.last g)) =
      sigmaPiInterpretationWith K MvPolynomial.C line.op
        (fun a ↦ spPoly p (line.wires a)) :=
  p.trace_gate_last line (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X

/-- `SPCircuit.polynomial` agrees with `spPoly` at output `0`. -/
theorem spCircuit_polynomial_eq_spPoly {K : Type*} [CommSemiring K] {n : ℕ}
    (C : SPCircuit K n) : C.polynomial = spPoly C.program (C.outputs 0) := by rfl

/-- `Circuit.polynomial` agrees with `gatePoly` at output `0`. -/
theorem arithCircuit_polynomial_eq_gatePoly {K : Type*} [CommSemiring K] {n : ℕ}
    (C : Circuit (arithSignature K) n 1) :
    C.polynomial 0 = gatePoly C.program (C.outputs 0) := by
  rw [gatePoly_eq_trace]
  rfl

/-! ### Wire lifting and monotonic program extensions -/

/-- Lift a wire from a program of size `g` into a larger program of size `g' ≥ g`. -/
def liftWire {n g g' : ℕ} (h : g ≤ g') : Wire n g → Wire n g'
  | .input i => .input i
  | .gate k => .gate ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩

/-- Lifting an input wire leaves it unchanged. -/
@[simp] theorem liftWire_input {n g g' : ℕ} (h : g ≤ g') (i : Fin n) :
    liftWire h (.input i) = .input i := by rfl

/-- Lifting a gate wire widens its index. -/
@[simp] theorem liftWire_gate {n g g' : ℕ} (h : g ≤ g') (k : Fin g) :
    liftWire h (Wire.gate k : Wire n g) = Wire.gate ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩ := by rfl

/-- Lifting with `le_rfl` is the identity. -/
@[simp] theorem liftWire_refl {n g : ℕ} (w : Wire n g) : liftWire le_rfl w = w := by
  cases w <;> rfl

/-- Composing two wire lifts equals a single lift. -/
@[simp] theorem liftWire_trans {n g₁ g₂ g₃ : ℕ} (h₁ : g₁ ≤ g₂) (h₂ : g₂ ≤ g₃) (w : Wire n g₁) :
    liftWire h₂ (liftWire h₁ w) = liftWire (le_trans h₁ h₂) w := by
  cases w <;> rfl

/-- Lifting by one step equals `Wire.castSucc`. -/
@[simp] theorem liftWire_succ {n g : ℕ} (w : Wire n g) :
    liftWire (Nat.le_succ g) w = w.castSucc := by
  cases w <;> rfl

/-- Program `p'` monotonically extends `p` if every gate line of `p` appears identically as a
prefix gate line of `p'`. -/
structure ProgExtends {σ : Signature} {n g g' : ℕ}
    (p : Program σ n g) (p' : Program σ n g') : Prop where
  /-- Size monotonicity. -/
  le : g ≤ g'
  /-- Prefix lines agree up to `liftWire`. -/
  lines_eq : ∀ k : Fin g,
    p'.lines ⟨k.val, Nat.lt_of_lt_of_le k.isLt le⟩ =
      { op := (p.lines k).op
        wires := fun a ↦ liftWire le ((p.lines k).wires a) }

/-- Reflexivity of `ProgExtends`. -/
theorem ProgExtends.refl {σ : Signature} {n g : ℕ} (p : Program σ n g) : ProgExtends p p where
  le := le_rfl
  lines_eq k := by
    refine Line.ext rfl ?_
    funext a
    exact (liftWire_refl _).symm

/-- Transitivity of `ProgExtends`. -/
theorem ProgExtends.trans {σ : Signature} {n g₁ g₂ g₃ : ℕ}
    {p₁ : Program σ n g₁} {p₂ : Program σ n g₂} {p₃ : Program σ n g₃}
    (h₁ : ProgExtends p₁ p₂) (h₂ : ProgExtends p₂ p₃) : ProgExtends p₁ p₃ where
  le := le_trans h₁.le h₂.le
  lines_eq k := by
    let k₂ : Fin g₂ := ⟨k.val, Nat.lt_of_lt_of_le k.isLt h₁.le⟩
    have h2 := h₂.lines_eq k₂
    have h1 := h₁.lines_eq k
    rw [h2]
    cases hline : p₂.lines k₂ with
    | mk op₂ wires₂ =>
      rw [hline] at h1
      cases h1
      refine Line.ext rfl ?_
      funext a
      exact liftWire_trans h₁.le h₂.le _

/-- Appending a single line produces a `ProgExtends` extension. -/
theorem ProgExtends.gate {σ : Signature} {n g : ℕ} (p : Program σ n g) (line : Line σ n g) :
    ProgExtends p (p.gate line) where
  le := Nat.le_succ g
  lines_eq k := by
    change (p.gate line).lines k.castSucc = _
    rw [Program.lines_gate_castSucc]
    refine Line.ext rfl ?_
    funext a
    exact (liftWire_succ _).symm

/-- Any program trace is preserved along `ProgExtends`. -/
theorem ProgExtends.trace_liftWire {σ : Signature} {n g g' : ℕ} {U : Type*}
    {p : Program σ n g} {p' : Program σ n g'} (ext : ProgExtends p p')
    (I : Interpretation σ U) (x : Fin n → U) (w : Wire n g) :
    p'.trace I x (liftWire ext.le w) = p.trace I x w := by
  suffices h : ∀ (m : ℕ) (w : Wire n g), w.toNat = m →
      p'.trace I x (liftWire ext.le w) = p.trace I x w from h w.toNat w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hw
    cases w with
    | input i => rfl
    | gate k =>
      rw [liftWire_gate, Program.trace_gate, Program.trace_gate, ext.lines_eq k]
      congr 1
      funext a
      have hlt := wire_toNat_lt_gate p k a
      exact ih ((p.lines k).wires a).toNat (hw ▸ hlt) ((p.lines k).wires a) rfl

/-- `spPoly` is preserved along `ProgExtends`. -/
theorem ProgExtends.spPoly_liftWire {K : Type*} [CommSemiring K] {n g g' : ℕ}
    {p : Program (sigmaPiSignature K) n g} {p' : Program (sigmaPiSignature K) n g'}
    (ext : ProgExtends p p') (w : Wire n g) :
    spPoly p' (liftWire ext.le w) = spPoly p w :=
  ext.trace_liftWire (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X w

/-- `spVarVec` is preserved along `ProgExtends`. -/
theorem ProgExtends.spVarVec_liftWire {K : Type*} {n g g' : ℕ}
    {p : Program (sigmaPiSignature K) n g} {p' : Program (sigmaPiSignature K) n g'}
    (ext : ProgExtends p p') (w : Wire n g) :
    spVarVec p' (liftWire ext.le w) = spVarVec p w := by
  rw [spVarVec_eq_trace, spVarVec_eq_trace]
  exact ext.trace_liftWire (varOpSP K n) _ w

/-! ### Size-indexed append-only balanced $\Sigma\Pi$ program builder -/

/-- State of a size-indexed append-only balanced $\Sigma\Pi$ program builder whose gates satisfy
`IsBalancedSP`, coordinatewise `spVarVec ≤ V`, and addition fan-in `≤ B`. -/
structure BalancedState (K : Type*) (n : ℕ) (V : Fin n → ℕ) (B : ℕ) (g : ℕ) where
  /-- Underlying $\Sigma\Pi$ straight-line program of size `g`. -/
  prog : Program (sigmaPiSignature K) n g
  /-- Every multiplication gate has fan-in at most `5` and balanced children. -/
  balanced : ∀ (k : Fin g) (m : ℕ), (prog.lines k).op = .mul m →
    m ≤ 5 ∧ ∀ a, 2 * varWeight (spVarVec prog ((prog.lines k).wires a)) ≤
      varWeight (spVarVec prog (.gate k))
  /-- Every gate wire has syntactic `spVarVec` coordinatewise at most `V`. -/
  varLe : ∀ (k : Fin g), spVarVec prog (.gate k) ≤ V
  /-- Every addition gate has fan-in at most `B`. -/
  addFanInLe : ∀ (k : Fin g) (m : ℕ) (c : Fin m → K),
    (prog.lines k).op = .add m c → m ≤ B

/-- Empty initial `BalancedState` of size `0`. -/
def BalancedState.empty (K : Type*) (n : ℕ) (V : Fin n → ℕ) (B : ℕ) :
    BalancedState K n V B 0 where
  prog := .empty
  balanced k := k.elim0
  varLe k := k.elim0
  addFanInLe k := k.elim0

/-- Convert a `BalancedState` with an output wire into a genuine `SPCircuit`. -/
def BalancedState.toSPCircuit {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (out : Wire n g) : SPCircuit K n where
  size := g
  program := st.prog
  outputs := fun _ ↦ out

/-- Size of `st.toSPCircuit out` equals `g`. -/
@[simp] theorem BalancedState.size_toSPCircuit {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (out : Wire n g) :
    (st.toSPCircuit out).size = g := by rfl

/-- Polynomial computed by `st.toSPCircuit out` equals `spPoly st.prog out`. -/
@[simp] theorem BalancedState.polynomial_toSPCircuit {K : Type*} [CommSemiring K] {n g : ℕ}
    {V : Fin n → ℕ} {B : ℕ} (st : BalancedState K n V B g) (out : Wire n g) :
    (st.toSPCircuit out).polynomial = spPoly st.prog out := by rfl

/-- Edge count of `st.toSPCircuit out` equals `edgeCountProgram st.prog`. -/
theorem BalancedState.edgeCount_toSPCircuit {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (out : Wire n g) :
    edgeCount (st.toSPCircuit out) = edgeCountProgram st.prog := by
  rw [edgeCount_eq]
  rfl

/-- The circuit extracted from a `BalancedState` is balanced. -/
theorem BalancedState.isBalancedSP_toSPCircuit {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (out : Wire n g) :
    IsBalancedSP (st.toSPCircuit out) :=
  (isBalancedSP_iff _).mpr st.balanced

/-- The circuit extracted from a `BalancedState` has addition fan-in at most `B`. -/
theorem BalancedState.addFanInAtMost_toSPCircuit {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (out : Wire n g) :
    AddFanInAtMost B (st.toSPCircuit out) :=
  (addFanInAtMost_iff B _).mpr st.addFanInLe

/-- Every gate wire of `st.toSPCircuit out` has `spVarVec ≤ V`. -/
theorem BalancedState.varLe_toSPCircuit {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (out : Wire n g) (k : Fin (st.toSPCircuit out).size) :
    spVarVec (st.toSPCircuit out).program (.gate k) ≤ V :=
  st.varLe k

/-- Helper: appending a gate line preserves `balanced` on earlier gates. -/
private theorem balanced_castSucc {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (line : Line (sigmaPiSignature K) n g)
    (k : Fin g) (m : ℕ) (hop : ((st.prog.gate line).lines k.castSucc).op = .mul m) :
    m ≤ 5 ∧ ∀ a, 2 * varWeight (spVarVec (st.prog.gate line)
        (((st.prog.gate line).lines k.castSucc).wires a)) ≤
      varWeight (spVarVec (st.prog.gate line) (.gate k.castSucc)) := by
  have hcast := Program.lines_gate_castSucc st.prog line k
  have hbal0 := st.balanced k m
  revert hop
  cases h1 : (st.prog.gate line).lines k.castSucc with
  | mk op₁ w₁ =>
    cases h2 : st.prog.lines k with
    | mk op₂ w₂ =>
      rw [h1, h2] at hcast
      cases hcast
      intro hop
      rw [h2] at hbal0
      obtain ⟨hm, hbal⟩ := hbal0 hop
      refine ⟨hm, fun a ↦ ?_⟩
      change 2 * varWeight (spVarVec (st.prog.gate line) (w₂ a).castSucc) ≤
        varWeight (spVarVec (st.prog.gate line) (Wire.gate k).castSucc)
      rw [spVarVec_gate_castSucc, spVarVec_gate_castSucc]
      exact hbal a

/-- Append a constant gate `.const c` to a `BalancedState`. -/
def BalancedState.pushConst {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (c : K) : BalancedState K n V B (g + 1) where
  prog := st.prog.gate ⟨.const c, Fin.elim0⟩
  balanced k m hop := by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k hop
    · intro hlast
      rw [Program.lines_gate_last] at hlast
      cases hlast
    · exact balanced_castSucc st _ k' m
  varLe k := by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · rw [spVarVec_gate_last, varOpSP_const]
      intro i
      exact Nat.zero_le _
    · have hgate : (Wire.gate k'.castSucc : Wire n (g + 1)) = (Wire.gate k').castSucc := rfl
      rw [hgate, spVarVec_gate_castSucc]
      exact st.varLe k'
  addFanInLe k m c' hop := by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k hop
    · intro hlast
      rw [Program.lines_gate_last] at hlast
      cases hlast
    · intro hcast
      rw [Program.lines_gate_castSucc] at hcast
      exact st.addFanInLe k' m c' hcast

/-- `pushConst` extends the program. -/
theorem BalancedState.pushConst_extends {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (c : K) :
    ProgExtends st.prog (st.pushConst c).prog :=
  ProgExtends.gate st.prog _

/-- `pushConst` adds zero edges. -/
@[simp] theorem BalancedState.edgeCount_pushConst {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (c : K) :
    edgeCountProgram (st.pushConst c).prog = edgeCountProgram st.prog := by
  simp [pushConst]

/-- `spPoly` of the gate appended by `pushConst`. -/
@[simp] theorem BalancedState.spPoly_pushConst_last {K : Type*} [CommSemiring K] {n g : ℕ}
    {V : Fin n → ℕ} {B : ℕ} (st : BalancedState K n V B g) (c : K) :
    spPoly (st.pushConst c).prog (.gate (Fin.last g)) = C c := by
  simp [pushConst]

/-- `spVarVec` of the gate appended by `pushConst` is `0`. -/
@[simp] theorem BalancedState.spVarVec_pushConst_last {K : Type*} {n g : ℕ}
    {V : Fin n → ℕ} {B : ℕ} (st : BalancedState K n V B g) (c : K) :
    spVarVec (st.pushConst c).prog (.gate (Fin.last g)) = 0 := by
  rw [pushConst, spVarVec_gate_last, varOpSP_const]

/-- Append an addition gate `.add m c` to a `BalancedState`. -/
def BalancedState.pushAdd {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (m : ℕ) (hm : m ≤ B) (c : Fin m → K)
    (ws : Fin m → Wire n g) (hv : ∀ j, spVarVec st.prog (ws j) ≤ V) :
    BalancedState K n V B (g + 1) where
  prog := st.prog.gate ⟨.add m c, ws⟩
  balanced k r hop := by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k hop
    · intro hlast
      rw [Program.lines_gate_last] at hlast
      cases hlast
    · exact balanced_castSucc st _ k' r
  varLe k := by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · rw [spVarVec_gate_last]
      intro i
      rw [varOpSP_add]
      exact Finset.sup_le fun j _ ↦ hv j i
    · have hgate : (Wire.gate k'.castSucc : Wire n (g + 1)) = (Wire.gate k').castSucc := rfl
      rw [hgate, spVarVec_gate_castSucc]
      exact st.varLe k'
  addFanInLe k r c' hop := by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k hop
    · intro hlast
      rw [Program.lines_gate_last] at hlast
      cases hlast
      exact hm
    · intro hcast
      rw [Program.lines_gate_castSucc] at hcast
      exact st.addFanInLe k' r c' hcast

/-- `pushAdd` extends the program. -/
theorem BalancedState.pushAdd_extends {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (m : ℕ) (hm : m ≤ B) (c : Fin m → K)
    (ws : Fin m → Wire n g) (hv : ∀ j, spVarVec st.prog (ws j) ≤ V) :
    ProgExtends st.prog (st.pushAdd m hm c ws hv).prog :=
  ProgExtends.gate st.prog _

/-- `pushAdd` adds `m` edges. -/
@[simp] theorem BalancedState.edgeCount_pushAdd {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (m : ℕ) (hm : m ≤ B) (c : Fin m → K)
    (ws : Fin m → Wire n g) (hv : ∀ j, spVarVec st.prog (ws j) ≤ V) :
    edgeCountProgram (st.pushAdd m hm c ws hv).prog = edgeCountProgram st.prog + m := by
  simp [pushAdd]

/-- `spPoly` of the gate appended by `pushAdd`. -/
@[simp] theorem BalancedState.spPoly_pushAdd_last {K : Type*} [CommSemiring K] {n g : ℕ}
    {V : Fin n → ℕ} {B : ℕ} (st : BalancedState K n V B g) (m : ℕ) (hm : m ≤ B) (c : Fin m → K)
    (ws : Fin m → Wire n g) (hv : ∀ j, spVarVec st.prog (ws j) ≤ V) :
    spPoly (st.pushAdd m hm c ws hv).prog (.gate (Fin.last g)) =
      ∑ j : Fin m, C (c j) * spPoly st.prog (ws j) := by
  simp [pushAdd]

/-- `spVarVec` of the gate appended by `pushAdd`. -/
theorem BalancedState.spVarVec_pushAdd_last {K : Type*} {n g : ℕ}
    {V : Fin n → ℕ} {B : ℕ} (st : BalancedState K n V B g) (m : ℕ) (hm : m ≤ B) (c : Fin m → K)
    (ws : Fin m → Wire n g) (hv : ∀ j, spVarVec st.prog (ws j) ≤ V) :
    spVarVec (st.pushAdd m hm c ws hv).prog (.gate (Fin.last g)) =
      fun i ↦ Finset.univ.sup fun j : Fin m ↦ spVarVec st.prog (ws j) i := by
  funext i
  rw [pushAdd, spVarVec_gate_last, varOpSP_add]

/-- Sum of `varWeight` of a finite family of vectors equals `varWeight` of their coordinatewise
sum. -/
theorem varWeight_sum {n m : ℕ} (f : Fin m → Fin n → ℕ) :
    varWeight (fun i ↦ ∑ j : Fin m, f j i) = ∑ j : Fin m, varWeight (f j) := by
  simp only [varWeight_eq_sum]
  exact Finset.sum_comm

/-- Append a balanced multiplication gate `.mul m` (`m ≤ 5`) to a `BalancedState`. -/
def BalancedState.pushMul {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (m : ℕ) (hm : m ≤ 5) (ws : Fin m → Wire n g)
    (hv : (fun i ↦ ∑ j : Fin m, spVarVec st.prog (ws j) i) ≤ V)
    (hbal : ∀ a : Fin m, 2 * varWeight (spVarVec st.prog (ws a)) ≤
      ∑ j : Fin m, varWeight (spVarVec st.prog (ws j))) :
    BalancedState K n V B (g + 1) where
  prog := st.prog.gate ⟨.mul m, ws⟩
  balanced k r hop := by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k hop
    · intro hlast
      have hline := Program.lines_gate_last st.prog ⟨.mul m, ws⟩
      revert hlast
      cases h1 : (st.prog.gate ⟨.mul m, ws⟩).lines (Fin.last g) with
      | mk op₁ w₁ =>
        rw [h1] at hline
        cases hline
        intro hlast
        have hmr : m = r := SigmaPiOp.mul.inj hlast
        subst hmr
        refine ⟨hm, fun a ↦ ?_⟩
        change 2 * varWeight (spVarVec (st.prog.gate ⟨.mul m, ws⟩) (ws a).castSucc) ≤
          varWeight (spVarVec (st.prog.gate ⟨.mul m, ws⟩) (.gate (Fin.last g)))
        rw [spVarVec_gate_castSucc, spVarVec_gate_last]
        have hsum : varOpSP K n (SigmaPiOp.mul m) (fun j ↦ spVarVec st.prog (ws j)) =
            fun i ↦ ∑ j : Fin m, spVarVec st.prog (ws j) i := funext fun i ↦ varOpSP_mul _ i
        rw [hsum, varWeight_sum]
        exact hbal a
    · exact balanced_castSucc st _ k' r
  varLe k := by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · rw [spVarVec_gate_last]
      intro i
      rw [varOpSP_mul]
      exact hv i
    · have hgate : (Wire.gate k'.castSucc : Wire n (g + 1)) = (Wire.gate k').castSucc := rfl
      rw [hgate, spVarVec_gate_castSucc]
      exact st.varLe k'
  addFanInLe k r c' hop := by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k hop
    · intro hlast
      rw [Program.lines_gate_last] at hlast
      cases hlast
    · intro hcast
      rw [Program.lines_gate_castSucc] at hcast
      exact st.addFanInLe k' r c' hcast

/-- `pushMul` extends the program. -/
theorem BalancedState.pushMul_extends {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (m : ℕ) (hm : m ≤ 5) (ws : Fin m → Wire n g)
    (hv : (fun i ↦ ∑ j : Fin m, spVarVec st.prog (ws j) i) ≤ V)
    (hbal : ∀ a : Fin m, 2 * varWeight (spVarVec st.prog (ws a)) ≤
      ∑ j : Fin m, varWeight (spVarVec st.prog (ws j))) :
    ProgExtends st.prog (st.pushMul m hm ws hv hbal).prog :=
  ProgExtends.gate st.prog _

/-- `pushMul` adds `m` edges. -/
@[simp] theorem BalancedState.edgeCount_pushMul {K : Type*} {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (m : ℕ) (hm : m ≤ 5) (ws : Fin m → Wire n g)
    (hv : (fun i ↦ ∑ j : Fin m, spVarVec st.prog (ws j) i) ≤ V)
    (hbal : ∀ a : Fin m, 2 * varWeight (spVarVec st.prog (ws a)) ≤
      ∑ j : Fin m, varWeight (spVarVec st.prog (ws j))) :
    edgeCountProgram (st.pushMul m hm ws hv hbal).prog = edgeCountProgram st.prog + m := by
  simp [pushMul]

/-- `spPoly` of the gate appended by `pushMul`. -/
@[simp] theorem BalancedState.spPoly_pushMul_last {K : Type*} [CommSemiring K] {n g : ℕ}
    {V : Fin n → ℕ} {B : ℕ} (st : BalancedState K n V B g) (m : ℕ) (hm : m ≤ 5)
    (ws : Fin m → Wire n g)
    (hv : (fun i ↦ ∑ j : Fin m, spVarVec st.prog (ws j) i) ≤ V)
    (hbal : ∀ a : Fin m, 2 * varWeight (spVarVec st.prog (ws a)) ≤
      ∑ j : Fin m, varWeight (spVarVec st.prog (ws j))) :
    spPoly (st.pushMul m hm ws hv hbal).prog (.gate (Fin.last g)) =
      ∏ j : Fin m, spPoly st.prog (ws j) := by
  simp [pushMul]

/-- `spVarVec` of the gate appended by `pushMul`. -/
theorem BalancedState.spVarVec_pushMul_last {K : Type*} {n g : ℕ}
    {V : Fin n → ℕ} {B : ℕ} (st : BalancedState K n V B g) (m : ℕ) (hm : m ≤ 5)
    (ws : Fin m → Wire n g)
    (hv : (fun i ↦ ∑ j : Fin m, spVarVec st.prog (ws j) i) ≤ V)
    (hbal : ∀ a : Fin m, 2 * varWeight (spVarVec st.prog (ws a)) ≤
      ∑ j : Fin m, varWeight (spVarVec st.prog (ws j))) :
    spVarVec (st.pushMul m hm ws hv hbal).prog (.gate (Fin.last g)) =
      fun i ↦ ∑ j : Fin m, spVarVec st.prog (ws j) i := by
  funext i
  rw [pushMul, spVarVec_gate_last, varOpSP_mul]

/-! ### Degree-vector sub-vector selection and constant-1 padding gadgets -/

/-- Given `Δ : Fin n → ℕ` and `d ≤ varWeight Δ`, there exists a coordinatewise sub-vector
`δ ≤ Δ` with `varWeight δ = d`. -/
theorem exists_subvec_of_weight_le {n : ℕ} (Δ : Fin n → ℕ) {d : ℕ} (hd : d ≤ varWeight Δ) :
    ∃ δ : Fin n → ℕ, δ ≤ Δ ∧ varWeight δ = d := by
  induction n generalizing d with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩
    simp only [varWeight_eq_sum, Finset.univ_eq_empty, Finset.sum_empty] at hd ⊢
    omega
  | succ n ih =>
    have hsplit : varWeight Δ = Δ 0 + varWeight (fun i : Fin n ↦ Δ i.succ) := by
      simp only [varWeight_eq_sum, Fin.sum_univ_succ]
    let d₀ : ℕ := min d (Δ 0)
    have hrem : d - d₀ ≤ varWeight (fun i : Fin n ↦ Δ i.succ) := by omega
    obtain ⟨δ', hle', hwt'⟩ := ih (fun i : Fin n ↦ Δ i.succ) hrem
    refine ⟨Fin.cons d₀ δ', fun i ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact Nat.min_le_right d (Δ 0)
      · exact hle' j
    · simp only [varWeight_eq_sum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [← varWeight_eq_sum]
      omega

/-- Coordinatewise multiplicity vector of a list of variable indices. -/
def listVec {n : ℕ} (L : List (Fin n)) : Fin n → ℕ :=
  fun i ↦ L.count i

/-- `listVec` of the empty list is `0`. -/
@[simp] theorem listVec_nil {n : ℕ} : listVec ([] : List (Fin n)) = 0 := by
  funext i; simp [listVec]

/-- `listVec` of a singleton list `[a]` is the basis vector at `a`. -/
@[simp] theorem listVec_singleton {n : ℕ} (a : Fin n) :
    listVec [a] = fun j ↦ if a = j then 1 else 0 := by
  funext j
  simp only [listVec, List.count_singleton, beq_iff_eq]

/-- `listVec` is additive under list concatenation. -/
@[simp] theorem listVec_append {n : ℕ} (L₁ L₂ : List (Fin n)) :
    listVec (L₁ ++ L₂) = listVec L₁ + listVec L₂ := by
  funext i
  simp [listVec, List.count_append]

/-- The `varWeight` of `listVec L` equals `L.length`. -/
@[simp] theorem varWeight_listVec {n : ℕ} (L : List (Fin n)) :
    varWeight (listVec L) = L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hcons : a :: L = [a] ++ L := rfl
    rw [hcons, listVec_append, varWeight_add, listVec_singleton, varWeight_single, ih]
    simp [Nat.add_comm]

/-- Convert a degree vector `δ` supported on `S` into a list of variable indices whose `listVec`
equals `δ`. -/
noncomputable def vecToList {n : ℕ} (S : Finset (Fin n)) (δ : Fin n → ℕ) : List (Fin n) :=
  S.toList.flatMap fun i ↦ List.replicate (δ i) i

/-- Every element of `vecToList S δ` belongs to `S`. -/
theorem mem_vecToList {n : ℕ} {S : Finset (Fin n)} {δ : Fin n → ℕ} {i : Fin n}
    (hi : i ∈ vecToList S δ) : i ∈ S := by
  simp only [vecToList, List.mem_flatMap, Finset.mem_toList, List.mem_replicate] at hi
  rcases hi with ⟨j, hj, _, rfl⟩
  exact hj

/-- `listVec (vecToList S δ) = δ` whenever `δ` vanishes outside `S`. -/
theorem listVec_vecToList {n : ℕ} {S : Finset (Fin n)} {δ : Fin n → ℕ}
    (hsupp : ∀ i, 0 < δ i → i ∈ S) :
    listVec (vecToList S δ) = δ := by
  funext i
  rw [listVec, vecToList, List.count_flatMap]
  have hcnt : ∀ j : Fin n, List.count i (List.replicate (δ j) j) = if j = i then δ j else 0 := by
    intro j
    rw [List.count_replicate]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hmap : S.toList.map (List.count i ∘ fun j ↦ List.replicate (δ j) j) =
      S.toList.map fun j ↦ if j = i then δ j else 0 :=
    List.map_congr_left fun j _ ↦ hcnt j
  have hsum : (S.toList.map fun j ↦ if j = i then δ j else 0).sum =
      ∑ j ∈ S, if j = i then δ j else 0 := by
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList S, Multiset.map_coe, Multiset.sum_coe]
  rw [hmap, hsum]
  by_cases hi : i ∈ S
  · simp [Finset.sum_ite_eq', hi]
  · simp only [Finset.sum_ite_eq', hi, ↓reduceIte]
    by_contra hne
    exact hi (hsupp i (Nat.pos_of_ne_zero (Ne.symm hne)))

/-- Return bundle of a balanced constant-1 padding gadget construction. -/
structure PadResult {K : Type*} [CommSemiring K] {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (st : BalancedState K n V B g) (δ : Fin n → ℕ) (maxGates maxEdges : ℕ) where
  /-- Resulting gate count. -/
  size' : ℕ
  /-- Resulting extended balanced state. -/
  st' : BalancedState K n V B size'
  /-- Program extension proof. -/
  ext : ProgExtends st.prog st'.prog
  /-- Output wire of the padding gadget. -/
  wire : Wire n size'
  /-- The gadget computes the constant polynomial `1`. -/
  poly_eq : spPoly st'.prog wire = 1
  /-- The gadget has exact syntactic variable-degree vector `δ`. -/
  var_eq : spVarVec st'.prog wire = δ
  /-- Gate count increase bound. -/
  size_le : size' ≤ g + maxGates
  /-- Edge count increase bound. -/
  edge_le : edgeCountProgram st'.prog ≤ edgeCountProgram st.prog + maxEdges

/-- Structural-recursion helper for `buildSmallPad` using `fuel ≥ L.length`. -/
private noncomputable def buildSmallPadAux {K : Type*} [CommSemiring K] {n : ℕ} {V : Fin n → ℕ}
    {B : ℕ} (S : Finset (Fin n)) :
    (fuel : ℕ) → {g : ℕ} → (st : BalancedState K n V B g) →
    (unitPad : Fin n → Wire n g) →
    (∀ i ∈ S, spPoly st.prog (unitPad i) = 1 ∧
      spVarVec st.prog (unitPad i) = fun j ↦ if i = j then 1 else 0) →
    (L : List (Fin n)) → L.length ≤ fuel → L ≠ [] → (∀ i ∈ L, i ∈ S) → listVec L ≤ V →
    PadResult st (listVec L) (L.length - 1) (3 * (L.length - 1))
  | 0, _, _, _, _, L, hfuel, hLne, _, _ =>
    False.elim (hLne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfuel)))
  | fuel + 1, g, st, unitPad, hunit, L, hfuel, hLne, hLsupp, hLle => by
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · exact False.elim (hLne rfl)
    · exact
        { size' := g
          st' := st
          ext := ProgExtends.refl st.prog
          wire := unitPad a
          poly_eq := (hunit a (hLsupp a (by simp))).1
          var_eq := by rw [listVec_singleton]; exact (hunit a (hLsupp a (by simp))).2
          size_le := le_rfl
          edge_le := le_rfl }
    · let ws : Fin 2 → Wire n g := ![unitPad a, unitPad b]
      have ha := hunit a (hLsupp a (by simp))
      have hb := hunit b (hLsupp b (by simp))
      have hv : (fun i ↦ ∑ j : Fin 2, spVarVec st.prog (ws j) i) = listVec [a, b] := by
        funext i
        rw [Fin.sum_univ_two]
        change spVarVec st.prog (unitPad a) i + spVarVec st.prog (unitPad b) i = _
        rw [ha.2, hb.2]
        have h2 : [a, b] = [a] ++ [b] := rfl
        rw [h2, listVec_append, Pi.add_apply, listVec_singleton, listVec_singleton]
      have hbal : ∀ j : Fin 2, 2 * varWeight (spVarVec st.prog (ws j)) ≤
          ∑ j' : Fin 2, varWeight (spVarVec st.prog (ws j')) := by
        intro j
        rw [Fin.sum_univ_two]
        change _ ≤ varWeight (spVarVec st.prog (unitPad a)) +
          varWeight (spVarVec st.prog (unitPad b))
        rw [ha.2, hb.2, varWeight_single, varWeight_single]
        fin_cases j <;> simp [ws, ha.2, hb.2]
      let st₁ := st.pushMul 2 (by omega) ws (hv ▸ hLle) hbal
      exact
        { size' := g + 1
          st' := st₁
          ext := st.pushMul_extends 2 _ ws _ hbal
          wire := .gate (Fin.last g)
          poly_eq := by
            rw [BalancedState.spPoly_pushMul_last, Fin.prod_univ_two]
            change spPoly st.prog (unitPad a) * spPoly st.prog (unitPad b) = 1
            rw [ha.1, hb.1, one_mul]
          var_eq := by rw [BalancedState.spVarVec_pushMul_last]; exact hv
          size_le := by simp
          edge_le := by rw [BalancedState.edgeCount_pushMul]; simp }
    · let ws : Fin 3 → Wire n g := ![unitPad a, unitPad b, unitPad c]
      have ha := hunit a (hLsupp a (by simp))
      have hb := hunit b (hLsupp b (by simp))
      have hc := hunit c (hLsupp c (by simp))
      have hv : (fun i ↦ ∑ j : Fin 3, spVarVec st.prog (ws j) i) = listVec [a, b, c] := by
        funext i
        rw [Fin.sum_univ_three]
        change spVarVec st.prog (unitPad a) i + spVarVec st.prog (unitPad b) i +
          spVarVec st.prog (unitPad c) i = _
        rw [ha.2, hb.2, hc.2]
        have h3 : [a, b, c] = ([a] ++ [b]) ++ [c] := rfl
        rw [h3, listVec_append, listVec_append, Pi.add_apply, Pi.add_apply,
          listVec_singleton, listVec_singleton, listVec_singleton]
      have hbal : ∀ j : Fin 3, 2 * varWeight (spVarVec st.prog (ws j)) ≤
          ∑ j' : Fin 3, varWeight (spVarVec st.prog (ws j')) := by
        intro j
        rw [Fin.sum_univ_three]
        change _ ≤ varWeight (spVarVec st.prog (unitPad a)) +
          varWeight (spVarVec st.prog (unitPad b)) + varWeight (spVarVec st.prog (unitPad c))
        rw [ha.2, hb.2, hc.2, varWeight_single, varWeight_single, varWeight_single]
        fin_cases j <;> simp [ws, ha.2, hb.2, hc.2]
      let st₁ := st.pushMul 3 (by omega) ws (hv ▸ hLle) hbal
      exact
        { size' := g + 1
          st' := st₁
          ext := st.pushMul_extends 3 _ ws _ hbal
          wire := .gate (Fin.last g)
          poly_eq := by
            rw [BalancedState.spPoly_pushMul_last, Fin.prod_univ_three]
            change spPoly st.prog (unitPad a) * spPoly st.prog (unitPad b) *
              spPoly st.prog (unitPad c) = 1
            rw [ha.1, hb.1, hc.1, one_mul, one_mul]
          var_eq := by rw [BalancedState.spVarVec_pushMul_last]; exact hv
          size_le := by simp
          edge_le := by rw [BalancedState.edgeCount_pushMul]; simp }
    · set Lfull := a :: b :: c :: d :: rest
      have hlen4 : 4 ≤ Lfull.length := by simp [Lfull]
      let h := Lfull.length / 2
      have hh2 : 2 ≤ h := by omega
      have hhf : h ≤ fuel := by omega
      let L₁ := Lfull.take h
      let L₂ := (Lfull.drop h).take h
      let L₃ := Lfull.drop (2 * h)
      have hL₁len : L₁.length = h := by simp [L₁]; omega
      have hL₂len : L₂.length = h := by simp [L₂]; omega
      have hL₃len : L₃.length ≤ 1 := by simp [L₃]; omega
      have hL₁ne : L₁ ≠ [] := by intro he; rw [he] at hL₁len; simp at hL₁len; omega
      have hL₂ne : L₂ ≠ [] := by intro he; rw [he] at hL₂len; simp at hL₂len; omega
      have hsplit : L₁ ++ L₂ ++ L₃ = Lfull := by
        have h12 : L₁ ++ L₂ = Lfull.take (2 * h) := by
          have h2h : 2 * h = h + h := by omega
          rw [h2h, List.take_add]
        rw [h12, List.take_append_drop]
      have hL₁supp : ∀ i ∈ L₁, i ∈ S := fun i hi ↦ hLsupp i (by rw [← hsplit]; simp [hi])
      have hL₂supp : ∀ i ∈ L₂, i ∈ S := fun i hi ↦ hLsupp i (by rw [← hsplit]; simp [hi])
      have hvecSplit : listVec L₁ + listVec L₂ + listVec L₃ = listVec Lfull := by
        rw [← listVec_append, ← listVec_append, hsplit]
      have hL₁le : listVec L₁ ≤ V := fun i ↦ by
        have hle := hLle i
        rw [← hvecSplit] at hle
        exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hle)
      have hL₂le : listVec L₂ ≤ V := fun i ↦ by
        have hle := hLle i
        rw [← hvecSplit] at hle
        exact le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) hle)
      let r₁ := buildSmallPadAux S fuel st unitPad hunit L₁ (by omega) hL₁ne hL₁supp hL₁le
      let unitPad₁ : Fin n → Wire n r₁.size' := fun i ↦ liftWire r₁.ext.le (unitPad i)
      have hunit₁ : ∀ i ∈ S, spPoly r₁.st'.prog (unitPad₁ i) = 1 ∧
          spVarVec r₁.st'.prog (unitPad₁ i) = fun j ↦ if i = j then 1 else 0 := fun i hi ↦
        ⟨by rw [r₁.ext.spPoly_liftWire]; exact (hunit i hi).1,
         by rw [r₁.ext.spVarVec_liftWire]; exact (hunit i hi).2⟩
      let r₂ := buildSmallPadAux S fuel r₁.st' unitPad₁ hunit₁ L₂ (by omega) hL₂ne hL₂supp hL₂le
      let w₁ : Wire n r₂.size' := liftWire r₂.ext.le r₁.wire
      let w₂ : Wire n r₂.size' := r₂.wire
      have hw₁poly : spPoly r₂.st'.prog w₁ = 1 := by rw [r₂.ext.spPoly_liftWire, r₁.poly_eq]
      have hw₁var : spVarVec r₂.st'.prog w₁ = listVec L₁ := by
        rw [r₂.ext.spVarVec_liftWire, r₁.var_eq]
      rcases hL₃ : L₃ with _ | ⟨x, _ | ⟨y, zs⟩⟩
      · have hvec12 : listVec L₁ + listVec L₂ = listVec Lfull := by
          rw [← hvecSplit, hL₃, listVec_nil, add_zero]
        let ws : Fin 2 → Wire n r₂.size' := ![w₁, w₂]
        have hv : (fun i ↦ ∑ j : Fin 2, spVarVec r₂.st'.prog (ws j) i) = listVec Lfull := by
          funext i
          rw [Fin.sum_univ_two]
          change spVarVec r₂.st'.prog w₁ i + spVarVec r₂.st'.prog w₂ i = _
          rw [hw₁var, r₂.var_eq, ← hvec12]; rfl
        have hbal : ∀ j : Fin 2, 2 * varWeight (spVarVec r₂.st'.prog (ws j)) ≤
            ∑ j' : Fin 2, varWeight (spVarVec r₂.st'.prog (ws j')) := by
          intro j
          have hw1 : varWeight (spVarVec r₂.st'.prog w₁) = h := by
            rw [hw₁var, varWeight_listVec, hL₁len]
          have hw2 : varWeight (spVarVec r₂.st'.prog w₂) = h := by
            rw [r₂.var_eq, varWeight_listVec, hL₂len]
          rw [Fin.sum_univ_two]
          change _ ≤ varWeight (spVarVec r₂.st'.prog w₁) + varWeight (spVarVec r₂.st'.prog w₂)
          rw [hw1, hw2]
          fin_cases j
          · change 2 * varWeight (spVarVec r₂.st'.prog w₁) ≤ _; rw [hw1]; omega
          · change 2 * varWeight (spVarVec r₂.st'.prog w₂) ≤ _; rw [hw2]; omega
        let st₃ := r₂.st'.pushMul 2 (by omega) ws (hv ▸ hLle) hbal
        exact
          { size' := r₂.size' + 1
            st' := st₃
            ext := (r₁.ext.trans r₂.ext).trans (r₂.st'.pushMul_extends 2 _ ws _ hbal)
            wire := .gate (Fin.last r₂.size')
            poly_eq := by
              rw [BalancedState.spPoly_pushMul_last, Fin.prod_univ_two]
              change spPoly r₂.st'.prog w₁ * spPoly r₂.st'.prog w₂ = 1
              rw [hw₁poly, r₂.poly_eq, one_mul]
            var_eq := by rw [BalancedState.spVarVec_pushMul_last]; exact hv
            size_le := by have := r₁.size_le; have := r₂.size_le; omega
            edge_le := by
              have := r₁.edge_le; have := r₂.edge_le
              rw [BalancedState.edgeCount_pushMul]; omega }
      · have hxS : x ∈ S := hLsupp x (by rw [← hsplit, hL₃]; simp)
        let w₃ : Wire n r₂.size' := liftWire r₂.ext.le (unitPad₁ x)
        have hw₃poly : spPoly r₂.st'.prog w₃ = 1 := by
          rw [r₂.ext.spPoly_liftWire]; exact (hunit₁ x hxS).1
        have hw₃var : spVarVec r₂.st'.prog w₃ = listVec [x] := by
          rw [r₂.ext.spVarVec_liftWire, (hunit₁ x hxS).2, listVec_singleton]
        let ws : Fin 3 → Wire n r₂.size' := ![w₁, w₂, w₃]
        have hv : (fun i ↦ ∑ j : Fin 3, spVarVec r₂.st'.prog (ws j) i) = listVec Lfull := by
          funext i
          rw [Fin.sum_univ_three]
          change spVarVec r₂.st'.prog w₁ i + spVarVec r₂.st'.prog w₂ i +
            spVarVec r₂.st'.prog w₃ i = _
          rw [hw₁var, r₂.var_eq, hw₃var, ← hvecSplit, hL₃]; rfl
        have hbal : ∀ j : Fin 3, 2 * varWeight (spVarVec r₂.st'.prog (ws j)) ≤
            ∑ j' : Fin 3, varWeight (spVarVec r₂.st'.prog (ws j')) := by
          intro j
          have hw1 : varWeight (spVarVec r₂.st'.prog w₁) = h := by
            rw [hw₁var, varWeight_listVec, hL₁len]
          have hw2 : varWeight (spVarVec r₂.st'.prog w₂) = h := by
            rw [r₂.var_eq, varWeight_listVec, hL₂len]
          have hw3 : varWeight (spVarVec r₂.st'.prog w₃) = 1 := by
            rw [hw₃var, varWeight_listVec]; rfl
          rw [Fin.sum_univ_three]
          change _ ≤ varWeight (spVarVec r₂.st'.prog w₁) + varWeight (spVarVec r₂.st'.prog w₂) +
            varWeight (spVarVec r₂.st'.prog w₃)
          rw [hw1, hw2, hw3]
          fin_cases j
          · change 2 * varWeight (spVarVec r₂.st'.prog w₁) ≤ _; rw [hw1]; omega
          · change 2 * varWeight (spVarVec r₂.st'.prog w₂) ≤ _; rw [hw2]; omega
          · change 2 * varWeight (spVarVec r₂.st'.prog w₃) ≤ _; rw [hw3]; omega
        let st₃ := r₂.st'.pushMul 3 (by omega) ws (hv ▸ hLle) hbal
        exact
          { size' := r₂.size' + 1
            st' := st₃
            ext := (r₁.ext.trans r₂.ext).trans (r₂.st'.pushMul_extends 3 _ ws _ hbal)
            wire := .gate (Fin.last r₂.size')
            poly_eq := by
              rw [BalancedState.spPoly_pushMul_last, Fin.prod_univ_three]
              change spPoly r₂.st'.prog w₁ * spPoly r₂.st'.prog w₂ * spPoly r₂.st'.prog w₃ = 1
              rw [hw₁poly, r₂.poly_eq, hw₃poly, one_mul, one_mul]
            var_eq := by rw [BalancedState.spVarVec_pushMul_last]; exact hv
            size_le := by have := r₁.size_le; have := r₂.size_le; omega
            edge_le := by
              have := r₁.edge_le; have := r₂.edge_le
              rw [BalancedState.edgeCount_pushMul]; omega }
      · exfalso
        rw [hL₃] at hL₃len
        simp at hL₃len

/-- Build a balanced constant-1 gadget for `listVec L` (`L ≠ []`) using pre-built unit gadgets
`unitPad`, adding at most `L.length - 1` gates and `3 * (L.length - 1)` edges. -/
noncomputable def buildSmallPad {K : Type*} [CommSemiring K] {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (S : Finset (Fin n)) (st : BalancedState K n V B g)
    (unitPad : Fin n → Wire n g)
    (hunit : ∀ i ∈ S, spPoly st.prog (unitPad i) = 1 ∧
      spVarVec st.prog (unitPad i) = fun j ↦ if i = j then 1 else 0)
    (L : List (Fin n)) (hLne : L ≠ []) (hLsupp : ∀ i ∈ L, i ∈ S) (hLle : listVec L ≤ V) :
    PadResult st (listVec L) (L.length - 1) (3 * (L.length - 1)) :=
  buildSmallPadAux S L.length st unitPad hunit L le_rfl hLne hLsupp hLle

/-- Build a balanced constant-1 gadget for any nonzero `δ ≤ V` supported on `S` with
`∀ i, δ i ≤ 2 ^ M`, adding at most `(M + 2) * (S.card + 1)` gates and
`3 * (M + 2) * (S.card + 1)` edges. -/
noncomputable def buildZeroPad {K : Type*} [CommSemiring K] {n g : ℕ} {V : Fin n → ℕ} {B : ℕ}
    (S : Finset (Fin n)) (M : ℕ) (st : BalancedState K n V B g)
    (unitPad : Fin n → Wire n g)
    (hunit : ∀ i ∈ S, spPoly st.prog (unitPad i) = 1 ∧
      spVarVec st.prog (unitPad i) = fun j ↦ if i = j then 1 else 0)
    (δ : Fin n → ℕ) (hpos : 0 < varWeight δ)
    (hsupp : ∀ i, 0 < δ i → i ∈ S) (hle : δ ≤ V) (hbound : ∀ i, δ i ≤ 2 ^ M) :
    PadResult st δ ((M + 2) * (S.card + 1)) (3 * ((M + 2) * (S.card + 1))) :=
  match M with
  | 0 =>
    have hwt : varWeight δ ≤ S.card := by
      calc
        varWeight δ = ∑ i ∈ S, δ i := by
          rw [varWeight_eq_sum]
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
          by_contra hne
          exact hi (hsupp i (Nat.pos_of_ne_zero hne))
        _ ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ ↦ hbound i
        _ = S.card := by simp
    let L := vecToList S δ
    have hLvec : listVec L = δ := listVec_vecToList hsupp
    have hLlen : L.length = varWeight δ := by rw [← varWeight_listVec, hLvec]
    have hLne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen; omega
    let r := buildSmallPad S st unitPad hunit L hLne (fun _ hi ↦ mem_vecToList hi) (hLvec ▸ hle)
    { size' := r.size'
      st' := r.st'
      ext := r.ext
      wire := r.wire
      poly_eq := r.poly_eq
      var_eq := hLvec ▸ r.var_eq
      size_le := le_trans r.size_le (by omega)
      edge_le := le_trans r.edge_le (by omega) }
  | M + 1 =>
    let q : Fin n → ℕ := fun i ↦ δ i / 2
    let r : Fin n → ℕ := fun i ↦ δ i % 2
    have hqr : ∀ i, 2 * q i + r i = δ i := fun i ↦ by simp only [q, r]; omega
    have hwtqr : 2 * varWeight q + varWeight r = varWeight δ := by
      simp only [varWeight_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hqr i
    have hrSupp : ∀ i, 0 < r i → i ∈ S := fun i hi ↦ hsupp i (by have := hqr i; omega)
    have hqSupp : ∀ i, 0 < q i → i ∈ S := fun i hi ↦ hsupp i (by have := hqr i; omega)
    have hrWt : varWeight r ≤ S.card := by
      calc
        varWeight r = ∑ i ∈ S, r i := by
          rw [varWeight_eq_sum]
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
          by_contra hne
          exact hi (hrSupp i (Nat.pos_of_ne_zero hne))
        _ ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ ↦ by
          have : r i < 2 := Nat.mod_lt _ (by omega)
          omega
        _ = S.card := by simp
    if hsmall : varWeight q = 0 ∨ 2 * varWeight q < varWeight r then
      have hwt : varWeight δ ≤ 2 * S.card := by
        rcases hsmall with hq0 | hlt <;> omega
      let L := vecToList S δ
      have hLvec : listVec L = δ := listVec_vecToList hsupp
      have hLlen : L.length = varWeight δ := by rw [← varWeight_listVec, hLvec]
      have hLne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen; omega
      let res := buildSmallPad S st unitPad hunit L hLne
        (fun _ hi ↦ mem_vecToList hi) (hLvec ▸ hle)
      have hle2 : 2 * (S.card + 1) ≤ (M + 1 + 2) * (S.card + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      { size' := res.size'
        st' := res.st'
        ext := res.ext
        wire := res.wire
        poly_eq := res.poly_eq
        var_eq := hLvec ▸ res.var_eq
        size_le := le_trans res.size_le (by omega)
        edge_le := le_trans res.edge_le (by omega) }
    else
      have hqPos : 0 < varWeight q := by
        push Not at hsmall; exact Nat.pos_of_ne_zero hsmall.1
      have hrLe2q : varWeight r ≤ 2 * varWeight q := by
        push Not at hsmall; exact hsmall.2
      have hqLe : q ≤ V := fun i ↦ le_trans (show q i ≤ δ i by have := hqr i; omega) (hle i)
      have hqBound : ∀ i, q i ≤ 2 ^ M := fun i ↦ by
        have hbi := hbound i
        rw [Nat.pow_succ] at hbi
        simp only [q]; omega
      let resQ := buildZeroPad S M st unitPad hunit q hqPos hqSupp hqLe hqBound
      if hr0 : varWeight r = 0 then
        have hrZero : ∀ i, r i = 0 := fun i ↦ by
          by_contra hne
          have hle1 : r i ≤ varWeight r := by
            rw [varWeight_eq_sum]
            exact Finset.single_le_sum (f := r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        let ws : Fin 2 → Wire n resQ.size' := ![resQ.wire, resQ.wire]
        have hv : (fun i ↦ ∑ j : Fin 2, spVarVec resQ.st'.prog (ws j) i) = δ := by
          funext i
          rw [Fin.sum_univ_two]
          change spVarVec resQ.st'.prog resQ.wire i + spVarVec resQ.st'.prog resQ.wire i = δ i
          rw [resQ.var_eq]
          have := hqr i
          have := hrZero i
          omega
        have hbal : ∀ j : Fin 2, 2 * varWeight (spVarVec resQ.st'.prog (ws j)) ≤
            ∑ j' : Fin 2, varWeight (spVarVec resQ.st'.prog (ws j')) := by
          intro j
          rw [Fin.sum_univ_two]
          fin_cases j <;> simp [ws] <;> omega
        let st₂ := resQ.st'.pushMul 2 (by omega) ws (hv ▸ hle) hbal
        { size' := resQ.size' + 1
          st' := st₂
          ext := resQ.ext.trans (resQ.st'.pushMul_extends 2 _ ws _ hbal)
          wire := .gate (Fin.last resQ.size')
          poly_eq := by
            rw [BalancedState.spPoly_pushMul_last, Fin.prod_univ_two]
            change spPoly resQ.st'.prog resQ.wire * spPoly resQ.st'.prog resQ.wire = 1
            rw [resQ.poly_eq, one_mul]
          var_eq := by rw [BalancedState.spVarVec_pushMul_last]; exact hv
          size_le := by
            have h1 := resQ.size_le
            have hmul : (M + 2) * (S.card + 1) + (S.card + 1) = (M + 1 + 2) * (S.card + 1) := by
              ring
            omega
          edge_le := by
            have h1 := resQ.edge_le
            rw [BalancedState.edgeCount_pushMul]
            have hmul : (M + 2) * (S.card + 1) + (S.card + 1) = (M + 1 + 2) * (S.card + 1) := by
              ring
            omega }
      else
        have hrPos : 0 < varWeight r := Nat.pos_of_ne_zero hr0
        have hrLe : r ≤ V := fun i ↦ le_trans (show r i ≤ δ i by have := hqr i; omega) (hle i)
        let Lr := vecToList S r
        have hLrVec : listVec Lr = r := listVec_vecToList hrSupp
        have hLrLen : Lr.length = varWeight r := by rw [← varWeight_listVec, hLrVec]
        have hLrNe : Lr ≠ [] := by intro h; rw [h] at hLrLen; simp at hLrLen; omega
        let unitPadQ : Fin n → Wire n resQ.size' := fun i ↦ liftWire resQ.ext.le (unitPad i)
        have hunitQ : ∀ i ∈ S, spPoly resQ.st'.prog (unitPadQ i) = 1 ∧
            spVarVec resQ.st'.prog (unitPadQ i) = fun j ↦ if i = j then 1 else 0 := fun i hi ↦
          ⟨by rw [resQ.ext.spPoly_liftWire]; exact (hunit i hi).1,
           by rw [resQ.ext.spVarVec_liftWire]; exact (hunit i hi).2⟩
        let resR := buildSmallPad S resQ.st' unitPadQ hunitQ Lr hLrNe
          (fun _ hi ↦ mem_vecToList hi) (hLrVec ▸ hrLe)
        let wQ : Wire n resR.size' := liftWire resR.ext.le resQ.wire
        let wR : Wire n resR.size' := resR.wire
        have hwQpoly : spPoly resR.st'.prog wQ = 1 := by
          rw [resR.ext.spPoly_liftWire, resQ.poly_eq]
        have hwQvar : spVarVec resR.st'.prog wQ = q := by
          rw [resR.ext.spVarVec_liftWire, resQ.var_eq]
        have hwRvar : spVarVec resR.st'.prog wR = r := hLrVec ▸ resR.var_eq
        let ws : Fin 3 → Wire n resR.size' := ![wQ, wQ, wR]
        have hv : (fun i ↦ ∑ j : Fin 3, spVarVec resR.st'.prog (ws j) i) = δ := by
          funext i
          rw [Fin.sum_univ_three]
          change spVarVec resR.st'.prog wQ i + spVarVec resR.st'.prog wQ i +
            spVarVec resR.st'.prog wR i = δ i
          rw [hwQvar, hwRvar]
          have := hqr i
          omega
        have hbal : ∀ j : Fin 3, 2 * varWeight (spVarVec resR.st'.prog (ws j)) ≤
            ∑ j' : Fin 3, varWeight (spVarVec resR.st'.prog (ws j')) := by
          intro j
          rw [Fin.sum_univ_three]
          change _ ≤ varWeight (spVarVec resR.st'.prog wQ) +
            varWeight (spVarVec resR.st'.prog wQ) + varWeight (spVarVec resR.st'.prog wR)
          rw [hwQvar, hwRvar]
          fin_cases j
          · change 2 * varWeight (spVarVec resR.st'.prog wQ) ≤ _; rw [hwQvar]; omega
          · change 2 * varWeight (spVarVec resR.st'.prog wQ) ≤ _; rw [hwQvar]; omega
          · change 2 * varWeight (spVarVec resR.st'.prog wR) ≤ _; rw [hwRvar]; omega
        let st₂ := resR.st'.pushMul 3 (by omega) ws (hv ▸ hle) hbal
        { size' := resR.size' + 1
          st' := st₂
          ext := (resQ.ext.trans resR.ext).trans (resR.st'.pushMul_extends 3 _ ws _ hbal)
          wire := .gate (Fin.last resR.size')
          poly_eq := by
            rw [BalancedState.spPoly_pushMul_last, Fin.prod_univ_three]
            change spPoly resR.st'.prog wQ * spPoly resR.st'.prog wQ *
              spPoly resR.st'.prog wR = 1
            rw [hwQpoly, resR.poly_eq, one_mul, one_mul]
          var_eq := by rw [BalancedState.spVarVec_pushMul_last]; exact hv
          size_le := by
            have h1 := resQ.size_le
            have h2 := resR.size_le
            have hmul : (M + 2) * (S.card + 1) + (S.card + 1) = (M + 1 + 2) * (S.card + 1) := by
              ring
            omega
          edge_le := by
            have h1 := resQ.edge_le
            have h2 := resR.edge_le
            rw [BalancedState.edgeCount_pushMul]
            have hmul : (M + 2) * (S.card + 1) + (S.card + 1) = (M + 1 + 2) * (S.card + 1) := by
              ring
            omega }

end CslibFrontier.Circuits.Arithmetic.Multilinear
