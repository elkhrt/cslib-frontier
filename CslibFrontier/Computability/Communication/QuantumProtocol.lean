module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entanglement-Assisted Two-Party Quantum Communication Protocols

This module defines finite-dimensional two-party quantum communication protocols with arbitrary
prior entanglement, together with their Born-rule probability invariants and zero-qubit coherent
uniform mixtures over finite index sets.

A protocol `QuantumProtocol X Y Z` consists of finite-dimensional private workspace bases `HA` and
`HB`, a unit-norm shared initial entangled pure state `|φ₀⟩ ∈ ℂ^(HA × HB)`, a turn schedule over
`qubits` single-qubit rounds of local Alice or Bob unitaries acting on the respective workspace
together with a shared message qubit, and a final positive operator-valued measurement (POVM) on
Bob's workspace and channel qubit indexed by outputs `z : Z`.

## Main definitions

* `CslibFrontier.Communication.applyAlice`, `CslibFrontier.Communication.applyBob`: lifting local
  Alice-plus-channel and Bob-plus-channel operators to the joint state space.
* `CslibFrontier.Communication.QuantumProtocol`: two-party entanglement-assisted quantum
  communication protocol.
* `CslibFrontier.Communication.QuantumProtocol.stateAt`,
  `CslibFrontier.Communication.QuantumProtocol.finalState`,
  `CslibFrontier.Communication.QuantumProtocol.outProb`,
  `CslibFrontier.Communication.QuantumProtocol.errorProb`,
  `CslibFrontier.Communication.QuantumProtocol.Solves`,
  `CslibFrontier.Communication.QuantumProtocol.ecomplexity`: execution semantics and qubit
  communication complexity for relations.
* `CslibFrontier.Communication.QuantumProtocol.comap`: input pullback preserving qubit cost.
* `CslibFrontier.Communication.QuantumProtocol.comapMixMap`: zero-qubit entanglement-assisted
  uniform mixture with input transformations and output relabelling.

## Main results

* `CslibFrontier.Communication.QuantumProtocol.stateAt_norm`,
  `CslibFrontier.Communication.QuantumProtocol.finalState_norm`: unitarity norm preservation.
* `CslibFrontier.Communication.QuantumProtocol.outProb_nonneg`,
  `CslibFrontier.Communication.QuantumProtocol.sum_outProb_eq_one`,
  `CslibFrontier.Communication.QuantumProtocol.outProb_le_one`,
  `CslibFrontier.Communication.QuantumProtocol.outProb_bool_add`,
  `CslibFrontier.Communication.QuantumProtocol.abs_bias_le_one`: Born-rule probability axioms.
* `CslibFrontier.Communication.QuantumProtocol.outProb_comap`,
  `CslibFrontier.Communication.QuantumProtocol.outProb_comapMixMap`: exact output probability
  formulas for input pullback and zero-qubit coherent uniform mixtures.
-/

public section

namespace CslibFrontier.Communication

open Finset Matrix
open scoped MatrixOrder ComplexOrder

/-! ### Quantum communication protocols with prior entanglement -/

/-- Apply an Alice-plus-channel matrix `U` to a joint state in `ℂ^(HA × HB × Bool)`, acting as
the identity on Bob's workspace `HB`. -/
@[expose] def applyAlice {HA HB : Type*} [Fintype HA]
    (U : Matrix (HA × Bool) (HA × Bool) ℂ) (ψ : EuclideanSpace ℂ (HA × HB × Bool)) :
    EuclideanSpace ℂ (HA × HB × Bool) :=
  WithLp.toLp 2 fun (a, b, c) =>
    ∑ a' : HA, ∑ c' : Bool, U (a, c) (a', c') * ψ.ofLp (a', b, c')

/-- Apply a Bob-plus-channel matrix `V` to a joint state in `ℂ^(HA × HB × Bool)`, acting as
the identity on Alice's workspace `HA`. -/
@[expose] def applyBob {HA HB : Type*} [Fintype HB]
    (V : Matrix (HB × Bool) (HB × Bool) ℂ) (ψ : EuclideanSpace ℂ (HA × HB × Bool)) :
    EuclideanSpace ℂ (HA × HB × Bool) :=
  WithLp.toLp 2 fun (a, b, c) =>
    ∑ b' : HB, ∑ c' : Bool, V (b, c) (b', c') * ψ.ofLp (a, b', c')

/-- A two-party quantum communication protocol with arbitrary prior entanglement between Alice
(holding `x : X`) and Bob (holding `y : Y`) producing an output in `Z` via a final POVM on Bob's
workspace and channel qubit, after `qubits` 1-qubit rounds. -/
structure QuantumProtocol (X Y Z : Type*) [Fintype Z] where
  /-- Basis index type of Alice's private workspace Hilbert space. -/
  HA : Type
  /-- Basis index type of Bob's private workspace Hilbert space. -/
  HB : Type
  /-- Finiteness of Alice's workspace basis. -/
  instFintypeHA : Fintype HA
  /-- Finiteness of Bob's workspace basis. -/
  instFintypeHB : Fintype HB
  /-- Decidable equality on Alice's workspace basis. -/
  instDecEqHA : DecidableEq HA
  /-- Decidable equality on Bob's workspace basis. -/
  instDecEqHB : DecidableEq HB
  /-- Number of 1-qubit communication rounds. -/
  qubits : ℕ
  /-- Shared initial entangled pure state `|φ₀⟩ ∈ ℂ^(HA × HB)`. -/
  init : EuclideanSpace ℂ (HA × HB)
  /-- Normalization `‖|φ₀⟩‖ = 1`. -/
  init_norm : ‖init‖ = 1
  /-- Turn schedule: `false` = Alice acts on `(HA, C)`, `true` = Bob acts on `(HB, C)`. -/
  speaker : Fin qubits → Bool
  /-- Alice's local unitary on `HA × Bool` in round `t` given input `x`. -/
  aliceU : Fin qubits → X → Matrix (HA × Bool) (HA × Bool) ℂ
  /-- Bob's local unitary on `HB × Bool` in round `t` given input `y`. -/
  bobU : Fin qubits → Y → Matrix (HB × Bool) (HB × Bool) ℂ
  /-- Every Alice operator is unitary. -/
  aliceU_unitary : ∀ t x, aliceU t x ∈ Matrix.unitaryGroup (HA × Bool) ℂ
  /-- Every Bob operator is unitary. -/
  bobU_unitary : ∀ t y, bobU t y ∈ Matrix.unitaryGroup (HB × Bool) ℂ
  /-- Bob's final POVM on `HB × Bool` indexed by outputs `z : Z`. -/
  meas : Y → Z → Matrix (HB × Bool) (HB × Bool) ℂ
  /-- Each POVM effect is positive semidefinite. -/
  meas_posSemidef : ∀ y z, (meas y z).PosSemidef
  /-- The POVM effects sum to the identity on `HB × Bool`. -/
  meas_sum_eq_one : ∀ y, ∑ z : Z, meas y z = 1

attribute [instance] QuantumProtocol.instFintypeHA QuantumProtocol.instFintypeHB
  QuantumProtocol.instDecEqHA QuantumProtocol.instDecEqHB

namespace QuantumProtocol

variable {X Y Z : Type*} [Fintype Z]

/-- Initial joint state `|φ₀⟩_{AB} ⊗ |0⟩_C`. -/
@[expose] def initState (P : QuantumProtocol X Y Z) : EuclideanSpace ℂ (P.HA × P.HB × Bool) :=
  WithLp.toLp 2 fun (a, b, c) => if c = false then P.init.ofLp (a, b) else 0

/-- State of protocol `P` after `k ≤ P.qubits` rounds on inputs `(x, y)`. -/
@[expose] def stateAt (P : QuantumProtocol X Y Z) (x : X) (y : Y) :
    (k : ℕ) → k ≤ P.qubits → EuclideanSpace ℂ (P.HA × P.HB × Bool)
  | 0, _ => P.initState
  | k + 1, hk =>
    let ψ := P.stateAt x y k (Nat.le_of_succ_le hk)
    let t : Fin P.qubits := ⟨k, hk⟩
    if P.speaker t = false then applyAlice (P.aliceU t x) ψ else applyBob (P.bobU t y) ψ

/-- Final joint quantum state `|ψ(x, y)⟩` after all `P.qubits` rounds. -/
@[expose] def finalState (P : QuantumProtocol X Y Z) (x : X) (y : Y) :
    EuclideanSpace ℂ (P.HA × P.HB × Bool) :=
  P.stateAt x y P.qubits le_rfl

/-- Probability that `P` outputs `z : Z` on inputs `(x, y)`:
`Re ⟨ψ(x, y) | (I_A ⊗ E_z(y)) | ψ(x, y)⟩`. -/
@[expose] noncomputable def outProb (P : QuantumProtocol X Y Z) (x : X) (y : Y) (z : Z) : ℝ :=
  let ψ := P.finalState x y
  (∑ a : P.HA, ∑ bc₁ : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
    star (ψ.ofLp (a, bc₁.1, bc₁.2)) * P.meas y z bc₁ bc₂ * ψ.ofLp (a, bc₂.1, bc₂.2)).re

/-- Probability that `P` outputs an invalid answer for relation `R` on `(x, y)`. -/
@[expose] noncomputable def errorProb (P : QuantumProtocol X Y Z) (R : X → Y → Z → Prop)
    (x : X) (y : Y) : ℝ :=
  ∑ z : Z, @ite _ (R x y z) (Classical.propDecidable _) 0 (P.outProb x y z)

/-- Protocol `P` solves relation `R` with error at most `ε` on all inputs. -/
@[expose] def Solves (P : QuantumProtocol X Y Z) (ε : ℝ) (R : X → Y → Z → Prop) : Prop :=
  ∀ x y, P.errorProb R x y ≤ ε

/-- Entanglement-assisted quantum communication complexity `Q*_ε(R)` of a relation `R`. -/
@[expose] noncomputable def ecomplexity (ε : ℝ) (R : X → Y → Z → Prop) : ℕ∞ :=
  ⨅ P : {P : QuantumProtocol X Y Z // P.Solves ε R}, (P.1.qubits : ℕ∞)

/-- Comap of a quantum communication protocol along input transformations `a : X' → X` and
`b : Y' → Y`. -/
@[expose] def comap {X' Y' : Type*} (a : X' → X) (b : Y' → Y)
    (P : QuantumProtocol X Y Z) : QuantumProtocol X' Y' Z where
  HA := P.HA
  HB := P.HB
  instFintypeHA := P.instFintypeHA
  instFintypeHB := P.instFintypeHB
  instDecEqHA := P.instDecEqHA
  instDecEqHB := P.instDecEqHB
  qubits := P.qubits
  init := P.init
  init_norm := P.init_norm
  speaker := P.speaker
  aliceU t x' := P.aliceU t (a x')
  bobU t y' := P.bobU t (b y')
  aliceU_unitary t x' := P.aliceU_unitary t (a x')
  bobU_unitary t y' := P.bobU_unitary t (b y')
  meas y' := P.meas (b y')
  meas_posSemidef y' := P.meas_posSemidef (b y')
  meas_sum_eq_one y' := P.meas_sum_eq_one (b y')

/-- `comap` preserves `stateAt`. -/
theorem stateAt_comap {X' Y' : Type*} (a : X' → X) (b : Y' → Y) (P : QuantumProtocol X Y Z)
    (x' : X') (y' : Y') (k : ℕ) (hk : k ≤ P.qubits) :
    (P.comap a b).stateAt x' y' k hk = P.stateAt (a x') (b y') k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [stateAt]
    rw [ih (Nat.le_of_succ_le hk)]
    rfl

/-- `comap` preserves `outProb`. -/
theorem outProb_comap {X' Y' : Type*} (a : X' → X) (b : Y' → Y) (P : QuantumProtocol X Y Z)
    (x' : X') (y' : Y') (z : Z) :
    (P.comap a b).outProb x' y' z = P.outProb (a x') (b y') z := by
  unfold outProb finalState
  change (∑ a₀ : P.HA, ∑ bc₁ : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
    star (((P.comap a b).stateAt x' y' P.qubits le_rfl).ofLp (a₀, bc₁.1, bc₁.2)) *
      P.meas (b y') z bc₁ bc₂ *
      ((P.comap a b).stateAt x' y' P.qubits le_rfl).ofLp (a₀, bc₂.1, bc₂.2)).re = _
  rw [stateAt_comap]
  rfl


/-! ### Unitarity and Born-rule probability invariants -/

/-- Complex inner-product form of `P.outProb` prior to taking `.re`. -/
private noncomputable def outProbC (P : QuantumProtocol X Y Z) (x : X) (y : Y) (z : Z) : ℂ :=
  let ψ := P.finalState x y
  ∑ a : P.HA, ∑ bc₁ : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
    star (ψ.ofLp (a, bc₁.1, bc₁.2)) * P.meas y z bc₁ bc₂ * ψ.ofLp (a, bc₂.1, bc₂.2)

/-- A finite sum of complex positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_sum {α β : Type*} [Finite β]
    {s : Finset α} {f : α → Matrix β β ℂ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  have := Fintype.ofFinite β
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Reindexing both sides of a unitary matrix by an equivalence preserves unitarity. -/
theorem reindex_mem_unitaryGroup {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {M : Matrix α α ℂ}
    (hM : M ∈ Matrix.unitaryGroup α ℂ) :
    Matrix.reindex e e M ∈ Matrix.unitaryGroup β ℂ := by
  have hu : Mᴴ * M = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hM
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.one_apply]
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  have hEntry := congrFun (congrFun hu (e.symm b₁)) (e.symm b₂)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Equiv.apply_eq_iff_eq] at hEntry
  exact hEntry

private theorem outProbC_nonneg (P : QuantumProtocol X Y Z) (x : X) (y : Y) (z : Z) :
    0 ≤ P.outProbC x y z := by
  unfold outProbC
  refine Finset.sum_nonneg fun a _ => ?_
  let v : P.HB × Bool → ℂ := fun bc => (P.finalState x y).ofLp (a, bc.1, bc.2)
  have hpsd := (P.meas_posSemidef y z).dotProduct_mulVec_nonneg v
  have heq : ∑ bc₁ : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
      star (v bc₁) * P.meas y z bc₁ bc₂ * v bc₂ = star v ⬝ᵥ (P.meas y z *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, mul_sum, mul_assoc]
  rw [← heq] at hpsd
  exact hpsd

/-- The complex Born-rule expectation `outProbC` is real and nonnegative, hence equals
`(P.outProb x y z : ℂ)`. -/
private theorem outProbC_eq_ofReal (P : QuantumProtocol X Y Z) (x : X) (y : Y) (z : Z) :
    P.outProbC x y z = (P.outProb x y z : ℂ) := by
  have h := Complex.nonneg_iff.mp (P.outProbC_nonneg x y z)
  exact Complex.ext rfl h.2.symm

/-- `applyAlice` with a unitary preserves the Euclidean norm. -/
theorem applyAlice_norm {HA HB : Type*} [Fintype HA] [Fintype HB] [DecidableEq HA]
    {U : Matrix (HA × Bool) (HA × Bool) ℂ} (hU : U ∈ Matrix.unitaryGroup (HA × Bool) ℂ)
    (ψ : EuclideanSpace ℂ (HA × HB × Bool)) :
    ‖applyAlice U ψ‖ = ‖ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.norm_sq_eq]
  have hsplit : ∀ φ : EuclideanSpace ℂ (HA × HB × Bool),
      ∑ p : HA × HB × Bool, ‖φ.ofLp p‖ ^ 2 =
        ∑ b : HB, ‖(WithLp.toLp 2 fun ac : HA × Bool => φ.ofLp (ac.1, b, ac.2) :
          EuclideanSpace ℂ (HA × Bool))‖ ^ 2 := by
    intro φ
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [hsplit, hsplit]
  refine Finset.sum_congr rfl fun b _ => ?_
  let v : EuclideanSpace ℂ (HA × Bool) := WithLp.toLp 2 fun ac => ψ.ofLp (ac.1, b, ac.2)
  have hvec : (WithLp.toLp 2 fun ac : HA × Bool => (applyAlice U ψ).ofLp (ac.1, b, ac.2) :
      EuclideanSpace ℂ (HA × Bool)) = Matrix.toEuclideanCLM (𝕜 := ℂ) U v := by
    ext ⟨a, c⟩
    simp only [applyAlice, WithLp.ofLp_toLp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, v]
  rw [hvec, (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v]

/-- `applyBob` with a unitary preserves the Euclidean norm. -/
theorem applyBob_norm {HA HB : Type*} [Fintype HA] [Fintype HB] [DecidableEq HB]
    {V : Matrix (HB × Bool) (HB × Bool) ℂ} (hV : V ∈ Matrix.unitaryGroup (HB × Bool) ℂ)
    (ψ : EuclideanSpace ℂ (HA × HB × Bool)) :
    ‖applyBob V ψ‖ = ‖ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.norm_sq_eq]
  have hsplit : ∀ φ : EuclideanSpace ℂ (HA × HB × Bool),
      ∑ p : HA × HB × Bool, ‖φ.ofLp p‖ ^ 2 =
        ∑ a : HA, ‖(WithLp.toLp 2 fun bc : HB × Bool => φ.ofLp (a, bc.1, bc.2) :
          EuclideanSpace ℂ (HB × Bool))‖ ^ 2 := by
    intro φ
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [hsplit, hsplit]
  refine Finset.sum_congr rfl fun a _ => ?_
  let v : EuclideanSpace ℂ (HB × Bool) := WithLp.toLp 2 fun bc => ψ.ofLp (a, bc.1, bc.2)
  have hvec : (WithLp.toLp 2 fun bc : HB × Bool => (applyBob V ψ).ofLp (a, bc.1, bc.2) :
      EuclideanSpace ℂ (HB × Bool)) = Matrix.toEuclideanCLM (𝕜 := ℂ) V v := by
    ext ⟨b, c⟩
    simp only [applyBob, WithLp.ofLp_toLp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, v]
  rw [hvec, (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM V).mp hV v]

/-- The initial state `|φ₀⟩ ⊗ |0⟩` has norm `1`. -/
theorem initState_norm (P : QuantumProtocol X Y Z) : ‖P.initState‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  have h1 : ‖P.init‖ ^ 2 = 1 := by rw [P.init_norm, one_pow]
  rw [← h1, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [initState, WithLp.ofLp_toLp, Fintype.sum_prod_type, Fintype.sum_bool,
    ↓reduceIte, Bool.true_eq_false, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]

/-- Every intermediate state `P.stateAt x y k hk` has unit norm. -/
theorem stateAt_norm (P : QuantumProtocol X Y Z) (x : X) (y : Y) (k : ℕ) (hk : k ≤ P.qubits) :
    ‖P.stateAt x y k hk‖ = 1 := by
  induction k with
  | zero => exact P.initState_norm
  | succ k ih =>
    simp only [stateAt]
    split_ifs
    · rw [applyAlice_norm (P.aliceU_unitary ⟨k, hk⟩ x), ih (Nat.le_of_succ_le hk)]
    · rw [applyBob_norm (P.bobU_unitary ⟨k, hk⟩ y), ih (Nat.le_of_succ_le hk)]

/-- The final state `P.finalState x y` has unit norm. -/
theorem finalState_norm (P : QuantumProtocol X Y Z) (x : X) (y : Y) :
    ‖P.finalState x y‖ = 1 :=
  P.stateAt_norm x y P.qubits le_rfl

/-- Every output probability is nonnegative. -/
theorem outProb_nonneg (P : QuantumProtocol X Y Z) (x : X) (y : Y) (z : Z) :
    0 ≤ P.outProb x y z :=
  (Complex.nonneg_iff.mp (P.outProbC_nonneg x y z)).1

/-- Output probabilities sum to `1`. -/
theorem sum_outProb_eq_one (P : QuantumProtocol X Y Z) (x : X) (y : Y) :
    ∑ z : Z, P.outProb x y z = 1 := by
  let ψ := P.finalState x y
  have hsum : ∑ z : Z, P.outProbC x y z = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    unfold outProbC
    rw [Finset.sum_comm]
    have hinner : ∀ a : P.HA,
        ∑ z : Z, ∑ bc₁ : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
          star (ψ.ofLp (a, bc₁.1, bc₁.2)) * P.meas y z bc₁ bc₂ * ψ.ofLp (a, bc₂.1, bc₂.2) =
        ∑ bc : P.HB × Bool, ((‖ψ.ofLp (a, bc.1, bc.2)‖ ^ 2 : ℝ) : ℂ) := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bc₁ _ => ?_
      rw [Finset.sum_comm]
      have hbc₂ : ∀ bc₂ : P.HB × Bool,
          ∑ z : Z, star (ψ.ofLp (a, bc₁.1, bc₁.2)) * P.meas y z bc₁ bc₂ *
            ψ.ofLp (a, bc₂.1, bc₂.2) =
          star (ψ.ofLp (a, bc₁.1, bc₁.2)) * (1 : Matrix (P.HB × Bool) (P.HB × Bool) ℂ) bc₁ bc₂ *
            ψ.ofLp (a, bc₂.1, bc₂.2) := by
        intro bc₂
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← Matrix.sum_apply, P.meas_sum_eq_one y]
      simp_rw [hbc₂]
      simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hstep : ∑ a : P.HA, ∑ z : Z, ∑ bc₁ : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
        star ((P.finalState x y).ofLp (a, bc₁.1, bc₁.2)) * P.meas y z bc₁ bc₂ *
          (P.finalState x y).ofLp (a, bc₂.1, bc₂.2) =
        ∑ a : P.HA, ∑ bc : P.HB × Bool, ((‖ψ.ofLp (a, bc.1, bc.2)‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun a _ => hinner a
    rw [hstep]
    have hnorm : ((‖ψ‖ ^ 2 : ℝ) : ℂ) =
        ∑ a : P.HA, ∑ bc : P.HB × Bool, ((‖ψ.ofLp (a, bc.1, bc.2)‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      simp only [Fintype.sum_prod_type]
    exact hnorm.symm
  have hre := congrArg Complex.re hsum
  simp only [Complex.re_sum, outProbC_eq_ofReal, Complex.ofReal_re] at hre
  rw [hre]
  simp only [ψ, P.finalState_norm x y, one_pow]

/-- Every output probability is at most `1`. -/
theorem outProb_le_one (P : QuantumProtocol X Y Z) (x : X) (y : Y) (z : Z) :
    P.outProb x y z ≤ 1 := by
  rw [← P.sum_outProb_eq_one x y]
  exact Finset.single_le_sum (fun w _ => P.outProb_nonneg x y w) (Finset.mem_univ z)

/-- For a Boolean quantum protocol, the two output probabilities sum to `1`. -/
theorem outProb_bool_add (P : QuantumProtocol X Y Bool) (x : X) (y : Y) :
    P.outProb x y false + P.outProb x y true = 1 := by
  have h := P.sum_outProb_eq_one x y
  rw [Fintype.sum_bool] at h
  linarith

/-- For a Boolean quantum protocol, the signed bias `outProb false - outProb true` lies in
`[-1, 1]`. -/
theorem abs_bias_le_one (P : QuantumProtocol X Y Bool) (x : X) (y : Y) :
    |P.outProb x y false - P.outProb x y true| ≤ 1 := by
  have h0 := P.outProb_nonneg x y false
  have h1 := P.outProb_nonneg x y true
  have hsum := P.outProb_bool_add x y
  rw [abs_le]
  constructor <;> linarith


/-! ### Zero-qubit uniform mixture with input comap and output relabelling -/

/-- Block-diagonal matrix on `Ω × α` with block `M ω` on index `ω`. -/
@[expose] def blockDiagMat {Ω α : Type*} [DecidableEq Ω] (M : Ω → Matrix α α ℂ) :
    Matrix (Ω × α) (Ω × α) ℂ :=
  fun p q => if p.1 = q.1 then M p.1 p.2 q.2 else 0

private theorem blockDiagMat_mul {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq Ω]
    (M N : Ω → Matrix α α ℂ) :
    blockDiagMat M * blockDiagMat N = blockDiagMat fun ω => M ω * N ω := by
  ext ⟨ω₁, a₁⟩ ⟨ω₂, a₂⟩
  simp only [Matrix.mul_apply, blockDiagMat, Fintype.sum_prod_type]
  by_cases h : ω₁ = ω₂
  · subst h
    simp only [↓reduceIte, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single ω₁]
    · simp only [↓reduceIte]
    · intro ω _ hne
      simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun ω _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases h1 : ω₁ = ω
    · subst h1; simp [h]
    · simp [h1]

private theorem blockDiagMat_conjTranspose {Ω α : Type*} [DecidableEq Ω]
    (M : Ω → Matrix α α ℂ) :
    (blockDiagMat M)ᴴ = blockDiagMat fun ω => (M ω)ᴴ := by
  ext ⟨ω₁, a₁⟩ ⟨ω₂, a₂⟩
  simp only [Matrix.conjTranspose_apply, blockDiagMat]
  by_cases h : ω₁ = ω₂
  · subst h; simp
  · have h' : ω₂ ≠ ω₁ := Ne.symm h
    simp [h, h']

private theorem blockDiagMat_one {Ω α : Type*} [DecidableEq Ω] [DecidableEq α] :
    blockDiagMat (fun _ : Ω => (1 : Matrix α α ℂ)) = 1 := by
  ext ⟨ω₁, a₁⟩ ⟨ω₂, a₂⟩
  by_cases h : ω₁ = ω₂
  · subst h
    simp [blockDiagMat, Matrix.one_apply]
  · simp [blockDiagMat, h]

/-- A block-diagonal matrix whose blocks are unitary is unitary. -/
theorem blockDiagMat_mem_unitaryGroup {Ω α : Type*} [Fintype Ω] [Fintype α]
    [DecidableEq Ω] [DecidableEq α] {M : Ω → Matrix α α ℂ}
    (hM : ∀ ω, M ω ∈ Matrix.unitaryGroup α ℂ) :
    blockDiagMat M ∈ Matrix.unitaryGroup (Ω × α) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    blockDiagMat_conjTranspose, blockDiagMat_mul]
  have h1 : (fun ω => (M ω)ᴴ * M ω) = fun _ => 1 := funext fun ω => by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp (hM ω)
  rw [h1, blockDiagMat_one]

private theorem blockDiagMat_posSemidef {Ω α : Type*} [Finite Ω] [Finite α] [DecidableEq Ω]
    {M : Ω → Matrix α α ℂ} (hM : ∀ ω, (M ω).PosSemidef) :
    (blockDiagMat M).PosSemidef := by
  have := Fintype.ofFinite Ω
  have := Fintype.ofFinite α
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, blockDiagMat_conjTranspose]
    congr 1
    funext ω
    exact (hM ω).isHermitian.eq
  · intro v
    have hsum : star v ⬝ᵥ (blockDiagMat M *ᵥ v) =
        ∑ ω : Ω, star (fun a => v (ω, a)) ⬝ᵥ (M ω *ᵥ fun a => v (ω, a)) := by
      simp only [dotProduct, Matrix.mulVec, blockDiagMat, Pi.star_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_eq_single ω]
      · simp only [↓reduceIte]
      · intro ω' _ hne
        simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    exact Finset.sum_nonneg fun ω _ => (hM ω).dotProduct_mulVec_nonneg fun a => v (ω, a)

/-- Reassociate `(Ω × A) × Bool ≃ Ω × (A × Bool)` on matrices. -/
@[expose] def assocBlockDiag {Ω A : Type*} [DecidableEq Ω]
    (M : Ω → Matrix (A × Bool) (A × Bool) ℂ) :
    Matrix ((Ω × A) × Bool) ((Ω × A) × Bool) ℂ :=
  fun p q => if p.1.1 = q.1.1 then M p.1.1 (p.1.2, p.2) (q.1.2, q.2) else 0

private theorem assocBlockDiag_mem_unitaryGroup {Ω A : Type*} [Fintype Ω] [Fintype A]
    [DecidableEq Ω] [DecidableEq A] {M : Ω → Matrix (A × Bool) (A × Bool) ℂ}
    (hM : ∀ ω, M ω ∈ Matrix.unitaryGroup (A × Bool) ℂ) :
    assocBlockDiag M ∈ Matrix.unitaryGroup ((Ω × A) × Bool) ℂ := by
  let e : (Ω × A) × Bool ≃ Ω × (A × Bool) := Equiv.prodAssoc Ω A Bool
  have hre : assocBlockDiag M = Matrix.reindex e.symm e.symm (blockDiagMat M) := by
    ext ⟨⟨ω₁, a₁⟩, c₁⟩ ⟨⟨ω₂, a₂⟩, c₂⟩
    rfl
  rw [hre]
  exact reindex_mem_unitaryGroup e.symm (blockDiagMat_mem_unitaryGroup hM)

private theorem assocBlockDiag_posSemidef {Ω A : Type*} [Finite Ω] [Finite A] [DecidableEq Ω]
    {M : Ω → Matrix (A × Bool) (A × Bool) ℂ} (hM : ∀ ω, (M ω).PosSemidef) :
    (assocBlockDiag M).PosSemidef := by
  let e : (Ω × A) × Bool ≃ Ω × (A × Bool) := Equiv.prodAssoc Ω A Bool
  have hre : assocBlockDiag M = (blockDiagMat M).submatrix e e := by
    ext ⟨⟨ω₁, a₁⟩, c₁⟩ ⟨⟨ω₂, a₂⟩, c₂⟩
    rfl
  rw [hre]
  exact (blockDiagMat_posSemidef hM).submatrix e

/-- Coherent uniform mixture of input-comapped copies of `Q` over a finite nonempty index type `Ω`,
with classical post-processing `g : Ω → Z → Z'`. Uses the same number of qubits `Q.qubits` via
prior entanglement `|Ω|^{-1/2} ∑_ω |ω⟩_A |ω⟩_B`. -/
@[expose] noncomputable def comapMixMap {X' Y' Z' : Type*} {Ω : Type} [Fintype Z'] [DecidableEq Z']
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (Q : QuantumProtocol X' Y' Z) (a : Ω → X → X') (b : Ω → Y → Y') (g : Ω → Z → Z') :
    QuantumProtocol X Y Z' where
  HA := Ω × Q.HA
  HB := Ω × Q.HB
  instFintypeHA := inferInstance
  instFintypeHB := inferInstance
  instDecEqHA := inferInstance
  instDecEqHB := inferInstance
  qubits := Q.qubits
  init := WithLp.toLp 2 fun p =>
    if p.1.1 = p.2.1 then
      ((Real.sqrt (Fintype.card Ω) : ℂ)⁻¹) * Q.init.ofLp (p.1.2, p.2.2)
    else 0
  init_norm := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : ∑ p : (Ω × Q.HA) × (Ω × Q.HB),
        ‖(if p.1.1 = p.2.1 then
            ((Real.sqrt (Fintype.card Ω) : ℂ)⁻¹) * Q.init.ofLp (p.1.2, p.2.2)
          else 0)‖ ^ 2 =
        ∑ _ω : Ω, (Fintype.card Ω : ℝ)⁻¹ * ‖Q.init‖ ^ 2 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single ω]
      · simp only [↓reduceIte, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hcard_pos.le,
          ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      · intro ω' _ hne
        simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp only [hsum, Q.init_norm, one_pow, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  speaker := Q.speaker
  aliceU t x := assocBlockDiag fun ω => Q.aliceU t (a ω x)
  bobU t y := assocBlockDiag fun ω => Q.bobU t (b ω y)
  aliceU_unitary t x := by
    exact assocBlockDiag_mem_unitaryGroup fun ω => Q.aliceU_unitary t (a ω x)
  bobU_unitary t y := by
    exact assocBlockDiag_mem_unitaryGroup fun ω => Q.bobU_unitary t (b ω y)
  meas y z' := assocBlockDiag fun ω =>
    ∑ z ∈ Finset.univ.filter (fun z => g ω z = z'), Q.meas (b ω y) z
  meas_posSemidef y z' := by
    exact assocBlockDiag_posSemidef fun ω =>
      posSemidef_sum fun z _ => Q.meas_posSemidef (b ω y) z
  meas_sum_eq_one y := by
    ext ⟨⟨ω₁, b₁⟩, c₁⟩ ⟨⟨ω₂, b₂⟩, c₂⟩
    simp only [Matrix.sum_apply, assocBlockDiag]
    by_cases h : ω₁ = ω₂
    · subst h
      simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
      have hpart : ∑ z' : Z', ∑ z ∈ Finset.univ.filter (fun z => g ω₁ z = z'),
          Q.meas (b ω₁ y) z (b₁, c₁) (b₂, c₂) =
          ∑ z : Z, Q.meas (b ω₁ y) z (b₁, c₁) (b₂, c₂) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := g ω₁) (fun _ _ => Finset.mem_univ _)]
      rw [hpart, ← Matrix.sum_apply, Q.meas_sum_eq_one (b ω₁ y)]
      simp [Matrix.one_apply]
    · simp [h]

/-- `comapMixMap` uses the exact same number of qubits as `Q`. -/
@[simp] theorem qubits_comapMixMap {X' Y' Z' : Type*} {Ω : Type} [Fintype Z'] [DecidableEq Z']
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (Q : QuantumProtocol X' Y' Z) (a : Ω → X → X') (b : Ω → Y → Y') (g : Ω → Z → Z') :
    (Q.comapMixMap a b g).qubits = Q.qubits := by
  rfl

private theorem stateAt_comapMixMap {X' Y' Z' : Type*} {Ω : Type} [Fintype Z'] [DecidableEq Z']
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (Q : QuantumProtocol X' Y' Z) (a : Ω → X → X') (b : Ω → Y → Y') (g : Ω → Z → Z')
    (x : X) (y : Y) (k : ℕ) (hk : k ≤ Q.qubits) (ω₁ : Ω) (a₀ : Q.HA) (ω₂ : Ω) (b₀ : Q.HB)
    (c : Bool) :
    ((Q.comapMixMap a b g).stateAt x y k hk).ofLp ((ω₁, a₀), (ω₂, b₀), c) =
      if ω₁ = ω₂ then
        ((Real.sqrt (Fintype.card Ω) : ℂ)⁻¹) * (Q.stateAt (a ω₁ x) (b ω₁ y) k hk).ofLp (a₀, b₀, c)
      else 0 := by
  induction k generalizing a₀ b₀ c with
  | zero =>
    simp only [stateAt, initState, comapMixMap, WithLp.ofLp_toLp]
    split_ifs <;> simp
  | succ k ih =>
    simp only [stateAt]
    change (if Q.speaker ⟨k, hk⟩ = false then
        applyAlice (assocBlockDiag fun ω => Q.aliceU ⟨k, hk⟩ (a ω x))
          ((Q.comapMixMap a b g).stateAt x y k (Nat.le_of_succ_le hk))
      else
        applyBob (assocBlockDiag fun ω => Q.bobU ⟨k, hk⟩ (b ω y))
          ((Q.comapMixMap a b g).stateAt x y k (Nat.le_of_succ_le hk))).ofLp
        ((ω₁, a₀), (ω₂, b₀), c) = _
    by_cases hsp : Q.speaker ⟨k, hk⟩ = false
    · simp only [hsp, ↓reduceIte, applyAlice, WithLp.ofLp_toLp, assocBlockDiag]
      change ∑ p : Ω × Q.HA, ∑ c' : Bool,
          (if ω₁ = p.1 then Q.aliceU ⟨k, hk⟩ (a ω₁ x) (a₀, c) (p.2, c') else 0) *
            ((Q.comapMixMap a b g).stateAt x y k (Nat.le_of_succ_le hk)).ofLp (p, (ω₂, b₀), c') = _
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ω₁]
      · simp only [↓reduceIte]
        have hstep : ∑ a' : Q.HA, ∑ c' : Bool,
            Q.aliceU ⟨k, hk⟩ (a ω₁ x) (a₀, c) (a', c') *
              ((Q.comapMixMap a b g).stateAt x y k (Nat.le_of_succ_le hk)).ofLp
                ((ω₁, a'), (ω₂, b₀), c') =
            ∑ a' : Q.HA, ∑ c' : Bool,
              Q.aliceU ⟨k, hk⟩ (a ω₁ x) (a₀, c) (a', c') *
                (if ω₁ = ω₂ then
                  ((Real.sqrt (Fintype.card Ω) : ℂ)⁻¹) *
                    (Q.stateAt (a ω₁ x) (b ω₁ y) k (Nat.le_of_succ_le hk)).ofLp (a', b₀, c')
                else 0) :=
          Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => by
            rw [ih (Nat.le_of_succ_le hk)]
        refine hstep.trans ?_
        by_cases hω : ω₁ = ω₂
        · subst hω
          simp only [↓reduceIte]
          have hpull : ∀ a' : Q.HA, ∑ c' : Bool,
              Q.aliceU ⟨k, hk⟩ (a ω₁ x) (a₀, c) (a', c') *
                ((Real.sqrt (Fintype.card Ω) : ℂ)⁻¹ *
                  (Q.stateAt (a ω₁ x) (b ω₁ y) k (Nat.le_of_succ_le hk)).ofLp (a', b₀, c')) =
              (Real.sqrt (Fintype.card Ω) : ℂ)⁻¹ * ∑ c' : Bool,
                Q.aliceU ⟨k, hk⟩ (a ω₁ x) (a₀, c) (a', c') *
                  (Q.stateAt (a ω₁ x) (b ω₁ y) k (Nat.le_of_succ_le hk)).ofLp (a', b₀, c') := by
            intro a'
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c' _ => by ring
          simp_rw [hpull, ← Finset.mul_sum]
        · simp [hω]
      · intro ω' _ hne
        simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hsp, Bool.true_eq_false, ↓reduceIte, applyBob, WithLp.ofLp_toLp, assocBlockDiag]
      change ∑ p : Ω × Q.HB, ∑ c' : Bool,
          (if ω₂ = p.1 then Q.bobU ⟨k, hk⟩ (b ω₂ y) (b₀, c) (p.2, c') else 0) *
            ((Q.comapMixMap a b g).stateAt x y k (Nat.le_of_succ_le hk)).ofLp ((ω₁, a₀), p, c') = _
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ω₂]
      · simp only [↓reduceIte]
        have hstep : ∑ b' : Q.HB, ∑ c' : Bool,
            Q.bobU ⟨k, hk⟩ (b ω₂ y) (b₀, c) (b', c') *
              ((Q.comapMixMap a b g).stateAt x y k (Nat.le_of_succ_le hk)).ofLp
                ((ω₁, a₀), (ω₂, b'), c') =
            ∑ b' : Q.HB, ∑ c' : Bool,
              Q.bobU ⟨k, hk⟩ (b ω₂ y) (b₀, c) (b', c') *
                (if ω₁ = ω₂ then
                  ((Real.sqrt (Fintype.card Ω) : ℂ)⁻¹) *
                    (Q.stateAt (a ω₁ x) (b ω₁ y) k (Nat.le_of_succ_le hk)).ofLp (a₀, b', c')
                else 0) :=
          Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => by
            rw [ih (Nat.le_of_succ_le hk)]
        refine hstep.trans ?_
        by_cases hω : ω₁ = ω₂
        · subst hω
          simp only [↓reduceIte]
          have hpull : ∀ b' : Q.HB, ∑ c' : Bool,
              Q.bobU ⟨k, hk⟩ (b ω₁ y) (b₀, c) (b', c') *
                ((Real.sqrt (Fintype.card Ω) : ℂ)⁻¹ *
                  (Q.stateAt (a ω₁ x) (b ω₁ y) k (Nat.le_of_succ_le hk)).ofLp (a₀, b', c')) =
              (Real.sqrt (Fintype.card Ω) : ℂ)⁻¹ * ∑ c' : Bool,
                Q.bobU ⟨k, hk⟩ (b ω₁ y) (b₀, c) (b', c') *
                  (Q.stateAt (a ω₁ x) (b ω₁ y) k (Nat.le_of_succ_le hk)).ofLp (a₀, b', c') := by
            intro b'
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c' _ => by ring
          simp_rw [hpull, ← Finset.mul_sum]
        · simp [hω]
      · intro ω' _ hne
        simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Exact output probability of `comapMixMap`: uniform average over `ω : Ω` of the aggregated
output probabilities of `Q` on `(a ω x, b ω y)`. -/
theorem outProb_comapMixMap {X' Y' Z' : Type*} {Ω : Type} [Fintype Z'] [DecidableEq Z']
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (Q : QuantumProtocol X' Y' Z) (a : Ω → X → X') (b : Ω → Y → Y') (g : Ω → Z → Z')
    (x : X) (y : Y) (z' : Z') :
    (Q.comapMixMap a b g).outProb x y z' =
      (Fintype.card Ω : ℝ)⁻¹ *
        ∑ ω : Ω, ∑ z ∈ Finset.univ.filter (fun z => g ω z = z'), Q.outProb (a ω x) (b ω y) z := by
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (Q.comapMixMap a b g).outProbC x y z' =
      ((Fintype.card Ω : ℝ)⁻¹ : ℂ) *
        ∑ ω : Ω, ∑ z ∈ Finset.univ.filter (fun z => g ω z = z'),
          Q.outProbC (a ω x) (b ω y) z := by
    unfold outProbC finalState
    change ∑ p : Ω × Q.HA, ∑ bc₁ : (Ω × Q.HB) × Bool, ∑ bc₂ : (Ω × Q.HB) × Bool,
      star (((Q.comapMixMap a b g).stateAt x y Q.qubits le_rfl).ofLp (p, bc₁.1, bc₁.2)) *
        assocBlockDiag (fun ω => ∑ z ∈ Finset.univ.filter (fun z => g ω z = z'),
          Q.meas (b ω y) z) bc₁ bc₂ *
        ((Q.comapMixMap a b g).stateAt x y Q.qubits le_rfl).ofLp (p, bc₂.1, bc₂.2) = _
    simp only [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hcollapse : ∀ a₀ : Q.HA,
        ∑ ω₁ : Ω, ∑ b₁ : Q.HB, ∑ c₁ : Bool, ∑ ω₂ : Ω, ∑ b₂ : Q.HB, ∑ c₂ : Bool,
          star (((Q.comapMixMap a b g).stateAt x y Q.qubits le_rfl).ofLp
            ((ω, a₀), (ω₁, b₁), c₁)) *
          assocBlockDiag (fun ω' => ∑ z ∈ Finset.univ.filter (fun z => g ω' z = z'),
            Q.meas (b ω' y) z) ((ω₁, b₁), c₁) ((ω₂, b₂), c₂) *
          ((Q.comapMixMap a b g).stateAt x y Q.qubits le_rfl).ofLp
            ((ω, a₀), (ω₂, b₂), c₂) =
        ((Fintype.card Ω : ℝ)⁻¹ : ℂ) *
          ∑ z ∈ Finset.univ.filter (fun z => g ω z = z'),
            ∑ b₁ : Q.HB, ∑ c₁ : Bool, ∑ b₂ : Q.HB, ∑ c₂ : Bool,
              star ((Q.stateAt (a ω x) (b ω y) Q.qubits le_rfl).ofLp (a₀, b₁, c₁)) *
                Q.meas (b ω y) z (b₁, c₁) (b₂, c₂) *
                (Q.stateAt (a ω x) (b ω y) Q.qubits le_rfl).ofLp (a₀, b₂, c₂) := by
      intro a₀
      rw [Finset.sum_eq_single ω]
      · rw [Finset.mul_sum]
        have hstep : ∀ b₁ : Q.HB, ∀ c₁ : Bool,
            ∑ ω₂ : Ω, ∑ b₂ : Q.HB, ∑ c₂ : Bool,
              star (((Q.comapMixMap a b g).stateAt x y Q.qubits le_rfl).ofLp
                ((ω, a₀), (ω, b₁), c₁)) *
              assocBlockDiag (fun ω' => ∑ z ∈ Finset.univ.filter (fun z => g ω' z = z'),
                Q.meas (b ω' y) z) ((ω, b₁), c₁) ((ω₂, b₂), c₂) *
              ((Q.comapMixMap a b g).stateAt x y Q.qubits le_rfl).ofLp
                ((ω, a₀), (ω₂, b₂), c₂) =
            ∑ z ∈ Finset.univ.filter (fun z => g ω z = z'),
              ((Fintype.card Ω : ℝ)⁻¹ : ℂ) *
                ∑ b₂ : Q.HB, ∑ c₂ : Bool,
                  star ((Q.stateAt (a ω x) (b ω y) Q.qubits le_rfl).ofLp (a₀, b₁, c₁)) *
                    Q.meas (b ω y) z (b₁, c₁) (b₂, c₂) *
                    (Q.stateAt (a ω x) (b ω y) Q.qubits le_rfl).ofLp (a₀, b₂, c₂) := by
          intro b₁ c₁
          rw [Finset.sum_eq_single ω]
          · simp only [stateAt_comapMixMap, ↓reduceIte, assocBlockDiag,
              Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
            have hswap : ∀ b₂ : Q.HB,
                ∑ c₂ : Bool, ∑ z ∈ Finset.univ.filter (fun z => g ω z = z'),
                  star (((Real.sqrt (Fintype.card Ω) : ℂ)⁻¹) *
                    (Q.stateAt (a ω x) (b ω y) Q.qubits le_rfl).ofLp (a₀, b₁, c₁)) *
                  Q.meas (b ω y) z (b₁, c₁) (b₂, c₂) *
                  (((Real.sqrt (Fintype.card Ω) : ℂ)⁻¹) *
                    (Q.stateAt (a ω x) (b ω y) Q.qubits le_rfl).ofLp (a₀, b₂, c₂)) =
                ∑ z ∈ Finset.univ.filter (fun z => g ω z = z'), ∑ c₂ : Bool,
                  star (((Real.sqrt (Fintype.card Ω) : ℂ)⁻¹) *
                    (Q.stateAt (a ω x) (b ω y) Q.qubits le_rfl).ofLp (a₀, b₁, c₁)) *
                  Q.meas (b ω y) z (b₁, c₁) (b₂, c₂) *
                  (((Real.sqrt (Fintype.card Ω) : ℂ)⁻¹) *
                    (Q.stateAt (a ω x) (b ω y) Q.qubits le_rfl).ofLp (a₀, b₂, c₂)) :=
              fun _ => Finset.sum_comm
            simp_rw [hswap]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            refine Finset.sum_congr rfl fun b₂ _ => ?_
            refine Finset.sum_congr rfl fun c₂ _ => ?_
            have hsq : star ((Real.sqrt (Fintype.card Ω) : ℂ)⁻¹) *
                ((Real.sqrt (Fintype.card Ω) : ℂ)⁻¹) = ((Fintype.card Ω : ℝ)⁻¹ : ℂ) := by
              rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
                ← Complex.ofReal_mul, Real.mul_self_sqrt hcard_pos.le]
            rw [star_mul, ← hsq]
            ring
          · intro ω₂ _ hne
            simp [assocBlockDiag, hne.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        simp_rw [hstep]
        have hswap2 : ∀ b₁ : Q.HB,
            ∑ c₁ : Bool, ∑ z ∈ Finset.univ.filter (fun z => g ω z = z'),
              ((Fintype.card Ω : ℝ)⁻¹ : ℂ) * ∑ b₂ : Q.HB, ∑ c₂ : Bool,
                star ((Q.stateAt (a ω x) (b ω y) Q.qubits le_rfl).ofLp (a₀, b₁, c₁)) *
                  Q.meas (b ω y) z (b₁, c₁) (b₂, c₂) *
                  (Q.stateAt (a ω x) (b ω y) Q.qubits le_rfl).ofLp (a₀, b₂, c₂) =
            ∑ z ∈ Finset.univ.filter (fun z => g ω z = z'), ∑ c₁ : Bool,
              ((Fintype.card Ω : ℝ)⁻¹ : ℂ) * ∑ b₂ : Q.HB, ∑ c₂ : Bool,
                star ((Q.stateAt (a ω x) (b ω y) Q.qubits le_rfl).ofLp (a₀, b₁, c₁)) *
                  Q.meas (b ω y) z (b₁, c₁) (b₂, c₂) *
                  (Q.stateAt (a ω x) (b ω y) Q.qubits le_rfl).ofLp (a₀, b₂, c₂) :=
          fun _ => Finset.sum_comm
        simp_rw [hswap2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp_rw [← Finset.mul_sum]
      · intro ω₁ _ hne
        simp [stateAt_comapMixMap, hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hcollapse, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  have hre := congrArg Complex.re hc
  simp only [outProbC_eq_ofReal, ← Complex.ofReal_sum, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact hre

end QuantumProtocol

end CslibFrontier.Communication
