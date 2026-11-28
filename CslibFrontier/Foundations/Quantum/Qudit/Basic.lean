module

public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Qudit State Spaces, Layered Parallel Circuits, Elementary Gates, and GHZ Bases

This module defines the `n`-qudit Hilbert space `Qudits d n = EuclideanSpace ℂ (Fin n → ZMod d)`,
wire-placed unitary gates, parallel layers of wire-disjoint gates, depth- and size-tracked layered
qudit circuits, standard elementary and unbounded-fan-in qudit gates (`shiftX`, `rotZ`, `genRotZ`,
`fourierGate`, `sumGate`, `sumInvGate`, `ctrlGenRotZ`, `ctrlRotZ`, `multiCtrlGate`, `fanoutGate`,
`qModGate`), Fourier duality between `qMOD_p` and `fanout_p`, and the orthonormal qudit X- and
qudit-GHZ X-bases.

## Main definitions

* `CslibFrontier.Foundations.Quantum.Qudit.Qudits`, `QuditGate`, `PlacedQuditGate`, `QuditLayer`,
  `QuditCircuit`: qudit registers, wire placement, parallel layers, and layered circuits.
* `CslibFrontier.Foundations.Quantum.Qudit.fourierTensor`, `fourierLayer`, `fanoutGate`,
  `qModGate`, `multiCtrlGate`: tensor Fourier transforms and unbounded-fan-in qudit gates.
* `CslibFrontier.Foundations.Quantum.Qudit.quditXBasis`, `quditGHZState`: orthogonal X-basis and
  GHZ X-basis states.

## Main results

* `CslibFrontier.Foundations.Quantum.Qudit.fourier_conj_qModInv_eq_fanout` and
  `fourier_conj_fanoutInv_eq_qMod`: exact Fourier duality between modular sum and fanout gates.
* `CslibFrontier.Foundations.Quantum.Qudit.inner_quditXBasis` and `inner_quditGHZState`:
  orthonormality of the qudit X-basis and qudit-GHZ X-basis.
* `CslibFrontier.Foundations.Quantum.Qudit.fourierTensor_quditGHZState`: tensor Fourier transform
  of a GHZ X-basis state yields the uniform superposition over strings of fixed modular sum.
-/

public section

namespace CslibFrontier.Foundations.Quantum.Qudit

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexInnerProductSpace Real

/-! ### Qudit state space and unitary placement -/

/-- The `n`-qudit state space `ℂ^{(Fin n → ZMod d)}` with computational basis indexed by
`Fin n → ZMod d`. -/
abbrev Qudits (d n : ℕ) := EuclideanSpace ℂ (Fin n → ZMod d)

/-- A unitary quantum gate acting on `k` qudits of local dimension `d`. -/
abbrev QuditGate (d k : ℕ) [NeZero d] := Matrix.unitaryGroup (Fin k → ZMod d) ℂ

/-- A unitary matrix on a finite computational basis, viewed as a linear isometric equivalence. -/
noncomputable def quditUnitaryEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  Unitary.linearIsometryEquiv
    ⟨Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (U : Matrix ι ι ℂ), Unitary.map_mem _ U.2⟩

@[simp] theorem quditUnitaryEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (quditUnitaryEquiv U ψ).ofLp = (U : Matrix ι ι ℂ) *ᵥ ψ.ofLp := by
  rfl

theorem quditUnitaryEquiv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    quditUnitaryEquiv (U * V) ψ = quditUnitaryEquiv U (quditUnitaryEquiv V ψ) := by
  ext y
  simp [Matrix.mulVec_mulVec]

@[simp] theorem quditUnitaryEquiv_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) :
    quditUnitaryEquiv (1 : Matrix.unitaryGroup ι ℂ) ψ = ψ := by
  ext y
  simp

theorem quditUnitaryEquiv_ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (x y : ι) :
    (quditUnitaryEquiv U (ket x)).ofLp y = (U : Matrix ι ι ℂ) y x := by
  simp [mulVec, dotProduct]

/-- Splitting a qudit register `Fin n → ZMod d` along an ordered subset of wires `A : Fin k ↪ Fin n`
into the coordinates on `A` and those off `A`. -/
noncomputable def splitQuditEquiv {d k n : ℕ} (A : Fin k ↪ Fin n) :
    (Fin n → ZMod d) ≃ (Fin k → ZMod d) × ({j : Fin n // ¬∃ i, A i = j} → ZMod d) :=
  (Equiv.piEquivPiSubtypeProd (fun j => ∃ i, A i = j) fun _ => ZMod d).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective A A.injective).symm (Equiv.refl _))
      (Equiv.refl _))

@[simp] theorem splitQuditEquiv_apply_fst {d k n : ℕ} (A : Fin k ↪ Fin n) (x : Fin n → ZMod d) :
    (splitQuditEquiv A x).1 = x ∘ A := by
  rfl

@[simp] theorem splitQuditEquiv_apply_snd {d k n : ℕ} (A : Fin k ↪ Fin n) (x : Fin n → ZMod d) :
    (splitQuditEquiv A x).2 = fun j => x j.1 := by
  rfl

/-- Placing a `k`-qudit gate onto wires `A : Fin k ↪ Fin n` of an `n`-qudit register. -/
noncomputable def placeQudit {d k n : ℕ} [NeZero d] (A : Fin k ↪ Fin n) :
    QuditGate d k →* QuditGate d n where
  toFun U :=
    ⟨((U : Matrix _ _ ℂ) ⊗ₖ
        (1 : Matrix ({j : Fin n // ¬∃ i, A i = j} → ZMod d) _ ℂ)).submatrix
        (splitQuditEquiv A) (splitQuditEquiv A),
      Matrix.submatrix_equiv_mem_unitary.mpr (Matrix.kronecker_mem_unitary U.2 (one_mem _))⟩
  map_one' := Subtype.ext <| by simp [Matrix.submatrix_one_equiv]
  map_mul' U V := Subtype.ext <| by
    simp only [Submonoid.coe_mul, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, mul_one]

theorem placeQudit_apply {d k n : ℕ} [NeZero d] (A : Fin k ↪ Fin n) (U : QuditGate d k)
    (y x : Fin n → ZMod d) :
    (placeQudit A U : Matrix _ _ ℂ) y x =
      if ∀ j, (¬∃ i, A i = j) → y j = x j then
        (U : Matrix _ _ ℂ) (y ∘ A) (x ∘ A)
      else 0 := by
  simp only [placeQudit, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, splitQuditEquiv_apply_fst, splitQuditEquiv_apply_snd,
    Matrix.one_apply, funext_iff, Subtype.forall]
  split_ifs <;> simp

theorem placeQudit_trans {d k n m : ℕ} [NeZero d] (A : Fin k ↪ Fin n) (e : Fin n ↪ Fin m)
    (U : QuditGate d k) :
    placeQudit (A.trans e) U = placeQudit e (placeQudit A U) := by
  apply Subtype.ext
  ext y x
  rw [placeQudit_apply, placeQudit_apply]
  have hiff :
      ((∀ j : Fin m, (¬∃ r : Fin n, e r = j) → y j = x j) ∧
        ∀ r : Fin n, (¬∃ i : Fin k, A i = r) → y (e r) = x (e r)) ↔
      (∀ j : Fin m, (¬∃ i : Fin k, e (A i) = j) → y j = x j) := by
    constructor
    · rintro ⟨h1, h2⟩ j hj
      by_cases hmem : ∃ r : Fin n, e r = j
      · obtain ⟨r, rfl⟩ := hmem
        exact h2 r fun ⟨i, hi⟩ => hj ⟨i, congrArg e hi⟩
      · exact h1 j hmem
    · intro h
      refine ⟨fun j hj => h j fun ⟨i, hi⟩ => hj ⟨A i, hi⟩,
        fun r hr => h (e r) fun ⟨i, hi⟩ => hr ⟨i, e.injective hi⟩⟩
  by_cases hcond : ∀ j : Fin m, (¬∃ i : Fin k, (A.trans e) i = j) → y j = x j
  · have h1 := hiff.mpr (by simpa using hcond)
    rw [ite_eq_left hcond, ite_eq_left h1.1, placeQudit_apply]
    have h2 : ∀ r : Fin n, (¬∃ i : Fin k, A i = r) → (y ∘ e) r = (x ∘ e) r := h1.2
    rw [ite_eq_left h2]
    rfl
  · rw [ite_eq_right hcond]
    by_cases h1 : ∀ j : Fin m, (¬∃ r : Fin n, e r = j) → y j = x j
    · rw [ite_eq_left h1, placeQudit_apply]
      have h2 : ¬∀ r : Fin n, (¬∃ i : Fin k, A i = r) → (y ∘ e) r = (x ∘ e) r := fun hc =>
        hcond (by simpa using hiff.mp ⟨h1, hc⟩)
      rw [ite_eq_right h2]
    · rw [ite_eq_right h1]

/-- A qudit gate placed on an ordered tuple of distinct wires of an `n`-qudit register. -/
structure PlacedQuditGate (d n : ℕ) [NeZero d] where
  /-- Number of qudits acted upon by the gate. -/
  arity : ℕ
  /-- The unitary gate on `arity` qudits. -/
  gate : QuditGate d arity
  /-- Distinct wires of the `n`-qudit register on which the gate acts. -/
  wires : Fin arity ↪ Fin n

namespace PlacedQuditGate

variable {d n : ℕ} [NeZero d]

/-- The set of wires touched by a placed qudit gate. -/
def wireSet (g : PlacedQuditGate d n) : Finset (Fin n) :=
  Finset.univ.image g.wires

/-- The full-register unitary of a placed qudit gate. -/
noncomputable def matrix (g : PlacedQuditGate d n) : QuditGate d n :=
  placeQudit g.wires g.gate

/-- The action of a placed qudit gate on `Qudits d n`. -/
noncomputable def eval (g : PlacedQuditGate d n) : Qudits d n ≃ₗᵢ[ℂ] Qudits d n :=
  quditUnitaryEquiv g.matrix

/-- The unitary inverse of a placed qudit gate. -/
@[expose] noncomputable def inv (g : PlacedQuditGate d n) : PlacedQuditGate d n :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

@[simp] theorem wireSet_inv (g : PlacedQuditGate d n) : g.inv.wireSet = g.wireSet := by
  rfl

@[simp] theorem matrix_inv (g : PlacedQuditGate d n) : g.inv.matrix = g.matrix⁻¹ := by
  change placeQudit g.wires g.gate⁻¹ = (placeQudit g.wires g.gate)⁻¹
  exact map_inv (placeQudit g.wires) g.gate

theorem mem_wireSet (g : PlacedQuditGate d n) (w : Fin n) :
    w ∈ g.wireSet ↔ ∃ i, g.wires i = w := by
  simp [wireSet]

@[simp] theorem matrix_mk (k : ℕ) (U : QuditGate d k) (A : Fin k ↪ Fin n) :
    (⟨k, U, A⟩ : PlacedQuditGate d n).matrix = placeQudit A U := by rfl

theorem matrix_eq_placeQudit (g : PlacedQuditGate d n) : g.matrix = placeQudit g.wires g.gate := by
  rfl

theorem matrix_apply (g : PlacedQuditGate d n) (y x : Fin n → ZMod d) :
    (g.matrix : Matrix _ _ ℂ) y x =
      if ∀ j, (¬∃ i, g.wires i = j) → y j = x j then
        (g.gate : Matrix _ _ ℂ) (y ∘ g.wires) (x ∘ g.wires)
      else 0 :=
  placeQudit_apply g.wires g.gate y x

/-- Relabeling the wires of a placed qudit gate along an embedding `e : Fin n ↪ Fin m`. -/
@[expose] def embed {m : ℕ} (e : Fin n ↪ Fin m) (g : PlacedQuditGate d n) : PlacedQuditGate d m :=
  ⟨g.arity, g.gate, g.wires.trans e⟩

@[simp] theorem arity_embed {m : ℕ} (e : Fin n ↪ Fin m) (g : PlacedQuditGate d n) :
    (g.embed e).arity = g.arity := by rfl

@[simp] theorem sigma_embed {m : ℕ} (e : Fin n ↪ Fin m) (g : PlacedQuditGate d n) :
    (⟨(g.embed e).arity, (g.embed e).gate⟩ : Σ k, QuditGate d k) = ⟨g.arity, g.gate⟩ := by rfl

theorem wireSet_embed {m : ℕ} (e : Fin n ↪ Fin m) (g : PlacedQuditGate d n) :
    (g.embed e).wireSet = g.wireSet.image e := by
  ext j
  simp only [wireSet, embed, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, _, rfl⟩; exact ⟨g.wires a, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, Finset.mem_univ a, rfl⟩

theorem matrix_embed {m : ℕ} (e : Fin n ↪ Fin m) (g : PlacedQuditGate d n) :
    (g.embed e).matrix = placeQudit e g.matrix :=
  placeQudit_trans g.wires e g.gate

end PlacedQuditGate

/-- Two placed gates on disjoint wire sets commute. -/
theorem placeQudit_comm_of_disjoint {d k₁ k₂ n : ℕ} [NeZero d]
    {A : Fin k₁ ↪ Fin n} {B : Fin k₂ ↪ Fin n}
    (hdisj : ∀ i₁ i₂, A i₁ ≠ B i₂) (U : QuditGate d k₁) (V : QuditGate d k₂) :
    placeQudit A U * placeQudit B V = placeQudit B V * placeQudit A U := by
  classical
  have hmul : ∀ {k₁ k₂ : ℕ} (A : Fin k₁ ↪ Fin n) (B : Fin k₂ ↪ Fin n),
      (∀ i₁ i₂, A i₁ ≠ B i₂) → ∀ (U : QuditGate d k₁) (V : QuditGate d k₂)
        (y x : Fin n → ZMod d),
      ((placeQudit A U * placeQudit B V : QuditGate d n) : Matrix _ _ ℂ) y x =
        if ∀ j, (¬∃ i, A i = j) → (¬∃ i, B i = j) → y j = x j then
          (U : Matrix _ _ ℂ) (y ∘ A) (x ∘ A) * (V : Matrix _ _ ℂ) (y ∘ B) (x ∘ B)
        else 0 := by
    intro k₁ k₂ A B hd U V y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, placeQudit_apply]
    let z0 : Fin n → ZMod d := fun j => if ∃ i, B i = j then y j else x j
    by_cases hxy : ∀ j, (¬∃ i, A i = j) → (¬∃ i, B i = j) → y j = x j
    · rw [ite_eq_left hxy]
      rw [Finset.sum_eq_single z0]
      · have hzA : ∀ j, (¬∃ i, A i = j) → y j = z0 j := by
          intro j hjA
          dsimp only [z0]
          split_ifs with hjB
          · rfl
          · exact hxy j hjA hjB
        have hzB : ∀ j, (¬∃ i, B i = j) → z0 j = x j := by
          intro j hjB
          simp [z0, hjB]
        have hcompA : z0 ∘ A = x ∘ A := by
          funext i
          have hnoB : ¬∃ i₂, B i₂ = A i := fun ⟨i₂, hi₂⟩ => hd i i₂ hi₂.symm
          simp [z0, hnoB]
        have hcompB : z0 ∘ B = y ∘ B := by
          funext i
          simp [z0]
        rw [ite_eq_left hzA, ite_eq_left hzB, hcompA, hcompB]
      · intro z _ hz
        by_cases hA : ∀ j, (¬∃ i, A i = j) → y j = z j
        · by_cases hB : ∀ j, (¬∃ i, B i = j) → z j = x j
          · exfalso
            apply hz
            funext j
            dsimp only [z0]
            split_ifs with hjB
            · obtain ⟨i₂, rfl⟩ := hjB
              exact (hA (B i₂) fun ⟨i₁, hi₁⟩ => hd i₁ i₂ hi₁).symm
            · exact hB j hjB
          · rw [ite_eq_right hB, mul_zero]
        · rw [ite_eq_right hA, zero_mul]
      · intro h; exact (h (mem_univ z0)).elim
    · rw [ite_eq_right hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hA : ∀ j, (¬∃ i, A i = j) → y j = z j
      · by_cases hB : ∀ j, (¬∃ i, B i = j) → z j = x j
        · exfalso
          exact hxy fun j hjA hjB => (hA j hjA).trans (hB j hjB)
        · rw [ite_eq_right hB, mul_zero]
      · rw [ite_eq_right hA, zero_mul]
  apply Subtype.ext
  ext y x
  rw [hmul A B hdisj U V y x, hmul B A (fun i₂ i₁ h => hdisj i₁ i₂ h.symm) V U y x]
  have hiff : (∀ j, (¬∃ i, A i = j) → (¬∃ i, B i = j) → y j = x j) ↔
      (∀ j, (¬∃ i, B i = j) → (¬∃ i, A i = j) → y j = x j) :=
    ⟨fun h j hB hA => h j hA hB, fun h j hA hB => h j hB hA⟩
  by_cases ha : ∀ j, (¬∃ i, A i = j) → (¬∃ i, B i = j) → y j = x j
  · rw [ite_eq_left ha, ite_eq_left (hiff.mp ha), mul_comm]
  · rw [ite_eq_right ha, ite_eq_right (mt hiff.mpr ha)]

/-! ### Parallel layers and depth-tracked qudit circuits -/

/-- A parallel layer of qudit gates acting on pairwise-disjoint wire sets. -/
structure QuditLayer (d n : ℕ) [NeZero d] where
  /-- The list of gates executed simultaneously in this layer. -/
  gates : List (PlacedQuditGate d n)
  /-- Pairwise wire disjointness among all gates in the layer. -/
  disjoint : gates.Pairwise fun g₁ g₂ => Disjoint g₁.wireSet g₂.wireSet

namespace QuditLayer

variable {d n : ℕ} [NeZero d]

/-- The number of gates in a layer. -/
def size (L : QuditLayer d n) : ℕ := L.gates.length

/-- The empty parallel layer (identity). -/
def empty : QuditLayer d n := ⟨[], List.Pairwise.nil⟩

@[simp] theorem gates_empty : (empty : QuditLayer d n).gates = [] := by rfl
@[simp] theorem size_empty : (empty : QuditLayer d n).size = 0 := by rfl

/-- A layer consisting of a single placed gate. -/
def singleton (g : PlacedQuditGate d n) : QuditLayer d n :=
  ⟨[g], List.pairwise_singleton _ _⟩

/-- The product unitary of all gates in a layer (first gate applied first). -/
noncomputable def matrixAux : List (PlacedQuditGate d n) → QuditGate d n
  | [] => 1
  | g :: gs => matrixAux gs * g.matrix

@[simp] theorem matrixAux_nil : matrixAux ([] : List (PlacedQuditGate d n)) = 1 := by rfl

@[simp] theorem matrixAux_cons (g : PlacedQuditGate d n) (gs : List (PlacedQuditGate d n)) :
    matrixAux (g :: gs) = matrixAux gs * g.matrix := by rfl

theorem matrixAux_append (gs₁ gs₂ : List (PlacedQuditGate d n)) :
    matrixAux (gs₁ ++ gs₂) = matrixAux gs₂ * matrixAux gs₁ := by
  induction gs₁ with
  | nil => simp
  | cons g gs₁ ih => simp [ih, mul_assoc]

/-- The unitary of a parallel layer. -/
noncomputable def matrix (L : QuditLayer d n) : QuditGate d n :=
  matrixAux L.gates

/-- The linear isometric action of a parallel layer. -/
noncomputable def eval (L : QuditLayer d n) : Qudits d n ≃ₗᵢ[ℂ] Qudits d n :=
  quditUnitaryEquiv L.matrix

@[simp] theorem size_mk (gs : List (PlacedQuditGate d n))
    (h : gs.Pairwise fun g₁ g₂ => Disjoint g₁.wireSet g₂.wireSet) :
    (⟨gs, h⟩ : QuditLayer d n).size = gs.length := by rfl

@[simp] theorem size_singleton (g : PlacedQuditGate d n) : (singleton g).size = 1 := by rfl

@[simp] theorem gates_singleton (g : PlacedQuditGate d n) : (singleton g).gates = [g] := by rfl

@[simp] theorem matrix_singleton (g : PlacedQuditGate d n) :
    (singleton g).matrix = g.matrix := by simp [matrix, singleton]
@[simp] theorem matrix_empty : (empty : QuditLayer d n).matrix = 1 := by rfl
theorem matrix_eq_matrixAux (L : QuditLayer d n) : L.matrix = matrixAux L.gates := by rfl
theorem size_eq_length (L : QuditLayer d n) : L.size = L.gates.length := by rfl
theorem eval_apply (L : QuditLayer d n) (ψ : Qudits d n) :
    L.eval ψ = quditUnitaryEquiv L.matrix ψ := by rfl

/-- The inverse of a parallel layer, obtained by reversing and inverting each gate. -/
noncomputable def inv (L : QuditLayer d n) : QuditLayer d n where
  gates := L.gates.reverse.map PlacedQuditGate.inv
  disjoint := by
    rw [List.pairwise_map]
    exact List.pairwise_reverse.mpr <| L.disjoint.imp fun h => by
      simpa [PlacedQuditGate.wireSet_inv] using h.symm

private theorem matrixAux_inv_mul (gs : List (PlacedQuditGate d n)) :
    matrixAux (gs.reverse.map PlacedQuditGate.inv) * matrixAux gs = 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.reverse_cons, List.map_append, matrixAux_append]
    simp only [List.map_cons, List.map_nil, matrixAux_cons, matrixAux_nil, one_mul,
      PlacedQuditGate.matrix_inv]
    calc g.matrix⁻¹ * matrixAux (gs.reverse.map PlacedQuditGate.inv) *
            (matrixAux gs * g.matrix)
        = g.matrix⁻¹ * (matrixAux (gs.reverse.map PlacedQuditGate.inv) *
            matrixAux gs) * g.matrix := by group
      _ = g.matrix⁻¹ * 1 * g.matrix := by rw [ih]
      _ = 1 := by simp

@[simp] theorem matrix_inv (L : QuditLayer d n) : L.inv.matrix = L.matrix⁻¹ :=
  eq_inv_of_mul_eq_one_left (matrixAux_inv_mul L.gates)
@[simp] theorem gates_inv (L : QuditLayer d n) :
    L.inv.gates = L.gates.reverse.map PlacedQuditGate.inv := by rfl

/-- Embed a layer on `n` qudits into an `m`-qudit register along an injection `e`. -/
def embed {m : ℕ} (e : Fin n ↪ Fin m) (L : QuditLayer d n) : QuditLayer d m where
  gates := L.gates.map (PlacedQuditGate.embed e)
  disjoint := by
    rw [List.pairwise_map]
    exact L.disjoint.imp fun h => by
      rw [PlacedQuditGate.wireSet_embed, PlacedQuditGate.wireSet_embed, Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hw2
      have := e.injective hab
      subst this
      exact Finset.disjoint_left.mp h ha hb

@[simp] theorem gates_embed {m : ℕ} (e : Fin n ↪ Fin m) (L : QuditLayer d n) :
    (L.embed e).gates = L.gates.map (PlacedQuditGate.embed e) := by rfl

@[simp] theorem size_embed {m : ℕ} (e : Fin n ↪ Fin m) (L : QuditLayer d n) :
    (L.embed e).size = L.size := by simp [size, embed]

theorem matrix_embed {m : ℕ} (e : Fin n ↪ Fin m) (L : QuditLayer d n) :
    (L.embed e).matrix = placeQudit e L.matrix := by
  have haux : ∀ gs : List (PlacedQuditGate d n),
      matrixAux (gs.map (PlacedQuditGate.embed e)) = placeQudit e (matrixAux gs) := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, matrixAux_cons, ih, PlacedQuditGate.matrix_embed, map_mul]
  exact haux L.gates

/-- Merge two layers acting on disjoint wire sets into a single parallel layer. -/
def merge (L₁ L₂ : QuditLayer d n)
    (h : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, Disjoint g₁.wireSet g₂.wireSet) :
    QuditLayer d n where
  gates := L₁.gates ++ L₂.gates
  disjoint := List.pairwise_append.mpr ⟨L₁.disjoint, L₂.disjoint, h⟩

@[simp] theorem matrix_merge (L₁ L₂ : QuditLayer d n)
    (h : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, Disjoint g₁.wireSet g₂.wireSet) :
    (L₁.merge L₂ h).matrix = L₂.matrix * L₁.matrix := matrixAux_append L₁.gates L₂.gates
@[simp] theorem gates_merge (L₁ L₂ : QuditLayer d n)
    (h : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, Disjoint g₁.wireSet g₂.wireSet) :
    (L₁.merge L₂ h).gates = L₁.gates ++ L₂.gates := by rfl

end QuditLayer

/-- A layered unitary qudit circuit on `n` qudits of dimension `d`. Its `depth` is the number of
parallel layers and its `size` is the total number of gates. -/
abbrev QuditCircuit (d n : ℕ) [NeZero d] := List (QuditLayer d n)

namespace QuditCircuit

variable {d n : ℕ} [NeZero d]

/-- The parallel depth of a layered qudit circuit. -/
def depth (C : QuditCircuit d n) : ℕ := C.length

/-- The total gate count of a layered qudit circuit. -/
def size (C : QuditCircuit d n) : ℕ := (C.map QuditLayer.size).sum

/-- The product unitary of a layered qudit circuit (first layer applied first). -/
noncomputable def matrix : QuditCircuit d n → QuditGate d n
  | [] => 1
  | L :: C => matrix C * L.matrix

@[simp] theorem matrix_nil : matrix ([] : QuditCircuit d n) = 1 := by rfl

@[simp] theorem matrix_cons (L : QuditLayer d n) (C : QuditCircuit d n) :
    matrix (L :: C) = matrix C * L.matrix := by rfl

@[simp] theorem matrix_append (C D : QuditCircuit d n) :
    matrix (C ++ D) = matrix D * matrix C := by
  induction C with
  | nil => simp
  | cons L C ih => simp [ih, mul_assoc]

/-- The linear isometric action of a layered qudit circuit on `Qudits d n`. -/
noncomputable def eval (C : QuditCircuit d n) : Qudits d n ≃ₗᵢ[ℂ] Qudits d n :=
  quditUnitaryEquiv (matrix C)

@[simp] theorem eval_nil (ψ : Qudits d n) : eval ([] : QuditCircuit d n) ψ = ψ := by
  simp [eval]

@[simp] theorem eval_cons (L : QuditLayer d n) (C : QuditCircuit d n) (ψ : Qudits d n) :
    eval (L :: C) ψ = eval C (L.eval ψ) := by
  simp [eval, QuditLayer.eval, quditUnitaryEquiv_mul]

@[simp] theorem eval_append (C D : QuditCircuit d n) (ψ : Qudits d n) :
    eval (C ++ D) ψ = eval D (eval C ψ) := by
  simp [eval, quditUnitaryEquiv_mul]

/-- The exact inverse circuit of `C`, preserving depth and size. -/
noncomputable def inv (C : QuditCircuit d n) : QuditCircuit d n :=
  C.reverse.map QuditLayer.inv

@[simp] theorem depth_inv (C : QuditCircuit d n) : C.inv.depth = C.depth := by
  simp [inv, depth]

@[simp] theorem matrix_inv (C : QuditCircuit d n) : C.inv.matrix = (matrix C)⁻¹ := by
  induction C with
  | nil => simp [inv]
  | cons L C ih =>
    simp only [inv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      matrix_append, matrix_cons, matrix_nil, one_mul, QuditLayer.matrix_inv]
    rw [show matrix (C.reverse.map QuditLayer.inv) = (matrix C)⁻¹ from ih]
    group

@[simp] theorem eval_inv_eval (C : QuditCircuit d n) (ψ : Qudits d n) :
    eval C.inv (eval C ψ) = ψ := by
  rw [← eval_append]
  simp [eval]

@[simp] theorem eval_eval_inv (C : QuditCircuit d n) (ψ : Qudits d n) :
    eval C (eval C.inv ψ) = ψ := by
  rw [← eval_append]
  simp [eval]

/-- A circuit uses only gates from a gate set `B`. -/
@[expose] def IsOver (B : Set (Σ k, QuditGate d k)) (C : QuditCircuit d n) : Prop :=
  ∀ L ∈ C, ∀ g ∈ L.gates, (⟨g.arity, g.gate⟩ : Σ k, QuditGate d k) ∈ B

theorem IsOver.append {B : Set (Σ k, QuditGate d k)} {C D : QuditCircuit d n}
    (hC : C.IsOver B) (hD : D.IsOver B) : (C ++ D).IsOver B := fun L hL =>
  (List.mem_append.mp hL).elim (hC L) (hD L)

/-- Build a depth-1 circuit from a single layer. -/
def ofLayer (L : QuditLayer d n) : QuditCircuit d n := [L]

@[simp] theorem depth_nil : depth ([] : QuditCircuit d n) = 0 := by rfl
@[simp] theorem depth_cons (L : QuditLayer d n) (C : QuditCircuit d n) :
    depth (L :: C) = C.depth + 1 := by rfl
@[simp] theorem depth_append (C D : QuditCircuit d n) :
    depth (C ++ D) = C.depth + D.depth := List.length_append
@[simp] theorem depth_ofLayer (L : QuditLayer d n) : (ofLayer L).depth = 1 := by rfl
@[simp] theorem size_nil : size ([] : QuditCircuit d n) = 0 := by rfl
@[simp] theorem size_cons (L : QuditLayer d n) (C : QuditCircuit d n) :
    size (L :: C) = L.size + C.size := by rfl
@[simp] theorem size_append (C D : QuditCircuit d n) :
    size (C ++ D) = C.size + D.size := by simp [size]
@[simp] theorem size_ofLayer (L : QuditLayer d n) : (ofLayer L).size = L.size := by
  simp [size, ofLayer]
@[simp] theorem matrix_ofLayer (L : QuditLayer d n) : (ofLayer L).matrix = L.matrix := by
  simp [ofLayer]
@[simp] theorem eval_ofLayer (L : QuditLayer d n) (ψ : Qudits d n) :
    (ofLayer L).eval ψ = L.eval ψ := by simp [ofLayer]
theorem eval_apply (C : QuditCircuit d n) (ψ : Qudits d n) :
    C.eval ψ = quditUnitaryEquiv C.matrix ψ := by rfl
theorem depth_eq_length (C : QuditCircuit d n) : C.depth = C.length := by rfl
theorem inv_eq_map (C : QuditCircuit d n) : C.inv = C.reverse.map QuditLayer.inv := by rfl

theorem IsOver.nil {B : Set (Σ k, QuditGate d k)} : IsOver B ([] : QuditCircuit d n) :=
  fun _ h => (List.not_mem_nil h).elim

theorem IsOver.cons {B : Set (Σ k, QuditGate d k)} {L : QuditLayer d n} {C : QuditCircuit d n}
    (hL : ∀ g ∈ L.gates, (⟨g.arity, g.gate⟩ : Σ k, QuditGate d k) ∈ B) (hC : C.IsOver B) :
    IsOver B (L :: C) := fun L' hL' =>
  (List.mem_cons.mp hL').elim (fun h => h ▸ hL) (hC L')

theorem IsOver.ofLayer {B : Set (Σ k, QuditGate d k)} {L : QuditLayer d n}
    (h : ∀ g ∈ L.gates, (⟨g.arity, g.gate⟩ : Σ k, QuditGate d k) ∈ B) :
    (ofLayer L).IsOver B :=
  fun _ hL' => List.mem_singleton.mp hL' ▸ h

/-- Embed a circuit on `n` qudits into an `m`-qudit register along an injection `e`. -/
def embed {m : ℕ} (e : Fin n ↪ Fin m) (C : QuditCircuit d n) : QuditCircuit d m :=
  C.map (QuditLayer.embed e)

theorem embed_eq_map {m : ℕ} (e : Fin n ↪ Fin m) (C : QuditCircuit d n) :
    C.embed e = C.map (QuditLayer.embed e) := by rfl

@[simp] theorem depth_embed {m : ℕ} (e : Fin n ↪ Fin m) (C : QuditCircuit d n) :
    (C.embed e).depth = C.depth := by
  simp [embed, depth]

theorem matrix_embed {m : ℕ} (e : Fin n ↪ Fin m) (C : QuditCircuit d n) :
    (C.embed e).matrix = placeQudit e C.matrix := by
  induction C with
  | nil => simp [embed]
  | cons L C ih =>
    rw [embed, List.map_cons, matrix_cons, matrix_cons, ← embed, ih, QuditLayer.matrix_embed,
      map_mul]

theorem IsOver.embed {m : ℕ} {B : Set (Σ k, QuditGate d k)} (e : Fin n ↪ Fin m)
    {C : QuditCircuit d n} (hC : C.IsOver B) : (C.embed e).IsOver B := by
  intro L hL g hg
  obtain ⟨L', hL', rfl⟩ := List.mem_map.mp hL
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  exact hC L' hL' g' hg'

end QuditCircuit

/-! ### Constructors for permutation, diagonal, and elementary qudit gates -/

/-- The classical reversible qudit gate `|x⟩ ↦ |σ x⟩` induced by a permutation `σ` of
`Fin k → ZMod d`. -/
noncomputable def quditGateOfPerm {d k : ℕ} [NeZero d] (σ : Equiv.Perm (Fin k → ZMod d)) :
    QuditGate d k :=
  ⟨σ⁻¹.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

theorem quditGateOfPerm_apply {d k : ℕ} [NeZero d] (σ : Equiv.Perm (Fin k → ZMod d))
    (y x : Fin k → ZMod d) :
    (quditGateOfPerm σ : Matrix _ _ ℂ) y x = if y = σ x then 1 else 0 := by
  by_cases h : y = σ x
  · simp [quditGateOfPerm, h]
  · simp [quditGateOfPerm, h, Equiv.symm_apply_eq]

theorem quditGateOfPerm_one {d k : ℕ} [NeZero d] :
    quditGateOfPerm (1 : Equiv.Perm (Fin k → ZMod d)) = 1 := by
  apply Subtype.ext
  simp [quditGateOfPerm]

theorem quditGateOfPerm_mul {d k : ℕ} [NeZero d] (σ τ : Equiv.Perm (Fin k → ZMod d)) :
    quditGateOfPerm σ * quditGateOfPerm τ = quditGateOfPerm (σ * τ) := by
  apply Subtype.ext
  simp only [quditGateOfPerm, Submonoid.coe_mul, ← Matrix.permMatrix_mul, _root_.mul_inv_rev]

theorem quditGateOfPerm_pow {d k : ℕ} [NeZero d] (σ : Equiv.Perm (Fin k → ZMod d)) (r : ℕ) :
    quditGateOfPerm σ ^ r = quditGateOfPerm (σ ^ r) := by
  induction r with
  | zero => simp [quditGateOfPerm_one]
  | succ r ih => rw [pow_succ, pow_succ, ih, quditGateOfPerm_mul]

theorem quditUnitaryEquiv_ofPerm_ket {d k : ℕ} [NeZero d] (σ : Equiv.Perm (Fin k → ZMod d))
    (x : Fin k → ZMod d) :
    quditUnitaryEquiv (quditGateOfPerm σ) (ket x) = ket (σ x) := by
  ext y
  rw [quditUnitaryEquiv_ket_apply, quditGateOfPerm_apply, ket_apply]

/-- A diagonal unitary qudit gate with unit-modulus phases `fun x => Complex.exp (I * θ x)`. -/
noncomputable def quditDiagGate {d k : ℕ} [NeZero d] (θ : (Fin k → ZMod d) → ℝ) :
    QuditGate d k :=
  ⟨Matrix.diagonal fun x => Complex.exp (Complex.I * θ x), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext y x
    by_cases h : y = x
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply,
        Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      ring_nf
      simp
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]⟩

theorem quditDiagGate_apply {d k : ℕ} [NeZero d] (θ : (Fin k → ZMod d) → ℝ)
    (y x : Fin k → ZMod d) :
    (quditDiagGate θ : Matrix _ _ ℂ) y x =
      if y = x then Complex.exp (Complex.I * θ x) else 0 := by
  by_cases h : y = x
  · subst h; simp [quditDiagGate]
  · simp [quditDiagGate, h]

theorem quditUnitaryEquiv_diag_ket {d k : ℕ} [NeZero d] (θ : (Fin k → ZMod d) → ℝ)
    (x : Fin k → ZMod d) :
    quditUnitaryEquiv (quditDiagGate θ) (ket x) = Complex.exp (Complex.I * θ x) • ket x := by
  ext y
  rw [quditUnitaryEquiv_ket_apply, quditDiagGate_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Lift a `1`-qudit unitary matrix on `ZMod d` to a `QuditGate d 1`. -/
noncomputable def quditGateOfOne {d : ℕ} [NeZero d] (U : Matrix.unitaryGroup (ZMod d) ℂ) :
    QuditGate d 1 :=
  ⟨(U : Matrix (ZMod d) (ZMod d) ℂ).submatrix
      (Equiv.funUnique (Fin 1) (ZMod d)) (Equiv.funUnique (Fin 1) (ZMod d)),
    Matrix.submatrix_equiv_mem_unitary.mpr U.2⟩

theorem quditGateOfOne_apply {d : ℕ} [NeZero d] (U : Matrix.unitaryGroup (ZMod d) ℂ)
    (y x : Fin 1 → ZMod d) :
    (quditGateOfOne U : Matrix _ _ ℂ) y x = (U : Matrix (ZMod d) (ZMod d) ℂ) (y 0) (x 0) := by
  rfl

/-- Multi-qudit controlled gate `Λ_k(U)` on `k + 1` qudits: applies `U` to the target qudit
(wire `k`) when all `k` control qudits (wires `0, …, k - 1`) equal `c`, and acts as identity
otherwise. -/
noncomputable def multiCtrlGate {d k : ℕ} [NeZero d] (c : ZMod d) (U : QuditGate d 1) :
    QuditGate d (k + 1) :=
  ⟨Matrix.of fun y x =>
      if ∀ i : Fin k, y i.castSucc = x i.castSucc then
        if ∀ i : Fin k, x i.castSucc = c then
          (U : Matrix (Fin 1 → ZMod d) (Fin 1 → ZMod d) ℂ)
            (fun _ => y (Fin.last k)) (fun _ => x (Fin.last k))
        else if y (Fin.last k) = x (Fin.last k) then 1 else 0
      else 0, by
    classical
    rw [Matrix.mem_unitaryGroup_iff]
    ext y z
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply, Complex.star_def]
    by_cases hctrl : ∀ i : Fin k, y i.castSucc = z i.castSucc
    · by_cases hall : ∀ i : Fin k, y i.castSucc = c
      · have hsum :
            ∑ x : Fin (k + 1) → ZMod d,
              (if ∀ i : Fin k, y i.castSucc = x i.castSucc then
                if ∀ i : Fin k, x i.castSucc = c then
                  (U : Matrix (Fin 1 → ZMod d) (Fin 1 → ZMod d) ℂ)
                    (fun _ => y (Fin.last k)) (fun _ => x (Fin.last k))
                else if y (Fin.last k) = x (Fin.last k) then 1 else 0 else 0) *
              starRingEnd ℂ
                (if ∀ i : Fin k, z i.castSucc = x i.castSucc then
                  if ∀ i : Fin k, x i.castSucc = c then
                    (U : Matrix (Fin 1 → ZMod d) (Fin 1 → ZMod d) ℂ)
                      (fun _ => z (Fin.last k)) (fun _ => x (Fin.last k))
                  else if z (Fin.last k) = x (Fin.last k) then 1 else 0 else 0) =
            ∑ b : ZMod d,
              (U : Matrix (Fin 1 → ZMod d) (Fin 1 → ZMod d) ℂ)
                (fun _ => y (Fin.last k)) (fun _ => b) *
              starRingEnd ℂ ((U : Matrix (Fin 1 → ZMod d) (Fin 1 → ZMod d) ℂ)
                (fun _ => z (Fin.last k)) (fun _ => b)) := by
          let eSnoc : (Fin k → ZMod d) × ZMod d ≃ (Fin (k + 1) → ZMod d) :=
            { toFun := fun p => Fin.snoc p.1 p.2
              invFun := fun x => (fun i => x i.castSucc, x (Fin.last k))
              left_inv := fun ⟨a, b⟩ => by ext i <;> simp
              right_inv := fun x => by
                funext i
                exact Fin.lastCases (by simp) (fun j => by simp) i }
          rw [← Equiv.sum_comp eSnoc]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (fun i : Fin k => y i.castSucc)]
          · refine Finset.sum_congr rfl fun b _ => ?_
            have h1 : ∀ i : Fin k,
                y i.castSucc = eSnoc (fun i : Fin k => y i.castSucc, b) i.castSucc :=
              fun i => by simp [eSnoc]
            have h2 : ∀ i : Fin k,
                z i.castSucc = eSnoc (fun i : Fin k => y i.castSucc, b) i.castSucc :=
              fun i => by simp [eSnoc, hctrl i]
            have h3 : ∀ i : Fin k,
                eSnoc (fun i : Fin k => y i.castSucc, b) i.castSucc = c :=
              fun i => by simp [eSnoc, hall i]
            have hlast : eSnoc (fun i : Fin k => y i.castSucc, b) (Fin.last k) = b := by
              simp [eSnoc]
            rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h3, hlast]
          · intro a _ ha
            refine Finset.sum_eq_zero fun b _ => ?_
            have hne : ¬∀ i : Fin k, y i.castSucc = eSnoc (a, b) i.castSucc := by
              intro h
              apply ha
              funext i
              simpa [eSnoc] using (h i).symm
            simp [hne]
          · intro h; exact (h (mem_univ _)).elim
        rw [hsum]
        have hU := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp U.2)
          (fun _ : Fin 1 => y (Fin.last k))) (fun _ : Fin 1 => z (Fin.last k))
        simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply] at hU
        rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod d)).symm] at hU
        have hfun : ∀ b : ZMod d,
            (Equiv.funUnique (Fin 1) (ZMod d)).symm b = (fun _ : Fin 1 => b) :=
          fun _ => funext fun _ => rfl
        simp_rw [hfun] at hU
        have heq : (y = z) ↔
            ((fun _ : Fin 1 => y (Fin.last k)) = (fun _ : Fin 1 => z (Fin.last k))) := by
          constructor
          · intro h; subst h; rfl
          · intro h
            funext i
            refine Fin.lastCases ?_ (fun j => hctrl j) i
            exact congrFun h 0
        by_cases hyz : y = z
        · rw [ite_eq_left hyz]
          simpa [heq.mp hyz] using hU
        · rw [ite_eq_right hyz]
          simpa [mt heq.mpr hyz] using hU
      · rw [Finset.sum_eq_single z]
        · have hzall : ¬∀ i : Fin k, z i.castSucc = c := fun h =>
            hall fun i => (hctrl i).trans (h i)
          simp only [hctrl, ↓reduceIte, hzall, implies_true]
          by_cases hlast : y (Fin.last k) = z (Fin.last k)
          · have hyz : y = z := by
              funext i
              exact Fin.lastCases hlast hctrl i
            simp [hyz]
          · have hyz : y ≠ z := fun h => hlast (congrFun h (Fin.last k))
            simp [hyz, hlast]
        · intro x _ hxz
          by_cases hzx : ∀ i : Fin k, z i.castSucc = x i.castSucc
          · have hxlast : z (Fin.last k) ≠ x (Fin.last k) := fun h => hxz <| by
              funext i
              exact Fin.lastCases h.symm (fun j => (hzx j).symm) i
            have hxall : ¬∀ i : Fin k, x i.castSucc = c := fun h =>
              hall fun i => (hctrl i).trans ((hzx i).trans (h i))
            simp [hzx, hxall, hxlast]
          · simp [hzx]
        · intro h; exact (h (mem_univ z)).elim
    · have hyz : y ≠ z := fun h => hctrl fun i => congrFun h i.castSucc
      rw [ite_eq_right hyz]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hyx : ∀ i : Fin k, y i.castSucc = x i.castSucc
      · have hzx : ¬∀ i : Fin k, z i.castSucc = x i.castSucc := fun h =>
          hctrl fun i => (hyx i).trans (h i).symm
        simp [hzx]
      · simp [hyx]⟩

theorem multiCtrlGate_apply {d k : ℕ} [NeZero d] (c : ZMod d) (U : QuditGate d 1)
    (y x : Fin (k + 1) → ZMod d) :
    (multiCtrlGate (k := k) c U : Matrix _ _ ℂ) y x =
      if ∀ i : Fin k, y i.castSucc = x i.castSucc then
        if ∀ i : Fin k, x i.castSucc = c then
          (U : Matrix (Fin 1 → ZMod d) (Fin 1 → ZMod d) ℂ)
            (fun _ => y (Fin.last k)) (fun _ => x (Fin.last k))
        else if y (Fin.last k) = x (Fin.last k) then 1 else 0
      else 0 := by rfl

/-- Lift a single-qudit gate `U` on `ZMod d` to a controlled `2`-qudit gate that applies `U` to
wire `1` when wire `0` equals a designated control value `c` (and acts as identity otherwise). -/
noncomputable def ctrlOneGate {d : ℕ} [NeZero d] (c : ZMod d) (U : QuditGate d 1) :
    QuditGate d 2 :=
  multiCtrlGate (k := 1) c U

theorem ctrlOneGate_apply {d : ℕ} [NeZero d] (c : ZMod d) (U : QuditGate d 1)
    (y x : Fin 2 → ZMod d) :
    (ctrlOneGate c U : Matrix _ _ ℂ) y x =
      if y 0 = x 0 then
        if x 0 = c then
          (U : Matrix (Fin 1 → ZMod d) (Fin 1 → ZMod d) ℂ) (fun _ => y 1) (fun _ => x 1)
        else if y 1 = x 1 then 1 else 0
      else 0 := by
  change (multiCtrlGate (k := 1) c U : Matrix _ _ ℂ) y x = _
  rw [multiCtrlGate_apply]
  have h1 : (∀ i : Fin 1, y i.castSucc = x i.castSucc) ↔ y 0 = x 0 :=
    ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩
  have h2 : (∀ i : Fin 1, x i.castSucc = c) ↔ x 0 = c :=
    ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩
  simp only [h1, h2]; rfl

/-! ### Elementary qudit gates -/

/-- The qudit `X` (shift) gate: `X_d |m⟩ = |m + 1 mod d⟩`. -/
noncomputable def shiftX (d : ℕ) [NeZero d] : QuditGate d 1 :=
  quditGateOfPerm ⟨fun x _ => x 0 + 1, fun x _ => x 0 - 1,
    fun x => by funext i; fin_cases i; simp,
    fun x => by funext i; fin_cases i; simp⟩

/-- The qudit `R_Z^d(φ)` gate: multiplies `|d - 1⟩` by `exp(i φ)` and leaves `|j⟩` (`j < d - 1`)
unchanged. -/
noncomputable def rotZ (d : ℕ) [NeZero d] (φ : ℝ) : QuditGate d 1 :=
  quditDiagGate fun x => if (x 0).val = d - 1 then φ else 0

/-- The generalized qudit Z-rotation gate `GR_Z^d(φ) |j⟩ = exp(i φ j) |j⟩`. -/
noncomputable def genRotZ (d : ℕ) [NeZero d] (φ : ℝ) : QuditGate d 1 :=
  quditDiagGate fun x => φ * ((x 0).val : ℝ)

/-- The qudit Fourier gate `F_d |m⟩ = (1 / √d) ∑_n ω^{m n} |n⟩`, directly reusing
`Cslib.Quantum.qft`. -/
@[expose] noncomputable def fourierGate (d : ℕ) [NeZero d] : QuditGate d 1 :=
  quditGateOfOne (Cslib.Quantum.qft d)

/-- The two-qudit `SUM` gate: `SUM |a, b⟩ = |a, a + b mod d⟩`. -/
noncomputable def sumGate (d : ℕ) [NeZero d] : QuditGate d 2 :=
  quditGateOfPerm
    ⟨fun x => ![x 0, x 0 + x 1],
     fun x => ![x 0, x 1 - x 0],
     fun x => by funext i; fin_cases i <;> simp,
     fun x => by funext i; fin_cases i <;> simp⟩

/-- The inverse two-qudit `SUM` gate: `SUM⁻¹ |a, b⟩ = |a, b - a mod d⟩`. -/
noncomputable def sumInvGate (d : ℕ) [NeZero d] : QuditGate d 2 :=
  quditGateOfPerm
    ⟨fun x => ![x 0, x 1 - x 0],
     fun x => ![x 0, x 0 + x 1],
     fun x => by funext i; fin_cases i <;> simp,
     fun x => by funext i; fin_cases i <;> simp⟩

/-- The controlled generalized Z-rotation gate `CGR_Z^d(φ) |a, b⟩ = exp(i φ a b) |a, b⟩`. -/
noncomputable def ctrlGenRotZ (d : ℕ) [NeZero d] (φ : ℝ) : QuditGate d 2 :=
  quditDiagGate fun x => φ * ((x 0).val : ℝ) * ((x 1).val : ℝ)

/-- The controlled `R_Z^d(φ)` gate on a binary control qudit (`0` or `1`) and target qudit:
applies `rotZ d φ` when the control qudit equals `1`. -/
noncomputable def ctrlRotZ (d : ℕ) [NeZero d] (φ : ℝ) : QuditGate d 2 :=
  ctrlOneGate (1 : ZMod d) (rotZ d φ)

theorem shiftX_apply {d : ℕ} [NeZero d] (y x : Fin 1 → ZMod d) :
    (shiftX d : Matrix _ _ ℂ) y x = if y = fun _ => x 0 + 1 then 1 else 0 :=
  quditGateOfPerm_apply _ y x

theorem sumGate_apply {d : ℕ} [NeZero d] (y x : Fin 2 → ZMod d) :
    (sumGate d : Matrix _ _ ℂ) y x = if y = ![x 0, x 0 + x 1] then 1 else 0 :=
  quditGateOfPerm_apply _ y x

theorem ctrlRotZ_apply {d : ℕ} [NeZero d] (φ : ℝ) (y x : Fin 2 → ZMod d) :
    (ctrlRotZ d φ : Matrix _ _ ℂ) y x =
      if y 0 = x 0 then
        if x 0 = 1 then
          if y 1 = x 1 then Complex.exp (Complex.I * if (x 1).val = d - 1 then φ else 0) else 0
        else if y 1 = x 1 then 1 else 0
      else 0 := by
  rw [ctrlRotZ, ctrlOneGate_apply, rotZ, quditDiagGate_apply]
  have hiff : ((fun _ : Fin 1 => y 1) = fun _ : Fin 1 => x 1) ↔ y 1 = x 1 :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  by_cases h1 : y 1 = x 1 <;> simp [hiff, h1]

theorem genRotZ_apply {d : ℕ} [NeZero d] (φ : ℝ) (y x : Fin 1 → ZMod d) :
    (genRotZ d φ : Matrix _ _ ℂ) y x =
      if y = x then Complex.exp (Complex.I * ((φ * ((x 0).val : ℝ) : ℝ) : ℂ)) else 0 :=
  quditDiagGate_apply _ y x

theorem ctrlGenRotZ_apply {d : ℕ} [NeZero d] (φ : ℝ) (y x : Fin 2 → ZMod d) :
    (ctrlGenRotZ d φ : Matrix _ _ ℂ) y x =
      if y = x then
        Complex.exp (Complex.I * ((φ * ((x 0).val : ℝ) * ((x 1).val : ℝ) : ℝ) : ℂ))
      else 0 :=
  quditDiagGate_apply _ y x

theorem sumInvGate_apply {d : ℕ} [NeZero d] (y x : Fin 2 → ZMod d) :
    (sumInvGate d : Matrix _ _ ℂ) y x = if y = ![x 0, x 1 - x 0] then 1 else 0 :=
  quditGateOfPerm_apply _ y x

/-- Permutation underlying `fanoutGate p m`. -/
@[expose] def fanoutPerm (p m : ℕ) : Equiv.Perm (Fin (m + 1) → ZMod p) where
  toFun x i := Fin.cases (x 0) (fun j => x 0 + x j.succ) i
  invFun x i := Fin.cases (x 0) (fun j => x j.succ - x 0) i
  left_inv x := by funext i; refine Fin.cases (by simp) (fun j => by simp) i
  right_inv x := by funext i; refine Fin.cases (by simp) (fun j => by simp) i

/-- Permutation underlying `qModGate p m`. -/
@[expose] def qModPerm (p m : ℕ) : Equiv.Perm (Fin (m + 1) → ZMod p) where
  toFun x i := Fin.cases (x 0 + ∑ j : Fin m, x j.succ) (fun j => x j.succ) i
  invFun x i := Fin.cases (x 0 - ∑ j : Fin m, x j.succ) (fun j => x j.succ) i
  left_inv x := by funext i; refine Fin.cases (by simp) (fun j => by simp) i
  right_inv x := by funext i; refine Fin.cases (by simp) (fun j => by simp) i

/-- The `(m + 1)`-qudit `fanout_p` gate:
`|x_0, x_1, …, x_m⟩ ↦ |x_0, x_0 + x_1, …, x_0 + x_m⟩`. -/
@[expose] noncomputable def fanoutGate (p m : ℕ) [NeZero p] : QuditGate p (m + 1) :=
  quditGateOfPerm (fanoutPerm p m)

/-- The inverse `(m + 1)`-qudit `fanout_p⁻¹` gate:
`|x_0, x_1, …, x_m⟩ ↦ |x_0, x_1 - x_0, …, x_m - x_0⟩`. -/
@[expose] noncomputable def fanoutInvGate (p m : ℕ) [NeZero p] : QuditGate p (m + 1) :=
  quditGateOfPerm (fanoutPerm p m)⁻¹

/-- The `(m + 1)`-qudit quantum modular gate `qMOD_p`:
`|x_0, x_1, …, x_m⟩ ↦ |x_0 + ∑_{j=1}^m x_j, x_1, …, x_m⟩`. -/
@[expose] noncomputable def qModGate (p m : ℕ) [NeZero p] : QuditGate p (m + 1) :=
  quditGateOfPerm (qModPerm p m)

/-- The inverse quantum modular gate `qMOD_p⁻¹`:
`|x_0, x_1, …, x_m⟩ ↦ |x_0 - ∑_{j=1}^m x_j, x_1, …, x_m⟩`. -/
@[expose] noncomputable def qModInvGate (p m : ℕ) [NeZero p] : QuditGate p (m + 1) :=
  quditGateOfPerm (qModPerm p m)⁻¹

theorem fanoutGate_mul_fanoutInvGate (p m : ℕ) [NeZero p] :
    fanoutGate p m * fanoutInvGate p m = 1 := by
  rw [fanoutGate, fanoutInvGate, quditGateOfPerm_mul, mul_inv_cancel, quditGateOfPerm_one]

theorem qModGate_mul_qModInvGate (p m : ℕ) [NeZero p] :
    qModGate p m * qModInvGate p m = 1 := by
  rw [qModGate, qModInvGate, quditGateOfPerm_mul, mul_inv_cancel, quditGateOfPerm_one]

theorem fanoutGate_pow_sub_one (p m : ℕ) [NeZero p] :
    (fanoutGate p m) ^ (p - 1) = fanoutInvGate p m := by
  have hpow : ∀ (r : ℕ) (x : Fin (m + 1) → ZMod p) (i : Fin (m + 1)),
      ((fanoutPerm p m) ^ r) x i =
        Fin.cases (x 0) (fun j => (r : ZMod p) * x 0 + x j.succ) i := by
    intro r
    induction r with
    | zero =>
      intro x i
      simp only [pow_zero, Equiv.Perm.one_apply, Nat.cast_zero, zero_mul, zero_add]
      refine Fin.cases rfl (fun _ => rfl) i
    | succ r ih =>
      intro x i
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine Fin.cases ?_ (fun j => ?_) i
      · change ((fanoutPerm p m) ^ r) x 0 = x 0
        simpa using ih x 0
      · change ((fanoutPerm p m) ^ r) x 0 + ((fanoutPerm p m) ^ r) x j.succ =
          ((r + 1 : ℕ) : ZMod p) * x 0 + x j.succ
        rw [ih x 0, ih x j.succ]
        simp only [Fin.cases_zero, Fin.cases_succ, Nat.cast_add, Nat.cast_one]
        ring
  rw [fanoutGate, fanoutInvGate, quditGateOfPerm_pow]
  congr 1
  ext x i
  rw [hpow (p - 1) x i]
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := eq_neg_of_add_eq_zero_left <| by
    have h1 : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hp, ZMod.natCast_self]
    simpa using h1
  exact Fin.cases rfl (fun j => by
    change ((p - 1 : ℕ) : ZMod p) * x 0 + x j.succ = x j.succ - x 0; rw [hcast]; ring) i

theorem qModGate_pow_sub_one (p m : ℕ) [NeZero p] :
    (qModGate p m) ^ (p - 1) = qModInvGate p m := by
  have hpow : ∀ (r : ℕ) (x : Fin (m + 1) → ZMod p) (i : Fin (m + 1)),
      ((qModPerm p m) ^ r) x i =
        Fin.cases (x 0 + (r : ZMod p) * ∑ j : Fin m, x j.succ) (fun j => x j.succ) i := by
    intro r
    induction r with
    | zero =>
      intro x i
      simp only [pow_zero, Equiv.Perm.one_apply, Nat.cast_zero, zero_mul, add_zero]
      exact Fin.cases rfl (fun _ => rfl) i
    | succ r ih =>
      intro x i
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine Fin.cases ?_ (fun j => by
        change ((qModPerm p m) ^ r) x j.succ = x j.succ; simpa using ih x j.succ) i
      change ((qModPerm p m) ^ r) x 0 + ∑ j : Fin m, ((qModPerm p m) ^ r) x j.succ =
        x 0 + ((r + 1 : ℕ) : ZMod p) * ∑ j : Fin m, x j.succ
      have hsum : ∑ j : Fin m, ((qModPerm p m) ^ r) x j.succ = ∑ j : Fin m, x j.succ :=
        Finset.sum_congr rfl fun j _ => by simpa using ih x j.succ
      rw [ih x 0, hsum]; simp only [Fin.cases_zero, Nat.cast_add, Nat.cast_one]; ring
  rw [qModGate, qModInvGate, quditGateOfPerm_pow]
  congr 1; ext x i; rw [hpow (p - 1) x i]
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := eq_neg_of_add_eq_zero_left <| by
    have h1 : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hp, ZMod.natCast_self]
    simpa using h1
  exact Fin.cases (by
    change x 0 + ((p - 1 : ℕ) : ZMod p) * ∑ j : Fin m, x j.succ = x 0 - ∑ j : Fin m, x j.succ
    rw [hcast]; ring) (fun _ => rfl) i

/-! ### Tensor Fourier transform `F_d^{⊗ n}` and Fourier duality -/

private theorem stdAddChar_sum {ι : Type*} {d : ℕ} [NeZero d]
    (s : Finset ι) (f : ι → ZMod d) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Single-wire embedding `Fin 1 ↪ Fin n` selecting wire `i`. -/
def wireOne {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

@[simp] theorem wireOne_apply {n : ℕ} (i : Fin n) (a : Fin 1) : wireOne i a = i := by rfl

/-- The `n`-qudit tensor Fourier unitary `F_d^{⊗ n}`, with entries
`(F_d^{⊗ n})(y, x) = d^{-n/2} · stdAddChar (∑ i, y i * x i)`. -/
noncomputable def fourierTensor (d n : ℕ) [NeZero d] : QuditGate d n :=
  ⟨Matrix.of fun y x =>
      (((Real.sqrt d)⁻¹ : ℝ) : ℂ) ^ n * ZMod.stdAddChar (∑ i : Fin n, y i * x i), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y z
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hnorm : ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) ^ n) * ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) ^ n) =
        ((d : ℂ)⁻¹) ^ n := by
      rw [← mul_pow, Cslib.Quantum.sqrt_inv_mul_sqrt_inv]
    have hterm : ∀ x : Fin n → ZMod d,
        ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) ^ n * ZMod.stdAddChar (∑ i, y i * x i)) *
          star ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) ^ n * ZMod.stdAddChar (∑ i, z i * x i)) =
        ((d : ℂ)⁻¹) ^ n * ∏ i : Fin n, ZMod.stdAddChar (x i * (y i - z i)) := fun x => by
      simp only [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]
      rw [mul_mul_mul_comm, hnorm, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
        ← stdAddChar_sum]
      congr 2
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [Matrix.star_apply, Matrix.of_apply]
    trans ∑ x : Fin n → ZMod d,
        ((d : ℂ)⁻¹) ^ n * ∏ i : Fin n, ZMod.stdAddChar (x i * (y i - z i))
    · refine Finset.sum_congr rfl fun x _ => hterm x
    · rw [← Finset.mul_sum,
        ← Fintype.prod_sum (fun (i : Fin n) (a : ZMod d) => ZMod.stdAddChar (a * (y i - z i)))]
      have hprod : ∏ i : Fin n, ∑ a : ZMod d, ZMod.stdAddChar (a * (y i - z i)) =
          if y = z then (d : ℂ) ^ n else 0 := by
        by_cases hyz : y = z
        · subst hyz
          simp [ZMod.card]
        · rw [ite_eq_right hyz]
          obtain ⟨i, hi⟩ : ∃ i, y i ≠ z i := by
            by_contra h
            push Not at h
            exact hyz (funext h)
          refine Finset.prod_eq_zero (mem_univ i) ?_
          have hsub : y i - z i ≠ 0 := sub_ne_zero.mpr hi
          simpa [hsub] using AddChar.sum_mulShift (y i - z i) (ZMod.isPrimitive_stdAddChar d)
      rw [hprod]
      by_cases hyz : y = z
      · rw [ite_eq_left hyz, ite_eq_left hyz, ← mul_pow, inv_mul_cancel₀ hd, one_pow]
      · simp [hyz]⟩

theorem fourierTensor_apply (d n : ℕ) [NeZero d] (y x : Fin n → ZMod d) :
    (fourierTensor d n : Matrix _ _ ℂ) y x =
      (((Real.sqrt d)⁻¹ : ℝ) : ℂ) ^ n * ZMod.stdAddChar (∑ i : Fin n, y i * x i) := by
  rfl

/-- Applying `fourierGate d` in parallel to all `n` wires realizes `fourierTensor d n` in
depth `1`. -/
noncomputable def fourierLayer (d n : ℕ) [NeZero d] : QuditLayer d n where
  gates := (List.finRange n).map fun i => ⟨1, fourierGate d, wireOne i⟩
  disjoint := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun h => by
      simp [PlacedQuditGate.wireSet, h]

@[simp] theorem fourierLayer_gates (d n : ℕ) [NeZero d] :
    (fourierLayer d n).gates = (List.finRange n).map fun i => ⟨1, fourierGate d, wireOne i⟩ := by
  rfl

@[simp] theorem fourierLayer_size (d n : ℕ) [NeZero d] :
    (fourierLayer d n).size = n := by simp [fourierLayer]

theorem fourierLayer_matrix (d n : ℕ) [NeZero d] :
    (fourierLayer d n).matrix = fourierTensor d n := by
  have haux : ∀ l : List (Fin n), l.Nodup →
      ∀ y x : Fin n → ZMod d,
        (QuditLayer.matrixAux (l.map fun i =>
            (⟨1, fourierGate d, wireOne i⟩ : PlacedQuditGate d n)) : Matrix _ _ ℂ) y x =
          if ∀ j, j ∉ l → y j = x j then
            (((Real.sqrt d)⁻¹ : ℝ) : ℂ) ^ l.length *
              ZMod.stdAddChar (∑ i ∈ l.toFinset, y i * x i)
          else 0 := by
    intro l
    induction l with
    | nil =>
      intro _ y x
      simp only [List.map_nil, QuditLayer.matrixAux_nil, Submonoid.coe_one, Matrix.one_apply,
        List.not_mem_nil, not_false_eq_true, forall_const, List.length_nil, pow_zero,
        List.toFinset_nil, Finset.sum_empty, funext_iff]
      simp
    | cons i l ih =>
      intro hnd y x
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hil, hndl⟩
      simp only [List.map_cons, QuditLayer.matrixAux_cons, Submonoid.coe_mul, Matrix.mul_apply]
      let z0 : Fin n → ZMod d := Function.update x i (y i)
      by_cases hout : ∀ j, j ∉ i :: l → y j = x j
      · rw [ite_eq_left hout]
        rw [Finset.sum_eq_single z0]
        · rw [ih hndl y z0]
          have hout_l : ∀ j, j ∉ l → y j = z0 j := by
            intro j hjl
            by_cases hji : j = i
            · subst hji; simp [z0]
            · simp only [z0, Function.update_of_ne hji]
              exact hout j (by simp [hji, hjl])
          rw [ite_eq_left hout_l, PlacedQuditGate.matrix_apply]
          have hout_i : ∀ j, (¬∃ a : Fin 1, wireOne i a = j) → z0 j = x j := by
            intro j hj
            have hji : j ≠ i := fun h => hj ⟨0, h.symm⟩
            simp [z0, hji]
          rw [ite_eq_left hout_i]
          simp only [fourierGate, quditGateOfOne_apply, Function.comp_apply, wireOne_apply,
            Cslib.Quantum.qft_apply, z0, Function.update_self, List.length_cons, pow_succ,
            List.toFinset_cons]
          rw [Finset.sum_insert (by simpa using hil)]
          have hsum_eq : ∑ j ∈ l.toFinset, y j * Function.update x i (y i) j =
              ∑ j ∈ l.toFinset, y j * x j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hji : j ≠ i := fun h => hil (h ▸ List.mem_toFinset.mp hj)
            simp [Function.update_of_ne hji]
          rw [hsum_eq, AddChar.map_add_eq_mul]
          ring
        · intro z _ hz
          rw [ih hndl y z, PlacedQuditGate.matrix_apply]
          by_cases h1 : ∀ j, j ∉ l → y j = z j
          · by_cases h2 : ∀ j, (¬∃ a : Fin 1, wireOne i a = j) → z j = x j
            · exfalso
              apply hz
              funext j
              by_cases hji : j = i
              · subst hji; simp [z0, (h1 j hil).symm]
              · simp [z0, Function.update_of_ne hji, h2 j (fun ⟨_, h⟩ => hji h.symm)]
            · rw [ite_eq_right h2, mul_zero]
          · rw [ite_eq_right h1, zero_mul]
        · intro h; exact (h (mem_univ z0)).elim
      · rw [ite_eq_right hout]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [ih hndl y z, PlacedQuditGate.matrix_apply]
        by_cases h1 : ∀ j, j ∉ l → y j = z j
        · by_cases h2 : ∀ j, (¬∃ a : Fin 1, wireOne i a = j) → z j = x j
          · exfalso
            apply hout
            intro j hj
            simp only [List.mem_cons, not_or] at hj
            exact (h1 j hj.2).trans (h2 j fun ⟨_, h⟩ => hj.1 h.symm)
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
  apply Subtype.ext
  ext y x
  have h := haux (List.finRange n) (List.nodup_finRange n) y x
  simp only [List.mem_finRange, not_true_eq_false, IsEmpty.forall_iff, List.length_finRange,
    List.toFinset_finRange] at h
  rw [fourierLayer, QuditLayer.matrix, fourierTensor_apply]
  simpa using h

/-- Fourier duality between `qMOD_p` and `fanout_p`:
`(F_p^{⊗(m+1)})⁻¹ * qMOD_p⁻¹ * F_p^{⊗(m+1)} = fanout_p`. -/
theorem fourier_conj_qModInv_eq_fanout (p m : ℕ) [NeZero p] :
    (fourierTensor p (m + 1))⁻¹ * qModInvGate p m * fourierTensor p (m + 1) =
      fanoutGate p m := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hnorm : ((((Real.sqrt p)⁻¹ : ℝ) : ℂ) ^ (m + 1)) *
      ((((Real.sqrt p)⁻¹ : ℝ) : ℂ) ^ (m + 1)) = ((p : ℂ)⁻¹) ^ (m + 1) := by
    rw [← mul_pow, Cslib.Quantum.sqrt_inv_mul_sqrt_inv]
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  have hinv : (((fourierTensor p (m + 1))⁻¹ : QuditGate p (m + 1)) : Matrix _ _ ℂ) =
      star ((fourierTensor p (m + 1)).1 : Matrix _ _ ℂ) := by
    let F : Matrix (Fin (m + 1) → ZMod p) (Fin (m + 1) → ZMod p) ℂ := (fourierTensor p (m + 1)).1
    let Finv : Matrix (Fin (m + 1) → ZMod p) (Fin (m + 1) → ZMod p) ℂ :=
      ((fourierTensor p (m + 1))⁻¹).1
    have h1 : Finv * F = 1 := congrArg Subtype.val (inv_mul_cancel (fourierTensor p (m + 1)))
    have h2 : F * star F = 1 := Matrix.mem_unitaryGroup_iff.mp (fourierTensor p (m + 1)).2
    calc Finv = Finv * (F * star F) := by rw [h2, mul_one]
      _ = (Finv * F) * star F := by rw [Matrix.mul_assoc]
      _ = star F := by rw [h1, one_mul]
  have hmid : ∀ z : Fin (m + 1) → ZMod p,
      ((fourierTensor p (m + 1))⁻¹ * qModInvGate p m : Matrix _ _ ℂ) y z =
        (((Real.sqrt p)⁻¹ : ℝ) : ℂ) ^ (m + 1) *
          ZMod.stdAddChar (-(z 0 * y 0 + ∑ j : Fin m, z j.succ * (y j.succ - y 0))) := by
    intro z
    rw [Submonoid.coe_mul, Matrix.mul_apply, hinv]
    let w0 : Fin (m + 1) → ZMod p := (qModPerm p m)⁻¹ z
    rw [Finset.sum_eq_single w0]
    · simp only [qModInvGate, quditGateOfPerm_apply, w0, ↓reduceIte, mul_one,
        Matrix.star_apply, fourierTensor_apply, star_mul', star_pow, Complex.star_def,
        Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]
      congr 2
      rw [Fin.sum_univ_succ]
      have hw0 : (qModPerm p m)⁻¹ z 0 = z 0 - ∑ j : Fin m, z j.succ := rfl
      have hws : ∀ j : Fin m, (qModPerm p m)⁻¹ z j.succ = z j.succ := fun _ => rfl
      simp only [hw0, hws, sub_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    · intro w _ hw
      have hne : w ≠ (qModPerm p m)⁻¹ z := hw
      rw [qModInvGate, quditGateOfPerm_apply, ite_eq_right hne, mul_zero]
    · intro h; exact (h (mem_univ w0)).elim
  trans ∑ z : Fin (m + 1) → ZMod p,
      ((p : ℂ)⁻¹) ^ (m + 1) *
        (ZMod.stdAddChar (z 0 * (x 0 - y 0)) *
          ∏ j : Fin m, ZMod.stdAddChar (z j.succ * (x j.succ + y 0 - y j.succ)))
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [hmid z, fourierTensor_apply]
    rw [mul_mul_mul_comm, hnorm, ← AddChar.map_add_eq_mul, ← stdAddChar_sum,
      ← AddChar.map_add_eq_mul]
    congr 2
    rw [Fin.sum_univ_succ]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  · rw [← Finset.mul_sum]
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) => ZMod p)]
    rw [Fintype.sum_prod_type]
    have hsplit :
        ∑ a : ZMod p, ∑ b : Fin m → ZMod p,
          ZMod.stdAddChar (a * (x 0 - y 0)) *
            ∏ j : Fin m, ZMod.stdAddChar (b j * (x j.succ + y 0 - y j.succ)) =
        (∑ a : ZMod p, ZMod.stdAddChar (a * (x 0 - y 0))) *
          ∏ j : Fin m, ∑ c : ZMod p, ZMod.stdAddChar (c * (x j.succ + y 0 - y j.succ)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [Fintype.prod_sum]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [hsplit, fanoutGate, quditGateOfPerm_apply]
    by_cases h0 : y 0 = x 0
    · by_cases hrest : ∀ j : Fin m, y j.succ = x 0 + x j.succ
      · have hy : y = fanoutPerm p m x := by
          funext i
          exact Fin.cases h0 hrest i
        rw [ite_eq_left hy]
        have h1 : x 0 - y 0 = 0 := sub_eq_zero.mpr h0.symm
        have h2 : ∀ j : Fin m, x j.succ + y 0 - y j.succ = 0 := fun j => by
          rw [h0, hrest j]; ring
        simp only [h1, h2, mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
          ZMod.card, nsmul_eq_mul, mul_one, Finset.prod_const, Fintype.card_fin]
        rw [← pow_succ', ← mul_pow, inv_mul_cancel₀ hp, one_pow]
      · have hy : y ≠ fanoutPerm p m x := fun h =>
          hrest fun j => by simpa [fanoutPerm] using congrFun h j.succ
        rw [ite_eq_right hy]
        push Not at hrest
        obtain ⟨j, hj⟩ := hrest
        have hne : x j.succ + y 0 - y j.succ ≠ 0 := by
          intro heq
          apply hj
          rw [h0] at heq
          linear_combination -heq
        have hzero : ∑ c : ZMod p, ZMod.stdAddChar (c * (x j.succ + y 0 - y j.succ)) = 0 := by
          simpa [hne] using AddChar.sum_mulShift (x j.succ + y 0 - y j.succ)
            (ZMod.isPrimitive_stdAddChar p)
        rw [Finset.prod_eq_zero (mem_univ j) hzero, mul_zero, mul_zero]
    · have hy : y ≠ fanoutPerm p m x := fun h =>
        h0 (by simpa [fanoutPerm] using congrFun h 0)
      rw [ite_eq_right hy]
      have hne : x 0 - y 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
      have hzero : ∑ a : ZMod p, ZMod.stdAddChar (a * (x 0 - y 0)) = 0 := by
        simpa [hne] using AddChar.sum_mulShift (x 0 - y 0) (ZMod.isPrimitive_stdAddChar p)
      rw [hzero, zero_mul, mul_zero]

/-- Dual Fourier conjugation: `F_p^{⊗(m+1)} * fanout_p⁻¹ * (F_p^{⊗(m+1)})⁻¹ = qMOD_p`. -/
theorem fourier_conj_fanoutInv_eq_qMod (p m : ℕ) [NeZero p] :
    fourierTensor p (m + 1) * fanoutInvGate p m * (fourierTensor p (m + 1))⁻¹ =
      qModGate p m := by
  have h := fourier_conj_qModInv_eq_fanout p m
  have hfan : (fanoutGate p m)⁻¹ = fanoutInvGate p m :=
    (eq_inv_of_mul_eq_one_right (fanoutGate_mul_fanoutInvGate p m)).symm
  have hmod : (qModInvGate p m)⁻¹ = qModGate p m :=
    (eq_inv_of_mul_eq_one_left (qModGate_mul_qModInvGate p m)).symm
  rw [← hfan, ← h, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, hmod]
  group

/-! ### Qudit orthogonal X-basis and Qudit-GHZ orthogonal X-basis -/

/-- The qudit orthogonal X-basis state `|X_d^m⟩ = (1 / √d) ∑_{j ∈ ZMod d} ω^{j m} |j⟩`. -/
noncomputable def quditXBasis (d : ℕ) [NeZero d] (m : ZMod d) : Qudits d 1 :=
  WithLp.toLp 2 fun x => (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (x 0 * m)

/-- The `n`-qudit GHZ orthogonal X-basis state
`|GHZ_{d,n}^m⟩ = (1 / √d) ∑_{j ∈ ZMod d} ω^{j m} |j⟩^{⊗ n}` (orthonormal for `n ≥ 1`). -/
noncomputable def quditGHZState (d n : ℕ) [NeZero d] (m : ZMod d) : Qudits d n :=
  (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • ∑ j : ZMod d, ZMod.stdAddChar (j * m) • ket (fun _ : Fin n => j)

theorem quditGHZState_eq_smul_sum (d n : ℕ) [NeZero d] (m : ZMod d) :
    quditGHZState d n m = (((Real.sqrt d)⁻¹ : ℝ) : ℂ) •
      ∑ j : ZMod d, ZMod.stdAddChar (j * m) • ket (fun _ : Fin n => j) := by rfl

theorem quditGHZState_apply {d n : ℕ} [NeZero d] (m : ZMod d) (x : Fin n → ZMod d) :
    (quditGHZState d n m).ofLp x =
      (((Real.sqrt d)⁻¹ : ℝ) : ℂ) *
        ∑ j : ZMod d, ZMod.stdAddChar (j * m) * if x = fun _ => j then 1 else 0 := by
  simp [quditGHZState, Finset.sum_apply, ket_apply]

theorem quditXBasis_eq_fourier_ket (d : ℕ) [NeZero d] (m : ZMod d) :
    quditXBasis d m = quditUnitaryEquiv (fourierGate d) (ket fun _ => m) := by
  ext x
  rw [quditUnitaryEquiv_ket_apply, fourierGate, quditGateOfOne_apply, Cslib.Quantum.qft_apply]
  rfl

/-- Inner product of two computational basis kets equals the Kronecker delta. -/
theorem inner_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι) :
    ⟪ket x, ket y⟫ = if x = y then 1 else 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply, Pi.star_apply]
  rw [Finset.sum_eq_single x]
  · by_cases h : x = y
    · subst h; simp
    · simp [h]
  · intro z _ hz; simp [hz]
  · intro h; exact (h (mem_univ x)).elim

/-- The qudit X-basis is orthonormal:
`⟨X_d^m | X_d^{m'}⟩ = δ_{m, m'}`. -/
theorem inner_quditXBasis (d : ℕ) [NeZero d] (m m' : ZMod d) :
    ⟪quditXBasis d m, quditXBasis d m'⟫ = if m = m' then 1 else 0 := by
  rw [quditXBasis_eq_fourier_ket, quditXBasis_eq_fourier_ket,
    LinearIsometryEquiv.inner_map_map, inner_ket]
  by_cases h : m = m'
  · subst h; simp
  · have hne : (fun _ : Fin 1 => m) ≠ (fun _ : Fin 1 => m') := fun hf => h (congrFun hf 0)
    simp [h, hne]

/-- For `n ≥ 1`, the `n`-qudit GHZ orthogonal X-basis is
orthonormal: `⟨GHZ_{d,n}^m | GHZ_{d,n}^{m'}⟩ = δ_{m, m'}`. -/
theorem inner_quditGHZState {d n : ℕ} [NeZero d] (hn : 0 < n) (m m' : ZMod d) :
    ⟪quditGHZState d n m, quditGHZState d n m'⟫ = if m = m' then 1 else 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hconst_inj : Function.Injective (fun j : ZMod d => (fun _ : Fin n => j)) := fun a b h =>
    congrFun h ⟨0, hn⟩
  have hket_inner (j k : ZMod d) :
      ⟪ket (fun _ : Fin n => j), ket (fun _ : Fin n => k)⟫ = if j = k then 1 else 0 := by
    rw [inner_ket]
    by_cases h : j = k
    · subst h; simp
    · have hne : (fun _ : Fin n => j) ≠ (fun _ : Fin n => k) := fun hf => h (hconst_inj hf)
      simp [h, hne]
  simp only [quditGHZState, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
    hket_inner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Complex.conj_ofReal]
  have hfactor :
      (((Real.sqrt d)⁻¹ : ℝ) : ℂ) *
        ∑ j : ZMod d, ZMod.stdAddChar (j * m') *
          ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (ZMod.stdAddChar (j * m))) =
      ((d : ℂ)⁻¹) * ∑ j : ZMod d,
        starRingEnd ℂ (ZMod.stdAddChar (j * m)) * ZMod.stdAddChar (j * m') := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (ZMod.stdAddChar (j * m') *
            ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (ZMod.stdAddChar (j * m))))
        = ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ)) *
            (starRingEnd ℂ (ZMod.stdAddChar (j * m)) * ZMod.stdAddChar (j * m')) := by ring
      _ = ((d : ℂ)⁻¹) * (starRingEnd ℂ (ZMod.stdAddChar (j * m)) * ZMod.stdAddChar (j * m')) := by
            rw [Cslib.Quantum.sqrt_inv_mul_sqrt_inv]
  rw [hfactor]
  have hsum :
      ∑ j : ZMod d, starRingEnd ℂ (ZMod.stdAddChar (j * m)) * ZMod.stdAddChar (j * m') =
        if m = m' then (d : ℂ) else 0 := by
    have hterm : ∀ j : ZMod d,
        starRingEnd ℂ (ZMod.stdAddChar (j * m)) * ZMod.stdAddChar (j * m') =
          ZMod.stdAddChar (j * (m' - m)) := fun j => by
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      congr 1; ring
    simp_rw [hterm]
    by_cases h : m = m'
    · subst h; simp [ZMod.card]
    · have hne : m' - m ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      simpa [h, hne] using AddChar.sum_mulShift (m' - m) (ZMod.isPrimitive_stdAddChar d)
  rw [hsum]
  split_ifs
  · exact inv_mul_cancel₀ hd
  · simp

theorem norm_quditGHZState {d n : ℕ} [NeZero d] (hn : 0 < n) (m : ZMod d) :
    ‖quditGHZState d n m‖ = 1 := by
  have h := inner_quditGHZState hn m m
  rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖quditGHZState d n m‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re h
    simpa [pow_two] using hre
  nlinarith [norm_nonneg (quditGHZState d n m)]

/-- Applying the `n`-qudit tensor Fourier transform to `|GHZ_{d,n}^m⟩`
produces the uniform superposition over all `x ∈ (ZMod d)^n` with `∑ i, x i = -m`:
`F_d^{⊗ n} |GHZ_{d,n}^m⟩ = (1 / √(d^{n-1})) ∑_{∑ x_i = -m} |x⟩`. -/
theorem fourierTensor_quditGHZState {d n : ℕ} [NeZero d] (hn : 0 < n) (m : ZMod d) :
    quditUnitaryEquiv (fourierTensor d n) (quditGHZState d n m) =
      (((Real.sqrt (d ^ (n - 1)))⁻¹ : ℝ) : ℂ) •
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod d => ∑ i, x i = -m), ket x := by
  ext x
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsqrt_pow : ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) ^ n) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (d : ℂ) =
      (((Real.sqrt (d ^ (n - 1)))⁻¹ : ℝ) : ℂ) := by
    have h1 : (((Real.sqrt d)⁻¹ : ℝ) ^ n) * (Real.sqrt d)⁻¹ * (d : ℝ) =
        (Real.sqrt ((d : ℝ) ^ (n - 1)))⁻¹ := by
      have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      have hsp : Real.sqrt ((d : ℝ) ^ (n - 1)) = Real.sqrt d ^ (n - 1) := by
        rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), sq, ← mul_pow, hsq]
      have hn1 : n + 1 = (n - 1) + 2 := by omega
      rw [hsp]
      calc ((Real.sqrt d)⁻¹ : ℝ) ^ n * (Real.sqrt d)⁻¹ * (d : ℝ)
          = ((Real.sqrt d)⁻¹ : ℝ) ^ (n + 1) * (Real.sqrt d * Real.sqrt d) := by
              rw [pow_succ, hsq]
        _ = ((Real.sqrt d)⁻¹ : ℝ) ^ (n - 1) * ((Real.sqrt d)⁻¹ ^ 2) *
              (Real.sqrt d * Real.sqrt d) := by rw [hn1, pow_add]
        _ = (Real.sqrt d ^ (n - 1))⁻¹ := by
              rw [inv_pow, pow_two]; field_simp [hsd]
    exact_mod_cast h1
  simp only [quditGHZState, map_smul, map_sum, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
    Finset.sum_apply, quditUnitaryEquiv_ket_apply, fourierTensor_apply, ket_apply, smul_eq_mul]
  have hsum :
      ∑ j : ZMod d,
        ZMod.stdAddChar (j * m) *
          ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) ^ n * ZMod.stdAddChar (∑ i : Fin n, x i * j)) =
      (((Real.sqrt d)⁻¹ : ℝ) : ℂ) ^ n *
        ∑ j : ZMod d, ZMod.stdAddChar (j * (m + ∑ i : Fin n, x i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm (x i) j
  rw [hsum]
  have hchar :
      ∑ j : ZMod d, ZMod.stdAddChar (j * (m + ∑ i : Fin n, x i)) =
        if ∑ i : Fin n, x i = -m then (d : ℂ) else 0 := by
    by_cases hx : ∑ i : Fin n, x i = -m
    · rw [ite_eq_left hx, hx, add_neg_cancel]
      simp [ZMod.card]
    · rw [ite_eq_right hx]
      have hne : m + ∑ i : Fin n, x i ≠ 0 := by
        intro h0
        exact hx (eq_neg_of_add_eq_zero_right h0)
      simpa [hne] using AddChar.sum_mulShift (m + ∑ i : Fin n, x i) (ZMod.isPrimitive_stdAddChar d)
  rw [hchar]
  by_cases hx : ∑ i : Fin n, x i = -m
  · rw [ite_eq_left hx]
    have hmem : x ∈ Finset.univ.filter (fun y : Fin n → ZMod d => ∑ i, y i = -m) := by
      simp [hx]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, mul_one]
      rw [← hsqrt_pow]; ring
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact (h hmem).elim
  · rw [ite_eq_right hx, mul_zero, mul_zero]
    symm
    rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun y hy => ?_
    have hyx : x ≠ y := fun h => hx (h ▸ (Finset.mem_filter.mp hy).2)
    simp [hyx]

end CslibFrontier.Foundations.Quantum.Qudit
