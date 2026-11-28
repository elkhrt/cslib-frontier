module

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.BigOperators

import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Bind
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Interactive Quantum Communication Protocols, Yao–Kremer Decomposition, and Holevo Bound

Defines interactive two-party exact quantum communication protocols without prior entanglement
(`QuantumProtocol`, `QuantumProtocol.Scheme`) together with round-bounded and unrestricted exact
quantum communication complexity (`oneRoundQuantumCC`, `rRoundQuantumCC`, `quantumCC`), proves
the Yao–Kremer bilinear tensor decomposition of final protocol states, and proves the interactive
Holevo mutual-information bound `I(X; B) ≤ 2 * numQubits`.
-/

public section

namespace CslibFrontier.Computability.Communication

open Finset Matrix Cslib.Quantum Cslib.Probability.PMF Real
open scoped ComplexOrder Kronecker MatrixOrder

section QuantumProtocols

/-- One Alice-to-Bob communication step: Alice appends a fresh `l`-qubit register initialized to
`|0⟩`, applies `U` on `A × Fin (2 ^ l)`, and transfers `Fin (2 ^ l)` to Bob. -/
noncomputable def aliceStep {A B : Type} [Fintype A] (l : ℕ)
    (U : Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ)
    (ψ : EuclideanSpace ℂ (A × B)) : EuclideanSpace ℂ (A × (Fin (2 ^ l) × B)) :=
  WithLp.toLp 2 fun p ↦ ∑ a' : A, U (p.1, p.2.1) (a', ⟨0, Nat.two_pow_pos l⟩) * ψ.ofLp (a', p.2.2)

/-- One Bob-to-Alice communication step: Bob appends a fresh `l`-qubit register initialized to
`|0⟩`, applies `U` on `B × Fin (2 ^ l)`, and transfers `Fin (2 ^ l)` to Alice. -/
noncomputable def bobStep {A B : Type} [Fintype B] (l : ℕ)
    (U : Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ)
    (ψ : EuclideanSpace ℂ (A × B)) : EuclideanSpace ℂ ((Fin (2 ^ l) × A) × B) :=
  WithLp.toLp 2 fun p ↦ ∑ b' : B, U (p.2, p.1.1) (b', ⟨0, Nat.two_pow_pos l⟩) * ψ.ofLp (p.1.2, b')

/-- Coordinate evaluation of `aliceStep`. -/
@[simp]
theorem aliceStep_apply {A B : Type} [Fintype A] (l : ℕ)
    (U : Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ)
    (ψ : EuclideanSpace ℂ (A × B)) (a : A) (m : Fin (2 ^ l)) (b : B) :
    (aliceStep l U ψ).ofLp (a, (m, b)) =
      ∑ a' : A, U (a, m) (a', ⟨0, Nat.two_pow_pos l⟩) * ψ.ofLp (a', b) := by
  unfold aliceStep; rfl

/-- Coordinate evaluation of `bobStep`. -/
@[simp]
theorem bobStep_apply {A B : Type} [Fintype B] (l : ℕ)
    (U : Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ)
    (ψ : EuclideanSpace ℂ (A × B)) (m : Fin (2 ^ l)) (a : A) (b : B) :
    (bobStep l U ψ).ofLp ((m, a), b) =
      ∑ b' : B, U (b, m) (b', ⟨0, Nat.two_pow_pos l⟩) * ψ.ofLp (a, b') := by
  unfold bobStep; rfl

/-- `aliceStep` preserves the Euclidean norm when `U` is unitary. -/
theorem norm_aliceStep {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] (l : ℕ)
    {U : Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (A × Fin (2 ^ l)) ℂ)
    (ψ : EuclideanSpace ℂ (A × B)) :
    ‖aliceStep l U ψ‖ = ‖ψ‖ := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have horth : ∀ a₁ a₂ : A,
      (∑ a : A, ∑ m : Fin (2 ^ l),
        star (U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩)) *
        U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩)) = if a₁ = a₂ then 1 else 0 := fun a₁ a₂ ↦ by
    have hent := congrFun (congrFun hUU (a₁, ⟨0, Nat.two_pow_pos l⟩))
      (a₂, ⟨0, Nat.two_pow_pos l⟩)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type] using hent
  have hsq : ‖aliceStep l U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    refine Complex.ofReal_injective ?_
    have hL : ((‖aliceStep l U ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ (aliceStep l U ψ) (aliceStep l U ψ) := by
      simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    have hR : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ ψ ψ := by
      simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    rw [hL, hR]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
      aliceStep_apply, Pi.star_apply, star_sum, star_mul']
    trans ∑ b : B, ∑ a₁ : A, ∑ a₂ : A,
        (∑ a : A, ∑ m : Fin (2 ^ l),
          star (U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩)) * U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩)) *
        (star (ψ.ofLp (a₁, b)) * ψ.ofLp (a₂, b))
    · simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
      trans ∑ b : B, ∑ a : A, ∑ m : Fin (2 ^ l), ∑ a₂ : A, ∑ a₁ : A,
          U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩) * ψ.ofLp (a₂, b) *
            (star (U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩)) * star (ψ.ofLp (a₁, b)))
      · trans ∑ a : A, ∑ b : B, ∑ m : Fin (2 ^ l), ∑ a₂ : A, ∑ a₁ : A,
            U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩) * ψ.ofLp (a₂, b) *
              (star (U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩)) * star (ψ.ofLp (a₁, b)))
        · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      trans ∑ a : A, ∑ a₁ : A, ∑ a₂ : A, ∑ m : Fin (2 ^ l),
          star (U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩)) * U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩) *
            (star (ψ.ofLp (a₁, b)) * ψ.ofLp (a₂, b))
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        trans ∑ a₂ : A, ∑ a₁ : A, ∑ m : Fin (2 ^ l),
            star (U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩)) * U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩) *
              (star (ψ.ofLp (a₁, b)) * ψ.ofLp (a₂, b))
        · refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
        · exact Finset.sum_comm
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_comm
    · simp_rw [horth]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single a₁ (fun a₂ _ h ↦ by simp [Ne.symm h]) (by simp)]
      simp [mul_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `bobStep` preserves the Euclidean norm when `U` is unitary. -/
theorem norm_bobStep {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (l : ℕ)
    {U : Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (B × Fin (2 ^ l)) ℂ)
    (ψ : EuclideanSpace ℂ (A × B)) :
    ‖bobStep l U ψ‖ = ‖ψ‖ := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have horth : ∀ b₁ b₂ : B,
      (∑ b : B, ∑ m : Fin (2 ^ l),
        star (U (b, m) (b₁, ⟨0, Nat.two_pow_pos l⟩)) *
        U (b, m) (b₂, ⟨0, Nat.two_pow_pos l⟩)) = if b₁ = b₂ then 1 else 0 := fun b₁ b₂ ↦ by
    have hent := congrFun (congrFun hUU (b₁, ⟨0, Nat.two_pow_pos l⟩))
      (b₂, ⟨0, Nat.two_pow_pos l⟩)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type] using hent
  have hsq : ‖bobStep l U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    refine Complex.ofReal_injective ?_
    have hL : ((‖bobStep l U ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ (bobStep l U ψ) (bobStep l U ψ) := by
      simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    have hR : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ ψ ψ := by
      simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    rw [hL, hR]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
      bobStep_apply, Pi.star_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    trans ∑ b₁ : B, ∑ b₂ : B,
        (∑ b : B, ∑ m : Fin (2 ^ l),
          star (U (b, m) (b₁, ⟨0, Nat.two_pow_pos l⟩)) * U (b, m) (b₂, ⟨0, Nat.two_pow_pos l⟩)) *
        (star (ψ.ofLp (a, b₁)) * ψ.ofLp (a, b₂))
    · simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans ∑ b : B, ∑ b₁ : B, ∑ b₂ : B, ∑ m : Fin (2 ^ l),
          star (U (b, m) (b₁, ⟨0, Nat.two_pow_pos l⟩)) * U (b, m) (b₂, ⟨0, Nat.two_pow_pos l⟩) *
            (star (ψ.ofLp (a, b₁)) * ψ.ofLp (a, b₂))
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        trans ∑ b₂ : B, ∑ b₁ : B, ∑ m : Fin (2 ^ l),
            star (U (b, m) (b₁, ⟨0, Nat.two_pow_pos l⟩)) * U (b, m) (b₂, ⟨0, Nat.two_pow_pos l⟩) *
              (star (ψ.ofLp (a, b₁)) * ψ.ofLp (a, b₂))
        · refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
        · exact Finset.sum_comm
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm
    · simp_rw [horth]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.sum_eq_single b₁ (fun b₂ _ h ↦ by simp [Ne.symm h]) (by simp)]
      simp [mul_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- An interactive multi-round quantum communication protocol between Alice (holding `x : X` and
private register `A`) and Bob (holding `y : Y` and private register `B`), ending with Bob's POVM
producing an output in `R`. -/
inductive QuantumProtocol (X Y R : Type*) [Fintype R] :
    (A B : Type) → [Fintype A] → [Fintype B] → [DecidableEq A] → [DecidableEq B] → Type _ where
  /-- Protocol terminates: Bob applies POVM `meas y` to his register `B`. -/
  | finish {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (meas : Y → POVM R B) : QuantumProtocol X Y R A B
  /-- Alice appends a fresh `l`-qubit register, applies a unitary `U x` on `A × Fin (2 ^ l)`,
  and sends the `l`-qubit register to Bob. -/
  | alice {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (l : ℕ)
      (U : X → Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ)
      (hU : ∀ x, U x ∈ Matrix.unitaryGroup (A × Fin (2 ^ l)) ℂ)
      (next : QuantumProtocol X Y R A (Fin (2 ^ l) × B)) :
      QuantumProtocol X Y R A B
  /-- Bob appends a fresh `l`-qubit register, applies a unitary `U y` on `B × Fin (2 ^ l)`,
  and sends the `l`-qubit register to Alice. -/
  | bob {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (l : ℕ)
      (U : Y → Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ)
      (hU : ∀ y, U y ∈ Matrix.unitaryGroup (B × Fin (2 ^ l)) ℂ)
      (next : QuantumProtocol X Y R (Fin (2 ^ l) × A) B) :
      QuantumProtocol X Y R A B

namespace QuantumProtocol

variable {X Y R : Type*} [Fintype R]

/-- Total number of qubits communicated across all rounds of a quantum protocol. -/
@[expose] def numQubits {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    QuantumProtocol X Y R A B → ℕ
  | .finish _ => 0
  | .alice l _ _ next => l + next.numQubits
  | .bob l _ _ next => l + next.numQubits

/-- Number of communication rounds of a quantum protocol. -/
@[expose] def numRounds {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    QuantumProtocol X Y R A B → ℕ
  | .finish _ => 0
  | .alice _ _ _ next => 1 + next.numRounds
  | .bob _ _ _ next => 1 + next.numRounds

/-- Predicate that a quantum protocol is a one-round Alice-to-Bob protocol (at most one message
from Alice to Bob, and none from Bob to Alice). -/
@[expose] def IsOneRoundAlice {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    QuantumProtocol X Y R A B → Prop
  | .finish _ => True
  | .alice _ _ _ (.finish _) => True
  | .alice _ _ _ (.alice _ _ _ _) => False
  | .alice _ _ _ (.bob _ _ _ _) => False
  | .bob _ _ _ _ => False

/-- Probability that Bob outputs `r : R` when running protocol `P` from joint state `ψ`. -/
@[expose] noncomputable def outProb {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    QuantumProtocol X Y R A B → X → Y → EuclideanSpace ℂ (A × B) → R → ℝ
  | .finish meas, _, y, ψ, r => (meas y).densityProb (partialTraceLeft (pureState ψ)) r
  | .alice l U _ next, x, y, ψ, r => next.outProb x y (aliceStep l (U x) ψ) r
  | .bob l U _ next, x, y, ψ, r => next.outProb x y (bobStep l (U y) ψ) r

/-- Output probabilities are nonnegative. -/
theorem outProb_nonneg {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : QuantumProtocol X Y R A B) (x : X) (y : Y) (ψ : EuclideanSpace ℂ (A × B)) (r : R) :
    0 ≤ P.outProb x y ψ r := by
  induction P with
  | finish meas =>
    exact (meas y).densityProb_nonneg (posSemidef_partialTraceLeft (posSemidef_pureState ψ)) r
  | alice l U _ next ih => exact ih (aliceStep l (U x) ψ)
  | bob l U _ next ih => exact ih (bobStep l (U y) ψ)

/-- Output probabilities sum to `‖ψ‖ ^ 2`. -/
theorem sum_outProb {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : QuantumProtocol X Y R A B) (x : X) (y : Y) (ψ : EuclideanSpace ℂ (A × B)) :
    ∑ r : R, P.outProb x y ψ r = ‖ψ‖ ^ 2 := by
  induction P with
  | finish meas =>
    dsimp only [outProb]
    rw [POVM.sum_densityProb, trace_partialTraceLeft, trace_pureState, Complex.ofReal_re]
  | alice l U hU next ih =>
    dsimp only [outProb]
    rw [ih, norm_aliceStep l (hU x)]
  | bob l U hU next ih =>
    dsimp only [outProb]
    rw [ih, norm_bobStep l (hU y)]

/-- Output PMF of a quantum protocol run from a unit initial state `ψ`. -/
noncomputable def outPMF {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : QuantumProtocol X Y R A B) (x : X) (y : Y) (ψ : EuclideanSpace ℂ (A × B))
    (hψ : ‖ψ‖ = 1) : PMF R :=
  PMF.ofFintype (fun r ↦ ENNReal.ofReal (P.outProb x y ψ r)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ P.outProb_nonneg x y ψ r,
      P.sum_outProb, hψ, one_pow, ENNReal.ofReal_one]

/-- Pointwise evaluation of `outPMF`. -/
@[simp]
theorem outPMF_apply {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : QuantumProtocol X Y R A B) (x : X) (y : Y) (ψ : EuclideanSpace ℂ (A × B))
    (hψ : ‖ψ‖ = 1) (r : R) :
    P.outPMF x y ψ hψ r = ENNReal.ofReal (P.outProb x y ψ r) := by
  simp [outPMF]

/-- A bundled quantum communication scheme specifying private workspace dimensions `dA, dB > 0`
and a protocol `proto` started in the computational basis product state `|0⟩_{A} ⊗ |0⟩_{B}`. -/
structure Scheme (X Y R : Type*) [Fintype R] where
  /-- Initial private register dimension for Alice. -/
  dA : ℕ
  /-- Initial private register dimension for Bob. -/
  dB : ℕ
  /-- Alice's initial register is nonempty. -/
  hdA : 0 < dA
  /-- Bob's initial register is nonempty. -/
  hdB : 0 < dB
  /-- The interactive quantum protocol. -/
  proto : QuantumProtocol X Y R (Fin dA) (Fin dB)

/-- Initial product state `|0⟩_{Fin dA} ⊗ |0⟩_{Fin dB}` of a quantum communication scheme. -/
@[expose] noncomputable def Scheme.initState (S : Scheme X Y R) :
    EuclideanSpace ℂ (Fin S.dA × Fin S.dB) :=
  ket (⟨0, S.hdA⟩, ⟨0, S.hdB⟩)

/-- The initial state of a scheme is a unit vector. -/
theorem Scheme.norm_initState (S : Scheme X Y R) : ‖S.initState‖ = 1 :=
  norm_ket _

/-- Probability that scheme `S` outputs `r` on inputs `(x, y)`. -/
@[expose] noncomputable def Scheme.prob (S : Scheme X Y R) (x : X) (y : Y) (r : R) : ℝ :=
  S.proto.outProb x y S.initState r

/-- Total qubits communicated by scheme `S`. -/
@[expose] def Scheme.numQubits (S : Scheme X Y R) : ℕ :=
  S.proto.numQubits

/-- Number of rounds of scheme `S`. -/
@[expose] def Scheme.numRounds (S : Scheme X Y R) : ℕ :=
  S.proto.numRounds

/-- Predicate that scheme `S` is a one-round Alice-to-Bob protocol. -/
@[expose] def Scheme.IsOneRoundAlice (S : Scheme X Y R) : Prop :=
  S.proto.IsOneRoundAlice

/-- A quantum scheme solves `f` on promise domain `D` with success probability at least `p`. -/
@[expose] def Scheme.SolvesWithProb (S : Scheme X Y R) (D : Set (X × Y)) (f : X → Y → R)
    (p : ℝ) : Prop :=
  ∀ x y, (x, y) ∈ D → p ≤ S.prob x y (f x y)

/-- A quantum scheme solves `f` on promise domain `D` exactly (with certainty, probability `1`). -/
@[expose] def Scheme.SolvesExact (S : Scheme X Y R) (D : Set (X × Y)) (f : X → Y → R) : Prop :=
  ∀ x y, (x, y) ∈ D → S.prob x y (f x y) = 1

/-- Every exact quantum scheme solves the problem with probability at least `p` for any `p ≤ 1`. -/
theorem Scheme.SolvesExact.solvesWithProb {S : Scheme X Y R} {D : Set (X × Y)} {f : X → Y → R}
    (h : S.SolvesExact D f) {p : ℝ} (hp : p ≤ 1) : S.SolvesWithProb D f p :=
  fun x y hxy ↦ (h x y hxy) ▸ hp

end QuantumProtocol

/-- Exact multi-round quantum communication complexity of `f` on promise domain `D`. -/
@[expose] noncomputable def quantumCC {X Y R : Type*} [Fintype R] (D : Set (X × Y))
    (f : X → Y → R) : ℕ∞ :=
  ⨅ S : {S : QuantumProtocol.Scheme X Y R // S.SolvesExact D f}, (S.1.numQubits : ℕ∞)

/-- Exact one-round (Alice to Bob) quantum communication complexity of `f` on `D`. -/
@[expose] noncomputable def oneRoundQuantumCC {X Y R : Type*} [Fintype R] (D : Set (X × Y))
    (f : X → Y → R) : ℕ∞ :=
  ⨅ S : {S : QuantumProtocol.Scheme X Y R // S.IsOneRoundAlice ∧ S.SolvesExact D f},
    (S.1.numQubits : ℕ∞)

/-- Exact `r`-round quantum communication complexity of `f` on `D`. -/
@[expose] noncomputable def rRoundQuantumCC {X Y R : Type*} [Fintype R] (r : ℕ) (D : Set (X × Y))
    (f : X → Y → R) : ℕ∞ :=
  ⨅ S : {S : QuantumProtocol.Scheme X Y R // S.numRounds ≤ r ∧ S.SolvesExact D f},
    (S.1.numQubits : ℕ∞)

/-- Multi-round quantum CC is at most one-round quantum CC. -/
theorem quantumCC_le_oneRoundQuantumCC {X Y R : Type*} [Fintype R] (D : Set (X × Y))
    (f : X → Y → R) : quantumCC D f ≤ oneRoundQuantumCC D f :=
  le_iInf fun ⟨S, _, hsol⟩ ↦ iInf_le_of_le ⟨S, hsol⟩ le_rfl

/-- Multi-round quantum CC is at most `r`-round quantum CC. -/
theorem quantumCC_le_rRoundQuantumCC {X Y R : Type*} [Fintype R] (r : ℕ) (D : Set (X × Y))
    (f : X → Y → R) : quantumCC D f ≤ rRoundQuantumCC r D f :=
  le_iInf fun ⟨S, _, hsol⟩ ↦ iInf_le_of_le ⟨S, hsol⟩ le_rfl

/-- Upper bound on `quantumCC` from an explicit scheme. -/
theorem quantumCC_le_of_scheme {X Y R : Type*} [Fintype R] {D : Set (X × Y)} {f : X → Y → R}
    (S : QuantumProtocol.Scheme X Y R) (h : S.SolvesExact D f) :
    quantumCC D f ≤ S.numQubits :=
  iInf_le (fun q : {q : QuantumProtocol.Scheme X Y R // q.SolvesExact D f} ↦ (q.1.numQubits : ℕ∞))
    ⟨S, h⟩

/-- Upper bound on `oneRoundQuantumCC` from an explicit one-round scheme. -/
theorem oneRoundQuantumCC_le_of_scheme {X Y R : Type*} [Fintype R] {D : Set (X × Y)}
    {f : X → Y → R} (S : QuantumProtocol.Scheme X Y R) (h1 : S.IsOneRoundAlice)
    (h : S.SolvesExact D f) : oneRoundQuantumCC D f ≤ S.numQubits :=
  iInf_le
    (fun q : {q : QuantumProtocol.Scheme X Y R // q.IsOneRoundAlice ∧ q.SolvesExact D f} ↦
      (q.1.numQubits : ℕ∞))
    ⟨S, h1, h⟩

/-- Upper bound on `rRoundQuantumCC` from an explicit `r`-round scheme. -/
theorem rRoundQuantumCC_le_of_scheme {X Y R : Type*} [Fintype R] {r : ℕ} {D : Set (X × Y)}
    {f : X → Y → R} (S : QuantumProtocol.Scheme X Y R) (hr : S.numRounds ≤ r)
    (h : S.SolvesExact D f) : rRoundQuantumCC r D f ≤ S.numQubits :=
  iInf_le
    (fun q : {q : QuantumProtocol.Scheme X Y R // q.numRounds ≤ r ∧ q.SolvesExact D f} ↦
      (q.1.numQubits : ℕ∞))
    ⟨S, hr, h⟩

end QuantumProtocols

section YaoKremer

variable {X Y R : Type*} [Fintype R]

/-- Final private register type of Alice at the end of a quantum protocol. -/
@[expose] def QuantumProtocol.finalA {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] : QuantumProtocol X Y R A B → Type
  | .finish _ => A
  | .alice _ _ _ next => next.finalA
  | .bob _ _ _ next => next.finalA

/-- Final private register type of Bob at the end of a quantum protocol. -/
@[expose] def QuantumProtocol.finalB {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] : QuantumProtocol X Y R A B → Type
  | .finish _ => B
  | .alice _ _ _ next => next.finalB
  | .bob _ _ _ next => next.finalB

/-- Fintype instance on `P.finalA`. -/
@[expose, instance_reducible] def QuantumProtocol.fintypeFinalA {A B : Type} [instA : Fintype A]
    [Fintype B] [DecidableEq A] [DecidableEq B] :
    (P : QuantumProtocol X Y R A B) → Fintype P.finalA
  | .finish _ => instA
  | .alice _ _ _ next => next.fintypeFinalA
  | .bob _ _ _ next => next.fintypeFinalA

/-- Fintype instance on `P.finalB`. -/
@[expose, instance_reducible] def QuantumProtocol.fintypeFinalB {A B : Type} [Fintype A]
    [instB : Fintype B] [DecidableEq A] [DecidableEq B] :
    (P : QuantumProtocol X Y R A B) → Fintype P.finalB
  | .finish _ => instB
  | .alice _ _ _ next => next.fintypeFinalB
  | .bob _ _ _ next => next.fintypeFinalB

/-- DecidableEq instance on `P.finalA`. -/
@[expose, instance_reducible] def QuantumProtocol.decEqFinalA {A B : Type} [Fintype A]
    [Fintype B] [decA : DecidableEq A] [DecidableEq B] :
    (P : QuantumProtocol X Y R A B) → DecidableEq P.finalA
  | .finish _ => decA
  | .alice _ _ _ next => next.decEqFinalA
  | .bob _ _ _ next => next.decEqFinalA

/-- DecidableEq instance on `P.finalB`. -/
@[expose, instance_reducible] def QuantumProtocol.decEqFinalB {A B : Type} [Fintype A]
    [Fintype B] [DecidableEq A] [decB : DecidableEq B] :
    (P : QuantumProtocol X Y R A B) → DecidableEq P.finalB
  | .finish _ => decB
  | .alice _ _ _ next => next.decEqFinalB
  | .bob _ _ _ next => next.decEqFinalB

/-- Nonempty witness on `P.finalA` from `[Nonempty A]`. -/
theorem QuantumProtocol.nonempty_finalA {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (P : QuantumProtocol X Y R A B) [hNA : Nonempty A] : Nonempty P.finalA := by
  revert hNA
  induction P with
  | finish _ => intro hNA; exact hNA
  | alice _ _ _ next ih => intro hNA; exact ih
  | @bob A B _ _ _ _ l _ _ next ih =>
    intro hNA
    have : Nonempty (Fin (2 ^ l) × A) := ⟨(⟨0, Nat.two_pow_pos l⟩, Classical.arbitrary A)⟩
    exact ih

/-- Nonempty witness on `P.finalB` from `[Nonempty B]`. -/
theorem QuantumProtocol.nonempty_finalB {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (P : QuantumProtocol X Y R A B) [hNB : Nonempty B] : Nonempty P.finalB := by
  revert hNB
  induction P with
  | finish _ => intro hNB; exact hNB
  | @alice A B _ _ _ _ l _ _ next ih =>
    intro hNB
    have : Nonempty (Fin (2 ^ l) × B) := ⟨(⟨0, Nat.two_pow_pos l⟩, Classical.arbitrary B)⟩
    exact ih
  | bob _ _ _ next ih => intro hNB; exact ih

/-- The final joint pure state produced by protocol `P` from initial state `ψ`. -/
@[expose] noncomputable def QuantumProtocol.finalState {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    (P : QuantumProtocol X Y R A B) → X → Y → EuclideanSpace ℂ (A × B) →
      EuclideanSpace ℂ (P.finalA × P.finalB)
  | .finish _, _, _, ψ => ψ
  | .alice l U _ next, x, y, ψ => next.finalState x y (aliceStep l (U x) ψ)
  | .bob l U _ next, x, y, ψ => next.finalState x y (bobStep l (U y) ψ)

/-- Bob's final POVM measurement at the end of protocol `P`. -/
@[expose] noncomputable def QuantumProtocol.finalMeas {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    (P : QuantumProtocol X Y R A B) → Y → @POVM R P.finalB _ P.fintypeFinalB P.decEqFinalB
  | .finish meas => meas
  | .alice _ _ _ next => next.finalMeas
  | .bob _ _ _ next => next.finalMeas

/-- `P.outProb` equals Bob's final POVM readout on `Tr_A(|P.finalState⟩⟨P.finalState|)`. -/
theorem QuantumProtocol.outProb_eq_finalMeas {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : QuantumProtocol X Y R A B) (x : X) (y : Y)
    (ψ : EuclideanSpace ℂ (A × B)) (r : R) :
    letI := P.fintypeFinalA
    letI := P.fintypeFinalB
    letI := P.decEqFinalB
    P.outProb x y ψ r =
      (P.finalMeas y).densityProb (partialTraceLeft (pureState (P.finalState x y ψ))) r := by
  induction P with
  | finish meas => rfl
  | alice l U _ next ih => exact ih (aliceStep l (U x) ψ)
  | bob l U _ next ih => exact ih (bobStep l (U y) ψ)

/-- `aliceStep` is linear in `ψ`. -/
private theorem aliceStep_add {A B : Type} [Fintype A] (l : ℕ)
    (U : Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ) (ψ₁ ψ₂ : EuclideanSpace ℂ (A × B)) :
    aliceStep l U (ψ₁ + ψ₂) = aliceStep l U ψ₁ + aliceStep l U ψ₂ := by
  ext ⟨a, m, b⟩
  simp [aliceStep_apply, mul_add, Finset.sum_add_distrib]

private theorem aliceStep_smul {A B : Type} [Fintype A] (l : ℕ)
    (U : Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ (A × B)) :
    aliceStep l U (c • ψ) = c • aliceStep l U ψ := by
  ext ⟨a, m, b⟩
  simp [aliceStep_apply, Finset.mul_sum, mul_left_comm]

private theorem aliceStep_sum {A B ι : Type} [Fintype A] (l : ℕ)
    (U : Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ) (s : Finset ι)
    (f : ι → EuclideanSpace ℂ (A × B)) :
    aliceStep l U (∑ i ∈ s, f i) = ∑ i ∈ s, aliceStep l U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ⟨a, m, b⟩; simp [aliceStep_apply]
  | insert i s hi ih => rw [Finset.sum_insert hi, aliceStep_add, ih, Finset.sum_insert hi]

private theorem bobStep_add {A B : Type} [Fintype B] (l : ℕ)
    (U : Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ) (ψ₁ ψ₂ : EuclideanSpace ℂ (A × B)) :
    bobStep l U (ψ₁ + ψ₂) = bobStep l U ψ₁ + bobStep l U ψ₂ := by
  ext ⟨⟨m, a⟩, b⟩
  simp [bobStep_apply, mul_add, Finset.sum_add_distrib]

private theorem bobStep_smul {A B : Type} [Fintype B] (l : ℕ)
    (U : Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ (A × B)) :
    bobStep l U (c • ψ) = c • bobStep l U ψ := by
  ext ⟨⟨m, a⟩, b⟩
  simp [bobStep_apply, Finset.mul_sum, mul_left_comm]

private theorem bobStep_sum {A B ι : Type} [Fintype B] (l : ℕ)
    (U : Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ) (s : Finset ι)
    (f : ι → EuclideanSpace ℂ (A × B)) :
    bobStep l U (∑ i ∈ s, f i) = ∑ i ∈ s, bobStep l U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ⟨⟨m, a⟩, b⟩; simp [bobStep_apply]
  | insert i s hi ih => rw [Finset.sum_insert hi, bobStep_add, ih, Finset.sum_insert hi]

/-- `P.finalState` is linear in its initial state `ψ`. -/
private theorem QuantumProtocol.finalState_sum {A B ι : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : QuantumProtocol X Y R A B) (x : X) (y : Y)
    (s : Finset ι) (f : ι → EuclideanSpace ℂ (A × B)) :
    P.finalState x y (∑ i ∈ s, f i) = ∑ i ∈ s, P.finalState x y (f i) := by
  induction P with
  | finish _ => rfl
  | alice l U _ next ih =>
    simp only [QuantumProtocol.finalState, aliceStep_sum]
    exact ih (fun i ↦ aliceStep l (U x) (f i))
  | bob l U _ next ih =>
    simp only [QuantumProtocol.finalState, bobStep_sum]
    exact ih (fun i ↦ bobStep l (U y) (f i))

private theorem QuantumProtocol.finalState_smul {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : QuantumProtocol X Y R A B) (x : X) (y : Y)
    (c : ℂ) (ψ : EuclideanSpace ℂ (A × B)) :
    P.finalState x y (c • ψ) = c • P.finalState x y ψ := by
  induction P with
  | finish _ => rfl
  | alice l U _ next ih => simp only [QuantumProtocol.finalState, aliceStep_smul]; exact ih _
  | bob l U _ next ih => simp only [QuantumProtocol.finalState, bobStep_smul]; exact ih _

/-- Tensor product of two pure states as a bipartite vector in `EuclideanSpace ℂ (A × B)`. -/
@[expose] noncomputable def tensorKet {A B : Type}
    (u : EuclideanSpace ℂ A) (v : EuclideanSpace ℂ B) : EuclideanSpace ℂ (A × B) :=
  WithLp.toLp 2 fun p ↦ u.ofLp p.1 * v.ofLp p.2

@[simp]
theorem tensorKet_apply {A B : Type}
    (u : EuclideanSpace ℂ A) (v : EuclideanSpace ℂ B) (a : A) (b : B) :
    (tensorKet u v).ofLp (a, b) = u.ofLp a * v.ofLp b :=
  rfl

private theorem norm_tensorKet {A B : Type} [Fintype A] [Fintype B]
    (u : EuclideanSpace ℂ A) (v : EuclideanSpace ℂ B) :
    ‖tensorKet u v‖ = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    simp [tensorKet, mul_pow]

/-- **Yao–Kremer Lemma**: the final joint state of an `ℓ`-qubit interactive
quantum protocol started from a product state `|ψ_A⟩ ⊗ |ψ_B⟩` decomposes as a sum of `2 ^ ℓ`
weighted product states `α_u(x) β_u(y) |A_u(x)⟩ ⊗ |B_u(y)⟩` with unit vectors and weights of
modulus at most `1`. -/
theorem yao_kremer_decomposition {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [Nonempty A] [Nonempty B] (P : QuantumProtocol X Y R A B)
    (ψA : EuclideanSpace ℂ A) (ψB : EuclideanSpace ℂ B) (hA : ‖ψA‖ = 1) (hB : ‖ψB‖ = 1) :
    letI := P.fintypeFinalA
    letI := P.fintypeFinalB
    ∃ (α : X → Fin (2 ^ P.numQubits) → ℂ) (β : Y → Fin (2 ^ P.numQubits) → ℂ)
      (ketA : X → Fin (2 ^ P.numQubits) → EuclideanSpace ℂ P.finalA)
      (ketB : Y → Fin (2 ^ P.numQubits) → EuclideanSpace ℂ P.finalB),
      (∀ x u, ‖α x u‖ ≤ 1) ∧ (∀ y u, ‖β y u‖ ≤ 1) ∧
      (∀ x u, ‖ketA x u‖ = 1) ∧ (∀ y u, ‖ketB y u‖ = 1) ∧
      ∀ x y, P.finalState x y (tensorKet ψA ψB) =
        WithLp.toLp 2 fun p ↦
          ∑ u : Fin (2 ^ P.numQubits),
            α x u * β y u * (ketA x u).ofLp p.1 * (ketB y u).ofLp p.2 := by
  suffices hgen : ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (P : QuantumProtocol X Y R A B) [Nonempty A] [Nonempty B]
      (ψA : X → EuclideanSpace ℂ A) (ψB : Y → EuclideanSpace ℂ B),
      (∀ x, ‖ψA x‖ = 1) → (∀ y, ‖ψB y‖ = 1) →
      letI := P.fintypeFinalA
      letI := P.fintypeFinalB
      ∃ (α : X → Fin (2 ^ P.numQubits) → ℂ) (β : Y → Fin (2 ^ P.numQubits) → ℂ)
        (ketA : X → Fin (2 ^ P.numQubits) → EuclideanSpace ℂ P.finalA)
        (ketB : Y → Fin (2 ^ P.numQubits) → EuclideanSpace ℂ P.finalB),
        (∀ x u, ‖α x u‖ ≤ 1) ∧ (∀ y u, ‖β y u‖ ≤ 1) ∧
        (∀ x u, ‖ketA x u‖ = 1) ∧ (∀ y u, ‖ketB y u‖ = 1) ∧
        ∀ x y, P.finalState x y (tensorKet (ψA x) (ψB y)) =
          WithLp.toLp 2 fun p ↦
            ∑ u : Fin (2 ^ P.numQubits),
              α x u * β y u * (ketA x u).ofLp p.1 * (ketB y u).ofLp p.2 by
    exact hgen P (fun _ ↦ ψA) (fun _ ↦ ψB) (fun _ ↦ hA) (fun _ ↦ hB)
  intro A B _ _ _ _ P
  induction P with
  | finish meas =>
    intro _ _ ψA ψB hψA hψB
    refine ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun x _ ↦ ψA x, fun y _ ↦ ψB y,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun x _ ↦ hψA x, fun y _ ↦ hψB y, fun x y ↦ ?_⟩
    ext ⟨a, b⟩
    change (tensorKet (ψA x) (ψB y)).ofLp (a, b) =
      ∑ _ : Fin 1, (1 : ℂ) * 1 * (ψA x).ofLp a * (ψB y).ofLp b
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    exact tensorKet_apply (ψA x) (ψB y) a b
  | @alice A B _ _ _ _ l U hU next ih =>
    intro hNA hNB ψA ψB hψA hψB
    have : Nonempty (Fin (2 ^ l) × B) := ⟨(⟨0, Nat.two_pow_pos l⟩, Classical.arbitrary B)⟩
    have hstep : ∀ x, ∃ (c : Fin (2 ^ l) → ℂ) (u' : Fin (2 ^ l) → EuclideanSpace ℂ A),
        (∀ m, ‖c m‖ ≤ 1) ∧ (∀ m, ‖u' m‖ = 1) ∧
        ∀ y, aliceStep l (U x) (tensorKet (ψA x) (ψB y)) =
          ∑ m : Fin (2 ^ l), c m • tensorKet (u' m) (tensorKet (ket m) (ψB y)) := fun x ↦ by
      let slice : Fin (2 ^ l) → EuclideanSpace ℂ A := fun m ↦
        WithLp.toLp 2 fun a ↦ ∑ a' : A, U x (a, m) (a', ⟨0, Nat.two_pow_pos l⟩) * (ψA x).ofLp a'
      have hsum_sq : ∑ m : Fin (2 ^ l), ‖slice m‖ ^ 2 = 1 := by
        let ψ₀ : EuclideanSpace ℂ (A × Unit) := tensorKet (ψA x) (ket ())
        have hψ₀ : ‖ψ₀‖ = 1 := by rw [norm_tensorKet, hψA x, norm_ket, mul_one]
        have hnorm := norm_aliceStep l (hU x) ψ₀
        rw [hψ₀] at hnorm
        have hsq := congrArg (· ^ 2) hnorm
        rw [one_pow, EuclideanSpace.norm_sq_eq] at hsq
        simp_rw [Fintype.sum_prod_type] at hsq
        simp only [Finset.univ_unique, Finset.sum_singleton] at hsq
        rw [← hsq, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [aliceStep_apply, slice, ψ₀, tensorKet, ket_apply]
      have hslice_le : ∀ m, ‖slice m‖ ≤ 1 := fun m ↦ by
        have hle : ‖slice m‖ ^ 2 ≤ 1 :=
          (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖slice k‖)
            (Finset.mem_univ m)).trans_eq hsum_sq
        nlinarith [norm_nonneg (slice m)]
      let e₀ : EuclideanSpace ℂ A := ket (Classical.arbitrary A)
      let c' : Fin (2 ^ l) → ℂ := fun m ↦ (‖slice m‖ : ℂ)
      let u'' : Fin (2 ^ l) → EuclideanSpace ℂ A := fun m ↦
        if ‖slice m‖ = 0 then e₀ else ((‖slice m‖⁻¹ : ℝ) : ℂ) • slice m
      refine ⟨c', u'', fun m ↦ by simp [c', hslice_le m], fun m ↦ ?_, fun y ↦ ?_⟩
      · dsimp only [u'']
        split_ifs with h0
        · exact norm_ket _
        · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h0]
      · ext ⟨a, m, b⟩
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single m]
        · simp only [aliceStep_apply, tensorKet_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, ket_apply, ↓reduceIte, one_mul, c', u'']
          split_ifs with h0
          · have ha0 : (slice m).ofLp a = 0 := by rw [norm_eq_zero.mp h0]; rfl
            simp only [slice] at ha0
            simp only [h0, Complex.ofReal_zero, zero_mul]
            calc
              ∑ a' : A, U x (a, m) (a', ⟨0, Nat.two_pow_pos l⟩) * ((ψA x).ofLp a' * (ψB y).ofLp b)
                  = (∑ a' : A, U x (a, m) (a', ⟨0, Nat.two_pow_pos l⟩) * (ψA x).ofLp a') *
                      (ψB y).ofLp b := by
                    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = 0 := by rw [ha0, zero_mul]
          · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, slice]
            have hcan : (‖slice m‖ : ℂ) * ((‖slice m‖⁻¹ : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one]
            calc
              ∑ a' : A, U x (a, m) (a', ⟨0, Nat.two_pow_pos l⟩) * ((ψA x).ofLp a' * (ψB y).ofLp b)
                  = (∑ a' : A, U x (a, m) (a', ⟨0, Nat.two_pow_pos l⟩) * (ψA x).ofLp a') *
                      (ψB y).ofLp b := by
                    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = (‖slice m‖ : ℂ) * (((‖slice m‖⁻¹ : ℝ) : ℂ) *
                    (∑ a' : A, U x (a, m) (a', ⟨0, Nat.two_pow_pos l⟩) * (ψA x).ofLp a') *
                    (ψB y).ofLp b) := by
                    rw [← mul_assoc, ← mul_assoc, hcan, one_mul]
        · intro k _ hk; simp [tensorKet_apply, ket_apply, Ne.symm hk]
        · simp
    choose c u' hc hu' hdecomp using hstep
    let _ := next.fintypeFinalA
    let _ := next.fintypeFinalB
    have hih : ∀ m : Fin (2 ^ l),
        ∃ (αm : X → Fin (2 ^ next.numQubits) → ℂ) (βm : Y → Fin (2 ^ next.numQubits) → ℂ)
          (ketAm : X → Fin (2 ^ next.numQubits) → EuclideanSpace ℂ next.finalA)
          (ketBm : Y → Fin (2 ^ next.numQubits) → EuclideanSpace ℂ next.finalB),
          (∀ x w, ‖αm x w‖ ≤ 1) ∧ (∀ y w, ‖βm y w‖ ≤ 1) ∧
          (∀ x w, ‖ketAm x w‖ = 1) ∧ (∀ y w, ‖ketBm y w‖ = 1) ∧
          ∀ x y, next.finalState x y (tensorKet (u' x m) (tensorKet (ket m) (ψB y))) =
            WithLp.toLp 2 fun p ↦
              ∑ w : Fin (2 ^ next.numQubits),
                αm x w * βm y w * (ketAm x w).ofLp p.1 * (ketBm y w).ofLp p.2 := fun m ↦
      ih (fun x ↦ u' x m) (fun y ↦ tensorKet (ket m) (ψB y)) (fun x ↦ hu' x m)
        (fun y ↦ by rw [norm_tensorKet, norm_ket, hψB y, one_mul])
    choose αm βm ketAm ketBm hαm hβm hAm hBm hnext using hih
    let e : Fin (2 ^ (l + next.numQubits)) ≃ Fin (2 ^ l) × Fin (2 ^ next.numQubits) :=
      (finCongr (pow_add 2 l next.numQubits)).trans finProdFinEquiv.symm
    refine ⟨fun x u ↦ c x (e u).1 * αm (e u).1 x (e u).2,
      fun y u ↦ βm (e u).1 y (e u).2,
      fun x u ↦ ketAm (e u).1 x (e u).2,
      fun y u ↦ ketBm (e u).1 y (e u).2,
      fun x u ↦ by
        rw [norm_mul]
        exact (mul_le_mul (hc x _) (hαm _ x _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1),
      fun y u ↦ hβm _ y _,
      fun x u ↦ hAm _ x _,
      fun y u ↦ hBm _ y _,
      fun x y ↦ ?_⟩
    simp only [QuantumProtocol.finalState, hdecomp x y, QuantumProtocol.finalState_sum,
      QuantumProtocol.finalState_smul]
    ext ⟨a, b⟩
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hnext, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine (Finset.sum_congr rfl fun p _ ↦ by ring).trans
      (Equiv.sum_comp e fun p ↦
        c x p.1 * αm p.1 x p.2 * βm p.1 y p.2 * (ketAm p.1 x p.2).ofLp a *
          (ketBm p.1 y p.2).ofLp b).symm
  | @bob A B _ _ _ _ l U hU next ih =>
    intro hNA hNB ψA ψB hψA hψB
    have : Nonempty (Fin (2 ^ l) × A) := ⟨(⟨0, Nat.two_pow_pos l⟩, Classical.arbitrary A)⟩
    have hstep : ∀ y, ∃ (c : Fin (2 ^ l) → ℂ) (v' : Fin (2 ^ l) → EuclideanSpace ℂ B),
        (∀ m, ‖c m‖ ≤ 1) ∧ (∀ m, ‖v' m‖ = 1) ∧
        ∀ x, bobStep l (U y) (tensorKet (ψA x) (ψB y)) =
          ∑ m : Fin (2 ^ l), c m • tensorKet (tensorKet (ket m) (ψA x)) (v' m) := fun y ↦ by
      let slice : Fin (2 ^ l) → EuclideanSpace ℂ B := fun m ↦
        WithLp.toLp 2 fun b ↦ ∑ b' : B, U y (b, m) (b', ⟨0, Nat.two_pow_pos l⟩) * (ψB y).ofLp b'
      have hsum_sq : ∑ m : Fin (2 ^ l), ‖slice m‖ ^ 2 = 1 := by
        let ψ₀ : EuclideanSpace ℂ (Unit × B) := tensorKet (ket ()) (ψB y)
        have hψ₀ : ‖ψ₀‖ = 1 := by rw [norm_tensorKet, norm_ket, hψB y, one_mul]
        have hnorm := norm_bobStep l (hU y) ψ₀
        rw [hψ₀] at hnorm
        have hsq := congrArg (· ^ 2) hnorm
        rw [one_pow, EuclideanSpace.norm_sq_eq] at hsq
        simp_rw [Fintype.sum_prod_type] at hsq
        simp only [Finset.univ_unique, Finset.sum_singleton] at hsq
        rw [← hsq]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [bobStep_apply, slice, ψ₀, tensorKet, ket_apply]
      have hslice_le : ∀ m, ‖slice m‖ ≤ 1 := fun m ↦ by
        have hle : ‖slice m‖ ^ 2 ≤ 1 :=
          (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖slice k‖)
            (Finset.mem_univ m)).trans_eq hsum_sq
        nlinarith [norm_nonneg (slice m)]
      let e₀ : EuclideanSpace ℂ B := ket (Classical.arbitrary B)
      let c' : Fin (2 ^ l) → ℂ := fun m ↦ (‖slice m‖ : ℂ)
      let v'' : Fin (2 ^ l) → EuclideanSpace ℂ B := fun m ↦
        if ‖slice m‖ = 0 then e₀ else ((‖slice m‖⁻¹ : ℝ) : ℂ) • slice m
      refine ⟨c', v'', fun m ↦ by simp [c', hslice_le m], fun m ↦ ?_, fun x ↦ ?_⟩
      · dsimp only [v'']
        split_ifs with h0
        · exact norm_ket _
        · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h0]
      · ext ⟨⟨m, a⟩, b⟩
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single m]
        · simp only [bobStep_apply, tensorKet_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, ket_apply, ↓reduceIte, one_mul, c', v'']
          split_ifs with h0
          · have hb0 : (slice m).ofLp b = 0 := by rw [norm_eq_zero.mp h0]; rfl
            simp only [slice] at hb0
            simp only [h0, Complex.ofReal_zero, zero_mul]
            calc
              ∑ b' : B, U y (b, m) (b', ⟨0, Nat.two_pow_pos l⟩) * ((ψA x).ofLp a * (ψB y).ofLp b')
                  = (ψA x).ofLp a *
                      ∑ b' : B, U y (b, m) (b', ⟨0, Nat.two_pow_pos l⟩) * (ψB y).ofLp b' := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = 0 := by rw [hb0, mul_zero]
          · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, slice]
            have hcan : (‖slice m‖ : ℂ) * ((‖slice m‖⁻¹ : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one]
            calc
              ∑ b' : B, U y (b, m) (b', ⟨0, Nat.two_pow_pos l⟩) * ((ψA x).ofLp a * (ψB y).ofLp b')
                  = ((‖slice m‖ : ℂ) * ((‖slice m‖⁻¹ : ℝ) : ℂ)) * ((ψA x).ofLp a *
                      ∑ b' : B, U y (b, m) (b', ⟨0, Nat.two_pow_pos l⟩) * (ψB y).ofLp b') := by
                    rw [hcan, one_mul, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = (‖slice m‖ : ℂ) * ((ψA x).ofLp a * (((‖slice m‖⁻¹ : ℝ) : ℂ) *
                    ∑ b' : B, U y (b, m) (b', ⟨0, Nat.two_pow_pos l⟩) * (ψB y).ofLp b')) := by ring
        · intro k _ hk; simp [tensorKet_apply, ket_apply, Ne.symm hk]
        · simp
    choose c v' hc hv' hdecomp using hstep
    let _ := next.fintypeFinalA
    let _ := next.fintypeFinalB
    have hih : ∀ m : Fin (2 ^ l),
        ∃ (αm : X → Fin (2 ^ next.numQubits) → ℂ) (βm : Y → Fin (2 ^ next.numQubits) → ℂ)
          (ketAm : X → Fin (2 ^ next.numQubits) → EuclideanSpace ℂ next.finalA)
          (ketBm : Y → Fin (2 ^ next.numQubits) → EuclideanSpace ℂ next.finalB),
          (∀ x w, ‖αm x w‖ ≤ 1) ∧ (∀ y w, ‖βm y w‖ ≤ 1) ∧
          (∀ x w, ‖ketAm x w‖ = 1) ∧ (∀ y w, ‖ketBm y w‖ = 1) ∧
          ∀ x y, next.finalState x y (tensorKet (tensorKet (ket m) (ψA x)) (v' y m)) =
            WithLp.toLp 2 fun p ↦
              ∑ w : Fin (2 ^ next.numQubits),
                αm x w * βm y w * (ketAm x w).ofLp p.1 * (ketBm y w).ofLp p.2 := fun m ↦
      ih (fun x ↦ tensorKet (ket m) (ψA x)) (fun y ↦ v' y m)
        (fun x ↦ by rw [norm_tensorKet, norm_ket, hψA x, one_mul]) (fun y ↦ hv' y m)
    choose αm βm ketAm ketBm hαm hβm hAm hBm hnext using hih
    let e : Fin (2 ^ (l + next.numQubits)) ≃ Fin (2 ^ l) × Fin (2 ^ next.numQubits) :=
      (finCongr (pow_add 2 l next.numQubits)).trans finProdFinEquiv.symm
    refine ⟨fun x u ↦ αm (e u).1 x (e u).2,
      fun y u ↦ c y (e u).1 * βm (e u).1 y (e u).2,
      fun x u ↦ ketAm (e u).1 x (e u).2,
      fun y u ↦ ketBm (e u).1 y (e u).2,
      fun x u ↦ hαm _ x _,
      fun y u ↦ by
        rw [norm_mul]
        exact (mul_le_mul (hc y _) (hβm _ y _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1),
      fun x u ↦ hAm _ x _,
      fun y u ↦ hBm _ y _,
      fun x y ↦ ?_⟩
    simp only [QuantumProtocol.finalState, hdecomp y x, QuantumProtocol.finalState_sum,
      QuantumProtocol.finalState_smul]
    ext ⟨a, b⟩
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hnext, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine (Finset.sum_congr rfl fun p _ ↦ by ring).trans
      (Equiv.sum_comp e fun p ↦
        αm p.1 x p.2 * (c y p.1 * βm p.1 y p.2) * (ketAm p.1 x p.2).ofLp a *
          (ketBm p.1 y p.2).ofLp b).symm

/-- For any POVM effect `E` (`0 ≤ E ≤ 1`) and unit vectors `u, v`, `‖⟪u, E v⟫‖ ≤ 1`. -/
private theorem norm_inner_povm_le_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM R κ) (r : R) {u v : EuclideanSpace ℂ κ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖∑ b₁ : κ, ∑ b₂ : κ, star (u.ofLp b₁) * M.effect r b₁ b₂ * v.ofLp b₂‖ ≤ 1 := by
  classical
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (M.posSemidef r).nonneg
  rw [Matrix.star_eq_conjTranspose] at hL
  let Lu : EuclideanSpace ℂ κ := WithLp.toLp 2 (L *ᵥ u.ofLp)
  let Lv : EuclideanSpace ℂ κ := WithLp.toLp 2 (L *ᵥ v.ofLp)
  have hinner : (∑ b₁ : κ, ∑ b₂ : κ, star (u.ofLp b₁) * M.effect r b₁ b₂ * v.ofLp b₂) =
      inner ℂ Lu Lv := by
    rw [hL, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply]
    have hrhs : ∑ k : κ, Lv.ofLp k * star (Lu.ofLp k) =
        ∑ k : κ, (∑ b₂ : κ, L k b₂ * v.ofLp b₂) *
          (∑ b₁ : κ, star (u.ofLp b₁) * star (L k b₁)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Lu, Lv, Matrix.mulVec, dotProduct, star_sum, star_mul']
      congr 1
      exact Finset.sum_congr rfl fun b₁ _ ↦ mul_comm _ _
    rw [hrhs]
    calc
      ∑ b₁ : κ, ∑ b₂ : κ, star (u.ofLp b₁) * (Lᴴ * L) b₁ b₂ * v.ofLp b₂
          = ∑ b₁ : κ, ∑ b₂ : κ, ∑ k : κ,
              star (u.ofLp b₁) * (star (L k b₁) * L k b₂) * v.ofLp b₂ := by
            refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ k : κ, ∑ b₂ : κ, ∑ b₁ : κ,
              (L k b₂ * v.ofLp b₂) * (star (u.ofLp b₁) * star (L k b₁)) := by
            trans ∑ b₁ : κ, ∑ k : κ, ∑ b₂ : κ,
                star (u.ofLp b₁) * (star (L k b₁) * L k b₂) * v.ofLp b₂
            · exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ by ring
      _ = ∑ k : κ, (∑ b₂ : κ, L k b₂ * v.ofLp b₂) *
            (∑ b₁ : κ, star (u.ofLp b₁) * star (L k b₁)) := by
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul_sum ..).symm
  have hnorm_le : ∀ w : EuclideanSpace ℂ κ, ‖w‖ = 1 → ‖WithLp.toLp 2 (L *ᵥ w.ofLp)‖ ≤ 1 := by
    intro w hw
    have hsq : ‖WithLp.toLp 2 (L *ᵥ w.ofLp)‖ ^ 2 = M.densityProb (pureState w) r := by
      have h1 : ((‖WithLp.toLp 2 (L *ᵥ w.ofLp)‖ ^ 2 : ℝ) : ℂ) =
          (M.effect r * pureState w).trace := by
        have hns : ((‖WithLp.toLp 2 (L *ᵥ w.ofLp)‖ ^ 2 : ℝ) : ℂ) =
            inner ℂ (WithLp.toLp 2 (L *ᵥ w.ofLp)) (WithLp.toLp 2 (L *ᵥ w.ofLp)) := by
          rw [inner_self_eq_norm_sq_to_K]; exact Complex.ofReal_pow _ 2
        rw [hns, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hL, Matrix.trace]
        simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul',
          Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply]
        simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
        trans ∑ b₁ : κ, ∑ b₂ : κ, ∑ k : κ,
            (L k b₂ * w.ofLp b₂) * (star (L k b₁) * star (w.ofLp b₁))
        · trans ∑ k : κ, ∑ b₁ : κ, ∑ b₂ : κ,
              (L k b₂ * w.ofLp b₂) * (star (L k b₁) * star (w.ofLp b₁))
          · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm
        · exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
      have hre := congrArg Complex.re h1
      rw [Complex.ofReal_re] at hre
      exact hre
    have hprob_le : M.densityProb (pureState w) r ≤ 1 := by
      have hs := M.sum_densityProb (pureState w)
      rw [trace_pureState, hw, one_pow, Complex.ofReal_one, Complex.one_re] at hs
      have hle := Finset.single_le_sum (fun s _ ↦ M.densityProb_nonneg (posSemidef_pureState w) s)
        (Finset.mem_univ r)
      linarith
    rw [← hsq] at hprob_le
    nlinarith [norm_nonneg (WithLp.toLp 2 (L *ᵥ w.ofLp))]
  rw [hinner]
  calc
    ‖inner ℂ Lu Lv‖ ≤ ‖Lu‖ * ‖Lv‖ := norm_inner_le_norm Lu Lv
    _ ≤ 1 * 1 := mul_le_mul (hnorm_le u hu) (hnorm_le v hv) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Quantizing a real number in `[-1, 1]` to `m + 2` bits achieves error at most `2 ^ (-m : ℤ)`. -/
private noncomputable def quantizeReal (m : ℕ) (x : ℝ) : Fin (2 ^ (m + 2)) :=
  let k : ℤ := Int.floor ((x + 1) * (2 : ℝ) ^ m)
  ⟨min (max k 0).toNat (2 ^ (m + 2) - 1), by
    have hpos : 0 < 2 ^ (m + 2) := Nat.two_pow_pos (m + 2)
    omega⟩

private noncomputable def dequantizeReal (m : ℕ) (idx : Fin (2 ^ (m + 2))) : ℝ :=
  (idx.val : ℝ) / (2 : ℝ) ^ m - 1

private theorem abs_dequantize_quantize_le (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |dequantizeReal m (quantizeReal m x) - x| ≤ ((2 : ℝ) ^ m)⁻¹ := by
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hx1 : 0 ≤ x + 1 := by linarith [(abs_le.mp hx).1]
  have hx2 : x + 1 ≤ 2 := by linarith [(abs_le.mp hx).2]
  let y : ℝ := (x + 1) * (2 : ℝ) ^ m
  have hy0 : 0 ≤ y := mul_nonneg hx1 h2m.le
  have hy_le : y ≤ 2 * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hx2 h2m.le
  have hfl0 : (0 : ℤ) ≤ Int.floor y := Int.floor_nonneg.mpr hy0
  have hfl_le : (Int.floor y).toNat ≤ 2 ^ (m + 2) - 1 := by
    have h1 : (Int.floor y : ℝ) ≤ y := Int.floor_le y
    have h2 : (Int.floor y : ℝ) ≤ 2 * (2 : ℝ) ^ m := h1.trans hy_le
    have h3 : ((Int.floor y).toNat : ℝ) = (Int.floor y : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl0
    have h4 : ((Int.floor y).toNat : ℝ) ≤ (2 ^ (m + 1) : ℕ) := by
      rw [h3, Nat.cast_pow, Nat.cast_ofNat, pow_succ']; exact h2
    have h5 : (Int.floor y).toNat ≤ 2 ^ (m + 1) := by exact_mod_cast h4
    have h6 : 2 ^ (m + 1) < 2 ^ (m + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hval : ((quantizeReal m x).val : ℝ) = (Int.floor y : ℝ) := by
    change ((min (max (Int.floor y) 0).toNat (2 ^ (m + 2) - 1) : ℕ) : ℝ) = (Int.floor y : ℝ)
    rw [max_eq_left hfl0, min_eq_left hfl_le]
    exact_mod_cast Int.toNat_of_nonneg hfl0
  rw [dequantizeReal, hval]
  have hlo : y - 1 < (Int.floor y : ℝ) := Int.sub_one_lt_floor y
  have hhi : (Int.floor y : ℝ) ≤ y := Int.floor_le y
  rw [abs_le]
  constructor
  · have : (Int.floor y : ℝ) / (2 : ℝ) ^ m - (x + 1) ≥ -((2 : ℝ) ^ m)⁻¹ := by
      rw [ge_iff_le, neg_le_sub_iff_le_add]
      have : (x + 1) - ((2 : ℝ) ^ m)⁻¹ = (y - 1) / (2 : ℝ) ^ m := by
        dsimp [y]; field_simp [h2m.ne']
      linarith [div_le_div_of_nonneg_right hlo.le h2m.le]
    linarith
  · have : (Int.floor y : ℝ) / (2 : ℝ) ^ m ≤ x + 1 := by
      rw [div_le_iff₀ h2m]; exact hhi
    linarith [inv_nonneg.mpr h2m.le]

/-- Bijection `Fin (2 ^ k) ≃ (Fin k → Bool)` for encoding finite indices into bit strings. -/
private def finTwoPowEquivBits (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) :=
  { toFun := fun n i ↦ Nat.testBit n.val i.val
    invFun := fun b ↦ ⟨∑ i : Fin k, if b i then 2 ^ i.val else 0, by
      have hle : (∑ i : Fin k, if b i then 2 ^ i.val else 0) ≤ ∑ i : Fin k, 2 ^ i.val :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
      have hgeom : ∑ i : Fin k, 2 ^ i.val = 2 ^ k - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i)]
        have := Nat.geomSum_eq (by norm_num : 2 ≤ 2) k
        omega
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      omega⟩
    left_inv := fun n ↦ by
      ext
      dsimp only
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit n.val i then 2 ^ i else 0)]
      have hrec : ∀ m (a : ℕ), a < 2 ^ m →
          (∑ i ∈ Finset.range m, if Nat.testBit a i then 2 ^ i else 0) = a := by
        intro m
        induction m with
        | zero => intro a ha; simp at ha; simp [ha]
        | succ m ih =>
          intro a ha
          rw [Finset.sum_range_succ']
          have hdiv : a / 2 < 2 ^ m := by rw [pow_succ'] at ha; omega
          have hshift : ∀ i, Nat.testBit a (i + 1) = Nat.testBit (a / 2) i := fun i ↦ by
            rw [Nat.testBit_succ]
          simp_rw [hshift, pow_succ']
          have hmul : (∑ x ∈ Finset.range m, if Nat.testBit (a / 2) x then 2 * 2 ^ x else 0) =
              2 * ∑ x ∈ Finset.range m, if Nat.testBit (a / 2) x then 2 ^ x else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
          rw [hmul, ih (a / 2) hdiv]
          have h0 : Nat.testBit a 0 = decide (a % 2 = 1) := by
            simp [Nat.testBit_zero]
          rw [h0]
          split_ifs with h
          · simp only [decide_eq_true_eq] at h; omega
          · simp only [decide_eq_true_eq] at h; omega
      exact hrec k n.val n.isLt
    right_inv := fun b ↦ by
      funext i
      dsimp only
      have hbit : ∀ m (f : Fin m → Bool) (j : Fin m),
          Nat.testBit (∑ r : Fin m, if f r then 2 ^ r.val else 0) j.val = f j := by
        intro m
        induction m with
        | zero => intro _ j; exact Fin.elim0 j
        | succ m ih =>
          intro f j
          rw [Fin.sum_univ_succ]
          have heven : ∑ r : Fin m, (if f r.succ then 2 ^ r.succ.val else 0) =
              2 * ∑ r : Fin m, (if f r.succ then 2 ^ r.val else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by
              simp only [Fin.val_succ, pow_succ']; split_ifs <;> ring
          rw [heven]
          cases j using Fin.cases with
          | zero =>
            simp only [Fin.val_zero, Nat.testBit_zero, pow_zero]
            cases f 0 <;> simp
          | succ j =>
            simp only [Fin.val_succ, Nat.testBit_succ, Fin.val_zero, pow_zero]
            have hdiv : ((if f 0 then 1 else 0) +
                2 * ∑ r : Fin m, if f r.succ then 2 ^ r.val else 0) / 2 =
                ∑ r : Fin m, if f r.succ then 2 ^ r.val else 0 := by
              cases f 0
              · simp
              · simp; omega
            rw [hdiv]
            exact ih (fun r ↦ f r.succ) j
      exact hbit k b i }

end YaoKremer

section InteractiveHolevo

/-- No-signaling: `aliceStep l U ψ` does not change Bob's reduced state on `B` after tracing out
both `A` and the message register `Fin (2 ^ l)`. -/
private theorem partialTraceLeft_partialTraceLeft_aliceStep {A B : Type} [Fintype A]
    [DecidableEq A] (l : ℕ) {U : Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (A × Fin (2 ^ l)) ℂ) (ψ : EuclideanSpace ℂ (A × B)) :
    partialTraceLeft (partialTraceLeft (pureState (aliceStep l U ψ))) =
      partialTraceLeft (pureState ψ) := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have horth : ∀ a₁ a₂ : A,
      (∑ a : A, ∑ m : Fin (2 ^ l),
        U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩) *
        star (U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩))) = if a₁ = a₂ then 1 else 0 := fun a₁ a₂ ↦ by
    have hent := congrFun (congrFun hUU (a₂, ⟨0, Nat.two_pow_pos l⟩))
      (a₁, ⟨0, Nat.two_pow_pos l⟩)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Prod.mk.injEq, and_true] at hent
    convert hent using 1
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    · by_cases h : a₁ = a₂ <;> simp [h, eq_comm]
  ext b₁ b₂
  simp only [partialTraceLeft_apply, pureState_apply, aliceStep_apply, star_sum, star_mul']
  have hrearr :
      (∑ m : Fin (2 ^ l), ∑ a : A,
        (∑ a₁ : A, U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩) * ψ.ofLp (a₁, b₁)) *
        (∑ a₂ : A, star (U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩)) * star (ψ.ofLp (a₂, b₂)))) =
      ∑ a₁ : A, ∑ a₂ : A,
        (∑ a : A, ∑ m : Fin (2 ^ l),
          U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩) * star (U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩))) *
        (ψ.ofLp (a₁, b₁) * star (ψ.ofLp (a₂, b₂))) := by
    simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ a : A, ∑ a₁ : A, ∑ a₂ : A, ∑ m : Fin (2 ^ l),
        U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩) * star (U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩)) *
          (ψ.ofLp (a₁, b₁) * star (ψ.ofLp (a₂, b₂)))
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_comm
  rw [hrearr]
  simp_rw [horth]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [Finset.sum_eq_single a₁ (fun a₂ _ h ↦ by simp [Ne.symm h]) (by simp)]
  simp

/-- Bob's local step `bobStep l U` maps Bob's reduced state by the isometry `V` followed by
tracing out the sent `l`-qubit message register `Fin (2 ^ l)`. -/
private theorem partialTraceLeft_bobStep_eq_partialTraceLeft_conj {A B : Type} [Fintype A]
    [Fintype B] [DecidableEq B] (l : ℕ) {U : Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (B × Fin (2 ^ l)) ℂ) :
    ∃ V : Matrix (Fin (2 ^ l) × B) B ℂ, Vᴴ * V = 1 ∧
      ∀ ψ : EuclideanSpace ℂ (A × B),
        partialTraceLeft (pureState (bobStep l U ψ)) =
          partialTraceLeft (V * partialTraceLeft (pureState ψ) * Vᴴ) := by
  let V : Matrix (Fin (2 ^ l) × B) B ℂ :=
    Matrix.of fun mb b' ↦ U (mb.2, mb.1) (b', ⟨0, Nat.two_pow_pos l⟩)
  have hV : Vᴴ * V = 1 := by
    have hUU : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    ext b₁ b₂
    have hent := congrFun (congrFun hUU (b₁, ⟨0, Nat.two_pow_pos l⟩))
      (b₂, ⟨0, Nat.two_pow_pos l⟩)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Prod.mk.injEq, and_true] at hent ⊢
    rw [Finset.sum_comm]
    exact hent
  refine ⟨V, hV, fun ψ ↦ ?_⟩
  ext b₁ b₂
  simp only [partialTraceLeft_apply, pureState_apply, bobStep_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  trans ∑ b₁' : B, ∑ b₂' : B, ∑ a : A,
      U (b₁, m) (b₁', ⟨0, Nat.two_pow_pos l⟩) * (ψ.ofLp (a, b₁') * star (ψ.ofLp (a, b₂'))) *
        star (U (b₂, m) (b₂', ⟨0, Nat.two_pow_pos l⟩))
  · refine Finset.sum_congr rfl fun b₁' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  · exact Finset.sum_comm

private theorem partialTraceLeft_real_smul {ι κ : Type*} [Fintype ι] (c : ℝ)
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft (c • ρ) = c • partialTraceLeft ρ := by
  ext i j
  simp [partialTraceLeft_apply, Complex.real_smul, Finset.mul_sum]

/-- Entropy increment along an interactive quantum protocol: Bob's average reduced state's von
Neumann entropy increases by at most `P.numQubits` bits. -/
private theorem vonNeumannEntropy_bobAvg_le {X Y R : Type*} [Fintype X] [Fintype R]
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : QuantumProtocol X Y R A B) (p : PMF X) (y : Y)
    (ψ : X → EuclideanSpace ℂ (A × B)) (hψ : ∀ x, ‖ψ x‖ = 1) :
    letI := P.fintypeFinalA
    letI := P.fintypeFinalB
    letI := P.decEqFinalB
    vonNeumannEntropy
        (∑ x, (p x).toReal • partialTraceLeft (pureState (P.finalState x y (ψ x)))) ≤
      vonNeumannEntropy (∑ x, (p x).toReal • partialTraceLeft (pureState (ψ x))) +
        (P.numQubits : ℝ) := by
  induction P with
  | finish meas =>
    simp only [QuantumProtocol.finalState, QuantumProtocol.numQubits, Nat.cast_zero, add_zero]
    exact le_rfl
  | @alice A B _ _ _ _ l U hU next ih =>
    let ψ' : X → EuclideanSpace ℂ (A × (Fin (2 ^ l) × B)) := fun x ↦ aliceStep l (U x) (ψ x)
    have hψ' : ∀ x, ‖ψ' x‖ = 1 := fun x ↦ (norm_aliceStep l (hU x) (ψ x)).trans (hψ x)
    have hnext := ih ψ' hψ'
    let ρ' : Matrix (Fin (2 ^ l) × B) (Fin (2 ^ l) × B) ℂ :=
      ∑ x, (p x).toReal • partialTraceLeft (pureState (ψ' x))
    have hρ'_dm : IsDensityMatrix ρ' := by
      have hdm : ∀ x, IsDensityMatrix (partialTraceLeft (pureState (ψ' x))) := fun x ↦
        (isDensityMatrix_pureState (hψ' x)).partialTraceLeft
      refine ⟨Matrix.posSemidef_sum _ fun x _ ↦ (hdm x).posSemidef.smul ENNReal.toReal_nonneg, ?_⟩
      rw [Matrix.trace_sum]
      have h1 : ∀ x, ((p x).toReal • partialTraceLeft (pureState (ψ' x))).trace =
          ((p x).toReal : ℂ) := fun x ↦ by
        rw [Matrix.trace_smul, (hdm x).trace_eq_one, Complex.real_smul, mul_one]
      simp_rw [h1]
      exact_mod_cast sum_toReal p
    have htrB : partialTraceLeft ρ' = ∑ x, (p x).toReal • partialTraceLeft (pureState (ψ x)) := by
      dsimp only [ρ']
      rw [partialTraceLeft_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [partialTraceLeft_real_smul, partialTraceLeft_partialTraceLeft_aliceStep l (hU x) (ψ x)]
    have hstep : vonNeumannEntropy ρ' ≤
        vonNeumannEntropy (∑ x, (p x).toReal • partialTraceLeft (pureState (ψ x))) + (l : ℝ) := by
      have hsub := vonNeumannEntropy_subadditivity hρ'_dm
      rw [htrB] at hsub
      have hmsg : vonNeumannEntropy (partialTraceRight ρ') ≤ (l : ℝ) := by
        have hle := vonNeumannEntropy_le_logb_card hρ'_dm.partialTraceRight
        simpa [Fintype.card_fin, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          using hle
      linarith
    simp only [QuantumProtocol.finalState, QuantumProtocol.numQubits, Nat.cast_add]
    exact hnext.trans (by dsimp only [ψ', ρ'] at hstep ⊢; linarith)
  | @bob A B _ _ _ _ l U hU next ih =>
    let ψ' : X → EuclideanSpace ℂ ((Fin (2 ^ l) × A) × B) := fun x ↦ bobStep l (U y) (ψ x)
    have hψ' : ∀ x, ‖ψ' x‖ = 1 := fun x ↦ (norm_bobStep l (hU y) (ψ x)).trans (hψ x)
    have hnext := ih ψ' hψ'
    let ρ : Matrix B B ℂ := ∑ x, (p x).toReal • partialTraceLeft (pureState (ψ x))
    have hρ_dm : IsDensityMatrix ρ := by
      have hdm : ∀ x, IsDensityMatrix (partialTraceLeft (pureState (ψ x))) := fun x ↦
        (isDensityMatrix_pureState (hψ x)).partialTraceLeft
      refine ⟨Matrix.posSemidef_sum _ fun x _ ↦ (hdm x).posSemidef.smul ENNReal.toReal_nonneg, ?_⟩
      rw [Matrix.trace_sum]
      have h1 : ∀ x, ((p x).toReal • partialTraceLeft (pureState (ψ x))).trace =
          ((p x).toReal : ℂ) := fun x ↦ by
        rw [Matrix.trace_smul, (hdm x).trace_eq_one, Complex.real_smul, mul_one]
      simp_rw [h1]
      exact_mod_cast sum_toReal p
    obtain ⟨V, hV, hbob⟩ := partialTraceLeft_bobStep_eq_partialTraceLeft_conj (A := A) l (hU y)
    let σ : Matrix (Fin (2 ^ l) × B) (Fin (2 ^ l) × B) ℂ := V * ρ * Vᴴ
    have hσ_dm : IsDensityMatrix σ := hρ_dm.conj_isometry hV
    have htrσ : partialTraceLeft σ = ∑ x, (p x).toReal • partialTraceLeft (pureState (ψ' x)) := by
      have hσ_sum : σ = ∑ x, (p x).toReal • (V * partialTraceLeft (pureState (ψ x)) * Vᴴ) := by
        simp only [σ, ρ, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hσ_sum, partialTraceLeft_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [partialTraceLeft_real_smul, ← hbob (ψ x)]
    have hstep : vonNeumannEntropy (∑ x, (p x).toReal • partialTraceLeft (pureState (ψ' x))) ≤
        vonNeumannEntropy ρ + (l : ℝ) := by
      rw [← htrσ]
      have hal := vonNeumannEntropy_arakiLieb hσ_dm
      have hiso : vonNeumannEntropy σ = vonNeumannEntropy ρ :=
        vonNeumannEntropy_conj_isometry hV hρ_dm.posSemidef.isHermitian
      have hmsg : vonNeumannEntropy (partialTraceRight σ) ≤ (l : ℝ) := by
        have hle := vonNeumannEntropy_le_logb_card hσ_dm.partialTraceRight
        simpa [Fintype.card_fin, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          using hle
      linarith
    simp only [QuantumProtocol.finalState, QuantumProtocol.numQubits, Nat.cast_add]
    exact hnext.trans (by dsimp only [ψ', ρ] at hstep ⊢; linarith)

/-- **Interactive Holevo Bound**: for any interactive quantum communication scheme `S`, fixed Bob
input `y`, and finite prior `p` on Alice's input `X`, the classical mutual information between `x`
and Bob's measurement outcome is at most `S.numQubits`. -/
theorem interactive_holevo_bound {X Y R : Type*} [Finite X] [Fintype R]
    (S : QuantumProtocol.Scheme X Y R) (p : PMF X) (y : Y) :
    mutualInfo (p.bind fun x ↦ (S.proto.outPMF x y S.initState S.norm_initState).map (x, ·)) ≤
      (S.numQubits : ℝ) := by
  have := Fintype.ofFinite X
  let _ := S.proto.fintypeFinalA
  let _ := S.proto.fintypeFinalB
  let _ := S.proto.decEqFinalB
  let ρ : X → Matrix S.proto.finalB S.proto.finalB ℂ := fun x ↦
    partialTraceLeft (pureState (S.proto.finalState x y S.initState))
  have hnorm_final : ∀ x, ‖S.proto.finalState x y S.initState‖ = 1 := fun x ↦ by
    have hrec : ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        (P : QuantumProtocol X Y R A B) (ψ : EuclideanSpace ℂ (A × B)),
        letI := P.fintypeFinalA
        letI := P.fintypeFinalB
        ‖P.finalState x y ψ‖ = ‖ψ‖ := by
      intro A B _ _ _ _ P
      induction P with
      | finish _ => intro ψ; rfl
      | alice l U hU next ih => intro ψ; exact (ih _).trans (norm_aliceStep l (hU x) ψ)
      | bob l U hU next ih => intro ψ; exact (ih _).trans (norm_bobStep l (hU y) ψ)
    exact (hrec S.proto S.initState).trans S.norm_initState
  have hρ : ∀ x, IsDensityMatrix (ρ x) := fun x ↦
    (isDensityMatrix_pureState (hnorm_final x)).partialTraceLeft
  have hpmf : ∀ x, S.proto.outPMF x y S.initState S.norm_initState =
      (S.proto.finalMeas y).measureDensity (ρ x) (hρ x) := fun x ↦ by
    ext r
    rw [QuantumProtocol.outPMF_apply, POVM.measureDensity_apply, S.proto.outProb_eq_finalMeas]
  simp_rw [hpmf]
  have hhol := (mutualInfo_measureDensity_le_holevoInformation p hρ (S.proto.finalMeas y)).trans
    (holevoInformation_le_vonNeumannEntropy p hρ)
  have hent := vonNeumannEntropy_bobAvg_le S.proto p y (fun _ ↦ S.initState)
    (fun _ ↦ S.norm_initState)
  have hinit0 : vonNeumannEntropy
      (∑ x, (p x).toReal • partialTraceLeft (pureState S.initState)) = 0 := by
    have hred : partialTraceLeft (pureState S.initState) = pureState (ket ⟨0, S.hdB⟩) := by
      ext b₁ b₂
      simp only [partialTraceLeft_apply, pureState_apply, QuantumProtocol.Scheme.initState,
        ket_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single ⟨0, S.hdA⟩ (fun a _ ha ↦ by simp [ha]) (by simp)]
      simp
    simp_rw [hred, ← Finset.sum_smul, sum_toReal p, one_smul]
    exact vonNeumannEntropy_pureState (norm_ket _)
  rw [hinit0, zero_add] at hent
  exact hhol.trans hent

end InteractiveHolevo

end CslibFrontier.Computability.Communication
