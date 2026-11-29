/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Complexity.Channels
public import CslibFrontier.Foundations.Quantum.Complexity.DiamondNorm
public import CslibFrontier.Foundations.Quantum.Complexity.MatrixMultiplicativeWeights
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Interactive Proofs (`QIP(k)`), SDP characterization, and MMW solving

This module formalizes finite-dimensional `k`-message quantum interactive proof systems (`QIP(k)`),
their semidefinite programming (`SDP`) formulation, the exact equivalence between maximum prover
acceptance probability and the QIP SDP optimum for unitary verifiers, the reduction of `QIP(k)`
acceptance-threshold feasibility to the Matrix Multiplicative Weights (`MMW`) parallel SDP solver,
and concrete verified qubit examples.

## Main definitions

* `Cslib.Quantum.reindexChannel`: basis-relabelling unitary quantum channel for an equivalence.
* `Cslib.Quantum.liftProverChannel`: lifts a prover channel on `μ × ζ` to `(ν × μ) × ζ`.
* `Cslib.Quantum.QIPVerifier`, `Cslib.Quantum.QIPProver`: `k`-message quantum interactive proof
  verifiers and provers with arbitrary finite private memory.
* `Cslib.Quantum.QIPVerifier.acceptProb`, `Cslib.Quantum.QIPVerifier.maxAcceptProb`: acceptance
  probability of a prover and supremum acceptance probability over all finite-memory provers.
* `Cslib.Quantum.QIPVerifier.IsQIPPrimalFeasible`, `Cslib.Quantum.QIPVerifier.IsQIPDualFeasible`,
  `Cslib.Quantum.QIPVerifier.qipPrimalObj`, `Cslib.Quantum.QIPVerifier.qipDualObj`,
  `Cslib.Quantum.QIPVerifier.qipSDPOpt`: the primal and dual semidefinite program for `QIP(k)`.
* `Cslib.Quantum.QIPVerifier.qipConstraintMap`, `Cslib.Quantum.QIPVerifier.qipConstraintTarget`:
  normalized block-matrix SDP encoding of `QIP(k)` threshold feasibility for the MMW solver.

## Main results

* `Cslib.Quantum.QIPVerifier.qipSDP_weak_duality`: primal-dual weak duality for arbitrary CPTP
  `k`-message verifiers.
* `Cslib.Quantum.QIPVerifier.isQIPPrimalFeasible_of_prover` and
  `Cslib.Quantum.QIPVerifier.maxAcceptProb_le_qipDualObj`: soundness of the QIP SDP relaxation via
  no-signalling.
* `Cslib.Quantum.QIPVerifier.exists_unitary_prover_of_isQIPPrimalFeasible` and
  `Cslib.Quantum.QIPVerifier.maxAcceptProb_eq_qipSDPOpt_of_unitary`: exactness of the QIP SDP for
  unitary verifiers via purification and polar alignment (unitary prover realization).
* `Cslib.Quantum.QIPVerifier.qip1_strong_duality`: exact strong duality for 1-message verifiers
  (`QIP(1)`), equating maximum acceptance probability with the top eigenvalue of the acceptance
  operator.
* `Cslib.Quantum.QIPVerifier.qip_mmw_sdp_solver`: applying `mmwSDPSolve_eps` to `QIP(k)` threshold
  feasibility yields an explicit `O(r^2 log(dim) / ε^2)`-iteration dichotomy between a dual
  soundness certificate proving `acceptProb < γ` for all provers and an `ε`-feasible trajectory
  achieving acceptance probability at least `γ - ε`.
* Concrete non-vacuity theorems: `diamondNorm_pauliX_sub_id`,
  `maxAcceptProb_bellZeroZeroVerifier` (exact `1 / 2` Bell-state `QIP(2)` soundness via SDP weak
  duality), and `maxAcceptProb_threeMessageQubitVerifier` (`QIP(3)`).
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Basis reindexing and lifting prover operations -/

section Reindexing

variable {α β γ : Type*}

/-- Permutation matrix associated to a bijection `e : α ≃ β`, with entries `1` at `(e a, a)`. -/
@[expose] noncomputable def permMatrix [DecidableEq β] (e : α ≃ β) : Matrix β α ℂ :=
  Matrix.of fun b a => if e a = b then 1 else 0

/-- The permutation matrix of an equivalence is an isometry (`Pᴴ * P = 1`). -/
theorem permMatrix_conjTranspose_mul_self [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) : (permMatrix e)ᴴ * permMatrix e = 1 := by
  ext a₁ a₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e a₁)
    (fun b _ hb => by simp [permMatrix, Ne.symm hb]) (by simp)]
  by_cases h : a₁ = a₂
  · subst h
    simp [permMatrix]
  · simp [permMatrix, h, Ne.symm h]

/-- Conjugating a matrix by `permMatrix e` reindexes rows and columns along `e`. -/
theorem permMatrix_conj [Fintype α] [DecidableEq β] (e : α ≃ β) (X : Matrix α α ℂ) :
    permMatrix e * X * (permMatrix e)ᴴ = Matrix.reindex e e X := by
  ext b₁ b₂
  rw [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (e.symm b₂)
    (fun a₂ _ ha₂ => by
      have hne : e a₂ ≠ b₂ := fun h => ha₂ (by rw [← h, e.symm_apply_apply])
      simp [permMatrix, hne]) (by simp)]
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (e.symm b₁)
    (fun a₁ _ ha₁ => by
      have hne : e a₁ ≠ b₁ := fun h => ha₁ (by rw [← h, e.symm_apply_apply])
      simp [permMatrix, hne]) (by simp)]
  simp [permMatrix]

/-- Basis reindexing along an equivalence `e : α ≃ β` as a CPTP quantum channel. -/
@[expose] noncomputable def reindexChannel [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) : QuantumChannel α β :=
  QuantumChannel.ofIsometry (permMatrix e) (permMatrix_conjTranspose_mul_self e)

@[simp] theorem reindexChannel_apply [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (X : Matrix α α ℂ) :
    reindexChannel e X = Matrix.reindex e e X := by
  rw [reindexChannel, QuantumChannel.ofIsometry_apply, permMatrix_conj]

/-- Lift a prover channel on `μ × ζ` to act on `(ν × μ) × ζ` while leaving `ν` untouched. -/
@[expose] noncomputable def liftProverChannel (ν : Type*) {μ ζ : Type*}
    [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] [Fintype ζ] [DecidableEq ζ]
    (P : QuantumChannel (μ × ζ) (μ × ζ)) :
    QuantumChannel ((ν × μ) × ζ) ((ν × μ) × ζ) :=
  (reindexChannel (Equiv.prodAssoc ν μ ζ).symm).comp
    ((P.idTensor ν).comp (reindexChannel (Equiv.prodAssoc ν μ ζ)))

/-- Tracing out `ζ` and then `μ` from a matrix on `(ν × μ) × ζ` equals tracing out `μ × ζ`
after reindexing to `ν × (μ × ζ)`. -/
theorem partialTraceRight_partialTraceRight_eq {ν μ ζ : Type*}
    [Fintype μ] [Fintype ζ]
    (Ξ : Matrix ((ν × μ) × ζ) ((ν × μ) × ζ) ℂ) :
    partialTraceRight (partialTraceRight Ξ) =
      partialTraceRight (Matrix.reindex (Equiv.prodAssoc ν μ ζ) (Equiv.prodAssoc ν μ ζ) Ξ) := by
  ext v₁ v₂
  simp only [partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Fintype.sum_prod_type]
  rfl

/-- Tracing out the untouched ancilla `γ` after applying `Φ.tensorId γ` applies `Φ` to the
reduced state on `α`. -/
theorem partialTraceRight_tensorId {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (Φ : QuantumChannel α β) (ρ : Matrix (α × γ) (α × γ) ℂ) :
    partialTraceRight ((Φ.tensorId γ) ρ) = Φ (partialTraceRight ρ) := by
  ext x₁ x₂
  simp only [partialTraceRight_apply, QuantumChannel.tensorId_toLinearMap, tensorId_apply]
  rw [← Matrix.sum_apply, ← map_sum]
  refine congrArg (fun A => Φ.toLinearMap A x₁ x₂) ?_
  ext a b
  simp only [Matrix.sum_apply, Matrix.of_apply, partialTraceRight_apply]

/-- **Prover no-signalling**: a prover channel acting on `μ × ζ` leaves the verifier's private
reduced state on `ν` unchanged. -/
theorem partialTraceRight_liftProverChannel {ν μ ζ : Type*}
    [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] [Fintype ζ] [DecidableEq ζ]
    (P : QuantumChannel (μ × ζ) (μ × ζ))
    (Ξ : Matrix ((ν × μ) × ζ) ((ν × μ) × ζ) ℂ) :
    partialTraceRight (partialTraceRight (liftProverChannel ν P Ξ)) =
      partialTraceRight (partialTraceRight Ξ) := by
  rw [partialTraceRight_partialTraceRight_eq, partialTraceRight_partialTraceRight_eq]
  simp only [liftProverChannel, QuantumChannel.comp_apply, reindexChannel_apply]
  have hcancel : Matrix.reindex (Equiv.prodAssoc ν μ ζ) (Equiv.prodAssoc ν μ ζ)
      (Matrix.reindex (Equiv.prodAssoc ν μ ζ).symm (Equiv.prodAssoc ν μ ζ).symm
        (P.idTensor ν (Matrix.reindex (Equiv.prodAssoc ν μ ζ) (Equiv.prodAssoc ν μ ζ) Ξ))) =
      P.idTensor ν (Matrix.reindex (Equiv.prodAssoc ν μ ζ) (Equiv.prodAssoc ν μ ζ) Ξ) := by
    ext ⟨v₁, m₁, p₁⟩ ⟨v₂, m₂, p₂⟩
    rfl
  rw [hcancel]
  exact QuantumChannel.partialTraceRight_idTensor P _

end Reindexing

/-! ### `k`-message quantum interactive proof verifiers and provers -/

section QIPModel

/-- A **`k`-message quantum interactive proof verifier** (`QIP(k)`) with private memory register
`ν` and message register `μ`.

For `k = 0`, no messages are exchanged. For `k ≥ 1`, there are `(k + 1) / 2` prover-to-verifier
messages alternating with verifier responses. When `k` is odd (prover speaks first), `initState`
carries no initial message correlation across `ν` and `μ` (`init_product_of_odd`). -/
structure QIPVerifier (k : ℕ) (ν μ : Type*) [Fintype ν] [DecidableEq ν]
    [Fintype μ] [DecidableEq μ] where
  /-- Initial joint state of the verifier's private register `ν` and message register `μ`. -/
  initState : Matrix (ν × μ) (ν × μ) ℂ
  /-- The initial verifier state is a density matrix. -/
  isDensityMatrix_init : IsDensityMatrix initState
  /-- When `k` is odd, the verifier sends no initial message, so `initState` factors as a
  product state across `ν` and `μ`. -/
  init_product_of_odd : Odd k →
    ∃ (ρV : Matrix ν ν ℂ) (σM : Matrix μ μ ℂ),
      IsDensityMatrix ρV ∧ IsDensityMatrix σM ∧ initState = ρV ⊗ₖ σM
  /-- The verifier's CPTP transformations on `ν × μ` applied after each prover turn. -/
  steps : Fin ((k + 1) / 2) → QuantumChannel (ν × μ) (ν × μ)
  /-- Final two-outcome acceptance measurement on `ν × μ` (`true` = accept). -/
  acceptPOVM : POVM Bool (ν × μ)

/-- A **`k`-message quantum prover** with private memory register `ζ` interacting with a verifier
over message register `μ`. -/
structure QIPProver (k : ℕ) (μ ζ : Type*) [Fintype μ] [DecidableEq μ]
    [Fintype ζ] [DecidableEq ζ] where
  /-- Initial private memory state of the prover on `ζ`. -/
  initMemory : Matrix ζ ζ ℂ
  /-- The prover's initial private memory is a density matrix. -/
  isDensityMatrix_init : IsDensityMatrix initMemory
  /-- The prover's CPTP transformations on `μ × ζ` at each prover turn. -/
  steps : Fin ((k + 1) / 2) → QuantumChannel (μ × ζ) (μ × ζ)

namespace QIPVerifier

variable {k : ℕ} {ν μ ζ : Type*}
  [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]

/-- Joint state on `(ν × μ) × ζ` after `t` completed `(Prover, Verifier)` rounds. -/
noncomputable def jointStateAfterVerifier [Fintype ζ] [DecidableEq ζ]
    (V : QIPVerifier k ν μ) (P : QIPProver k μ ζ) :
    ℕ → Matrix ((ν × μ) × ζ) ((ν × μ) × ζ) ℂ
  | 0 => V.initState ⊗ₖ P.initMemory
  | t + 1 =>
    if h : t < (k + 1) / 2 then
      (V.steps ⟨t, h⟩).tensorId ζ
        (liftProverChannel ν (P.steps ⟨t, h⟩) (jointStateAfterVerifier V P t))
    else
      jointStateAfterVerifier V P t

/-- Joint state on `(ν × μ) × ζ` right after prover turn `t` (before verifier turn `t`). -/
noncomputable def jointStateAfterProver [Fintype ζ] [DecidableEq ζ]
    (V : QIPVerifier k ν μ) (P : QIPProver k μ ζ) (t : Fin ((k + 1) / 2)) :
    Matrix ((ν × μ) × ζ) ((ν × μ) × ζ) ℂ :=
  liftProverChannel ν (P.steps t) (jointStateAfterVerifier V P t.val)

/-- The verifier's reduced state on `ν × μ` after all `(k + 1) / 2` rounds complete. -/
noncomputable def finalVerifierState [Fintype ζ] [DecidableEq ζ]
    (V : QIPVerifier k ν μ) (P : QIPProver k μ ζ) : Matrix (ν × μ) (ν × μ) ℂ :=
  partialTraceRight (jointStateAfterVerifier V P ((k + 1) / 2))

/-- The **acceptance probability** of verifier `V` interacting with prover `P`. -/
noncomputable def acceptProb [Fintype ζ] [DecidableEq ζ]
    (V : QIPVerifier k ν μ) (P : QIPProver k μ ζ) : ℝ :=
  V.acceptPOVM.densityProb (V.finalVerifierState P) true

/-- Every intermediate joint state after a verifier round is a density matrix. -/
theorem isDensityMatrix_jointStateAfterVerifier [Fintype ζ] [DecidableEq ζ]
    (V : QIPVerifier k ν μ) (P : QIPProver k μ ζ) (t : ℕ) :
    IsDensityMatrix (V.jointStateAfterVerifier P t) := by
  induction t with
  | zero =>
    exact V.isDensityMatrix_init.kronecker P.isDensityMatrix_init
  | succ t ih =>
    rw [jointStateAfterVerifier]
    split_ifs with h
    · exact ((V.steps ⟨t, h⟩).tensorId ζ).map_isDensityMatrix
        ((liftProverChannel ν (P.steps ⟨t, h⟩)).map_isDensityMatrix ih)
    · exact ih

/-- Every intermediate joint state after a prover round is a density matrix. -/
theorem isDensityMatrix_jointStateAfterProver [Fintype ζ] [DecidableEq ζ]
    (V : QIPVerifier k ν μ) (P : QIPProver k μ ζ) (t : Fin ((k + 1) / 2)) :
    IsDensityMatrix (V.jointStateAfterProver P t) :=
  (liftProverChannel ν (P.steps t)).map_isDensityMatrix
    (V.isDensityMatrix_jointStateAfterVerifier P t.val)

/-- The final verifier state is a density matrix. -/
theorem isDensityMatrix_finalVerifierState [Fintype ζ] [DecidableEq ζ]
    (V : QIPVerifier k ν μ) (P : QIPProver k μ ζ) :
    IsDensityMatrix (V.finalVerifierState P) :=
  (V.isDensityMatrix_jointStateAfterVerifier P ((k + 1) / 2)).partialTraceRight

/-- Acceptance probability is nonnegative. -/
theorem acceptProb_nonneg [Fintype ζ] [DecidableEq ζ]
    (V : QIPVerifier k ν μ) (P : QIPProver k μ ζ) :
    0 ≤ V.acceptProb P :=
  V.acceptPOVM.densityProb_nonneg (V.isDensityMatrix_finalVerifierState P).posSemidef true

/-- Acceptance probability is at most `1`. -/
theorem acceptProb_le_one [Fintype ζ] [DecidableEq ζ]
    (V : QIPVerifier k ν μ) (P : QIPProver k μ ζ) :
    V.acceptProb P ≤ 1 := by
  have hsum := V.acceptPOVM.sum_densityProb (V.finalVerifierState P)
  rw [(V.isDensityMatrix_finalVerifierState P).trace_eq_one, Complex.one_re,
    Fintype.sum_bool] at hsum
  have hnn := V.acceptPOVM.densityProb_nonneg (V.isDensityMatrix_finalVerifierState P).posSemidef
    false
  unfold acceptProb
  linarith

/-- Reindexing a prover's private memory along an equivalence `e : ζ ≃ ξ` yields an equivalent
prover with the exact same acceptance probability. -/
noncomputable def reindexProver {ξ : Type*} [Fintype ζ] [DecidableEq ζ] [Fintype ξ] [DecidableEq ξ]
    (e : ζ ≃ ξ) (P : QIPProver k μ ζ) : QIPProver k μ ξ where
  initMemory := reindexChannel e P.initMemory
  isDensityMatrix_init := (reindexChannel e).map_isDensityMatrix P.isDensityMatrix_init
  steps t :=
    (reindexChannel (Equiv.prodCongr (Equiv.refl μ) e)).comp
      ((P.steps t).comp (reindexChannel (Equiv.prodCongr (Equiv.refl μ) e).symm))

/-- Reindexing a prover's private memory leaves the verifier's acceptance probability unchanged. -/
theorem acceptProb_reindexProver {ξ : Type*} [Fintype ζ] [DecidableEq ζ]
    [Fintype ξ] [DecidableEq ξ] (V : QIPVerifier k ν μ) (e : ζ ≃ ξ) (P : QIPProver k μ ζ) :
    V.acceptProb (reindexProver e P) = V.acceptProb P := by
  let E : ((ν × μ) × ζ) ≃ ((ν × μ) × ξ) := Equiv.prodCongr (Equiv.refl (ν × μ)) e
  have hstep : ∀ t : ℕ,
      V.jointStateAfterVerifier (reindexProver e P) t =
        Matrix.reindex E E (V.jointStateAfterVerifier P t) := by
    intro t
    induction t with
    | zero =>
      ext ⟨⟨v₁, m₁⟩, q₁⟩ ⟨⟨v₂, m₂⟩, q₂⟩
      simp [jointStateAfterVerifier, reindexProver, E]
    | succ t ih =>
      rw [jointStateAfterVerifier, jointStateAfterVerifier]
      split_ifs with h
      · rw [ih]
        have hlift : liftProverChannel ν ((reindexProver e P).steps ⟨t, h⟩)
            (Matrix.reindex E E (V.jointStateAfterVerifier P t)) =
            Matrix.reindex E E
              (liftProverChannel ν (P.steps ⟨t, h⟩) (V.jointStateAfterVerifier P t)) := by
          ext ⟨⟨v₁, m₁⟩, q₁⟩ ⟨⟨v₂, m₂⟩, q₂⟩
          simp only [liftProverChannel, reindexProver, QuantumChannel.comp_apply,
            reindexChannel_apply, QuantumChannel.idTensor_toLinearMap, idTensor_apply,
            Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, E, Equiv.prodCongr_symm,
            Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
          refine congrArg (fun A => (P.steps ⟨t, h⟩ A) (m₁, e.symm q₁) (m₂, e.symm q₂)) ?_
          ext ⟨m₁', p₁'⟩ ⟨m₂', p₂'⟩
          simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_apply, Prod.map_apply,
            Equiv.symm_apply_apply]
        rw [hlift]
        ext ⟨⟨v₁, m₁⟩, q₁⟩ ⟨⟨v₂, m₂⟩, q₂⟩
        simp only [QuantumChannel.tensorId_toLinearMap, tensorId_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, E, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
          Equiv.refl_apply, Prod.map_apply]
      · exact ih
  have hfinal : V.finalVerifierState (reindexProver e P) = V.finalVerifierState P := by
    rw [finalVerifierState, finalVerifierState, hstep]
    ext x₁ x₂
    simp only [partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply, E,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
      Prod.map_apply]
    exact Equiv.sum_comp e.symm (fun p => V.jointStateAfterVerifier P ((k + 1) / 2) (x₁, p) (x₂, p))
  rw [acceptProb, acceptProb, hfinal]

/-- The **maximum acceptance probability** of a `k`-message verifier `V` over all finite-memory
quantum provers. -/
noncomputable def maxAcceptProb (V : QIPVerifier k ν μ) : ℝ :=
  sSup { p : ℝ | ∃ (m : ℕ) (P : QIPProver k μ (Fin m)), p = V.acceptProb P }

/-- Any prover with finite private memory `ζ` achieves acceptance probability at most
`maxAcceptProb V`. -/
theorem acceptProb_le_maxAcceptProb [Fintype ζ] [DecidableEq ζ]
    (V : QIPVerifier k ν μ) (P : QIPProver k μ ζ) :
    V.acceptProb P ≤ V.maxAcceptProb := by
  have hbdd : BddAbove { p : ℝ | ∃ (m : ℕ) (Q : QIPProver k μ (Fin m)), p = V.acceptProb Q } := by
    refine ⟨1, ?_⟩
    rintro p ⟨m, Q, rfl⟩
    exact V.acceptProb_le_one Q
  have hmem : V.acceptProb P ∈
      { p : ℝ | ∃ (m : ℕ) (Q : QIPProver k μ (Fin m)), p = V.acceptProb Q } := by
    refine ⟨Fintype.card ζ, reindexProver (Fintype.equivFin ζ) P, ?_⟩
    exact (V.acceptProb_reindexProver (Fintype.equivFin ζ) P).symm
  exact le_csSup hbdd hmem

/-- Upper-bound characterization of `maxAcceptProb V`. -/
theorem maxAcceptProb_le_iff [Nonempty μ] (V : QIPVerifier k ν μ) {b : ℝ} :
    V.maxAcceptProb ≤ b ↔ ∀ (m : ℕ) (P : QIPProver k μ (Fin m)), V.acceptProb P ≤ b := by
  have hne : { p : ℝ | ∃ (m : ℕ) (P : QIPProver k μ (Fin m)), p = V.acceptProb P }.Nonempty := by
    let P₀ : QIPProver k μ (Fin 1) :=
      { initMemory := maximallyMixed (Fin 1)
        isDensityMatrix_init := isDensityMatrix_maximallyMixed
        steps := fun _ => QuantumChannel.id (μ × Fin 1) }
    exact ⟨V.acceptProb P₀, 1, P₀, rfl⟩
  constructor
  · intro h m P
    exact (V.acceptProb_le_maxAcceptProb P).trans h
  · intro h
    refine csSup_le hne ?_
    rintro p ⟨m, P, rfl⟩
    exact h m P

/-! ### The `QIP(k)` Semidefinite Program: Weak Duality and Kitaev–Watrous Exactness -/

/-- The pulled-back acceptance operator `V_{r-1}^*(E_accept)` on `ν × μ` for `k ≥ 1`. -/
@[expose] noncomputable def finalAcceptOp (V : QIPVerifier k ν μ) (hk : 1 ≤ k) :
    Matrix (ν × μ) (ν × μ) ℂ :=
  have hr : 0 < (k + 1) / 2 := by omega
  adjointMap (V.steps ⟨(k + 1) / 2 - 1, Nat.sub_lt hr Nat.one_pos⟩).toLinearMap
    (V.acceptPOVM.effect true)

theorem finalAcceptOp_posSemidef (V : QIPVerifier k ν μ) (hk : 1 ≤ k) :
    (V.finalAcceptOp hk).PosSemidef :=
  adjointMap_posSemidef_of_cp (V.steps _).completelyPositive (V.acceptPOVM.posSemidef true)

theorem finalAcceptOp_le_one (V : QIPVerifier k ν μ) (hk : 1 ≤ k) :
    V.finalAcceptOp hk ≤ 1 := by
  have hE : V.acceptPOVM.effect true ≤ 1 := by
    rw [Matrix.le_iff]
    have hs : V.acceptPOVM.effect true + V.acceptPOVM.effect false = 1 := by
      simpa only [Fintype.sum_bool] using V.acceptPOVM.sum_effect
    have hsub : (1 : Matrix (ν × μ) (ν × μ) ℂ) - V.acceptPOVM.effect true =
        V.acceptPOVM.effect false := by
      rw [← hs]
      abel
    rw [hsub]
    exact V.acceptPOVM.posSemidef false
  have hr : 0 < (k + 1) / 2 := by omega
  let last : Fin ((k + 1) / 2) := ⟨(k + 1) / 2 - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hmono := adjointMap_mono_of_cp (V.steps last).completelyPositive hE
  rwa [adjointMap_one_of_isTracePreserving (V.steps last).tracePreserving] at hmono

/-- **Primal feasibility** in the `QIP(k)` semidefinite program: a sequence of positive semidefinite
states `ρ : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ` whose verifier marginals match the
initial state and each verifier transformation. -/
@[expose] def IsQIPPrimalFeasible (V : QIPVerifier k ν μ)
    (ρ : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ) : Prop :=
  (∀ t, (ρ t).PosSemidef) ∧
  (∀ h0 : 0 < (k + 1) / 2, partialTraceRight (ρ ⟨0, h0⟩) = partialTraceRight V.initState) ∧
  (∀ (t : ℕ) (ht : t + 1 < (k + 1) / 2),
    partialTraceRight (ρ ⟨t + 1, ht⟩) =
      partialTraceRight (V.steps ⟨t, Nat.lt_of_succ_lt ht⟩ (ρ ⟨t, Nat.lt_of_succ_lt ht⟩)))

/-- Every component of a primal-feasible `QIP(k)` SDP trajectory is a density matrix. -/
theorem IsQIPPrimalFeasible.isDensityMatrix {V : QIPVerifier k ν μ}
    {ρ : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ}
    (hρ : V.IsQIPPrimalFeasible ρ) (t : Fin ((k + 1) / 2)) :
    IsDensityMatrix (ρ t) := by
  refine ⟨hρ.1 t, ?_⟩
  rcases t with ⟨n, hn⟩
  induction n with
  | zero =>
    rw [← trace_partialTraceRight, hρ.2.1 hn, trace_partialTraceRight,
      V.isDensityMatrix_init.trace_eq_one]
  | succ m ih =>
    rw [← trace_partialTraceRight, hρ.2.2 m hn, trace_partialTraceRight,
      (V.steps ⟨m, Nat.lt_of_succ_lt hn⟩).map_trace]
    exact ih (Nat.lt_of_succ_lt hn)

/-- Primal SDP objective `Re(Tr(Q_acc · ρ_{r-1}))`. -/
@[expose] noncomputable def qipPrimalObj (V : QIPVerifier k ν μ) (hk : 1 ≤ k)
    (ρ : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ) : ℝ :=
  have hr : 0 < (k + 1) / 2 := by omega
  (V.finalAcceptOp hk * ρ ⟨(k + 1) / 2 - 1, Nat.sub_lt hr Nat.one_pos⟩).trace.re

/-- **Dual feasibility** in the `QIP(k)` semidefinite program: Hermitian operators
`Y : Fin ((k + 1) / 2) → Matrix ν ν ℂ` propagating the acceptance operator backward through the
verifier's adjoint channels. -/
@[expose] def IsQIPDualFeasible (V : QIPVerifier k ν μ) (hk : 1 ≤ k)
    (Y : Fin ((k + 1) / 2) → Matrix ν ν ℂ) : Prop :=
  have hr : 0 < (k + 1) / 2 := by omega
  (∀ t, (Y t).IsHermitian) ∧
  (∀ (t : ℕ) (ht : t + 1 < (k + 1) / 2),
    adjointMap (V.steps ⟨t, Nat.lt_of_succ_lt ht⟩).toLinearMap
      (Y ⟨t + 1, ht⟩ ⊗ₖ (1 : Matrix μ μ ℂ)) ≤
    Y ⟨t, Nat.lt_of_succ_lt ht⟩ ⊗ₖ (1 : Matrix μ μ ℂ)) ∧
  V.finalAcceptOp hk ≤
    Y ⟨(k + 1) / 2 - 1, Nat.sub_lt hr Nat.one_pos⟩ ⊗ₖ (1 : Matrix μ μ ℂ)

/-- Dual SDP objective `Re(Tr(Y_0 · Tr_μ(initState)))`. -/
@[expose] noncomputable def qipDualObj (V : QIPVerifier k ν μ) (hk : 1 ≤ k)
    (Y : Fin ((k + 1) / 2) → Matrix ν ν ℂ) : ℝ :=
  have hr : 0 < (k + 1) / 2 := by omega
  (Y ⟨0, hr⟩ * partialTraceRight V.initState).trace.re

/-- **Weak duality for the `QIP(k)` SDP**: for every `k ≥ 1`, every primal-feasible trajectory `ρ`,
and every dual-feasible certificate `Y`, `qipPrimalObj V hk ρ ≤ qipDualObj V hk Y`. -/
theorem qipSDP_weak_duality (V : QIPVerifier k ν μ) (hk : 1 ≤ k)
    {ρ : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ} (hρ : V.IsQIPPrimalFeasible ρ)
    {Y : Fin ((k + 1) / 2) → Matrix ν ν ℂ} (hY : V.IsQIPDualFeasible hk Y) :
    V.qipPrimalObj hk ρ ≤ V.qipDualObj hk Y := by
  have hr : 0 < (k + 1) / 2 := by omega
  have hchain : ∀ (t : ℕ) (ht : t < (k + 1) / 2),
      ((Y ⟨t, ht⟩ ⊗ₖ (1 : Matrix μ μ ℂ)) * ρ ⟨t, ht⟩).trace.re ≤ V.qipDualObj hk Y := by
    intro t
    induction t with
    | zero =>
      intro h0
      rw [qipDualObj, trace_kronecker_one_mul, hρ.2.1 h0]
    | succ m ih =>
      intro hm
      have hm' : m < (k + 1) / 2 := Nat.lt_of_succ_lt hm
      calc
        ((Y ⟨m + 1, hm⟩ ⊗ₖ (1 : Matrix μ μ ℂ)) * ρ ⟨m + 1, hm⟩).trace.re
            = (Y ⟨m + 1, hm⟩ * partialTraceRight (ρ ⟨m + 1, hm⟩)).trace.re := by
              rw [trace_kronecker_one_mul]
        _ = (Y ⟨m + 1, hm⟩ * partialTraceRight (V.steps ⟨m, hm'⟩ (ρ ⟨m, hm'⟩))).trace.re := by
              rw [hρ.2.2 m hm]
        _ = ((Y ⟨m + 1, hm⟩ ⊗ₖ (1 : Matrix μ μ ℂ)) * V.steps ⟨m, hm'⟩ (ρ ⟨m, hm'⟩)).trace.re := by
              rw [trace_kronecker_one_mul]
        _ = (adjointMap (V.steps ⟨m, hm'⟩).toLinearMap
              (Y ⟨m + 1, hm⟩ ⊗ₖ (1 : Matrix μ μ ℂ)) * ρ ⟨m, hm'⟩).trace.re := by
              rw [← trace_adjointMap_mul]
        _ ≤ ((Y ⟨m, hm'⟩ ⊗ₖ (1 : Matrix μ μ ℂ)) * ρ ⟨m, hm'⟩).trace.re := by
              rw [trace_mul_comm _ (ρ ⟨m, hm'⟩), trace_mul_comm _ (ρ ⟨m, hm'⟩)]
              exact re_trace_mul_mono_right (hρ.1 ⟨m, hm'⟩) (hY.2.1 m hm)
        _ ≤ V.qipDualObj hk Y := ih hm'
  let last : Fin ((k + 1) / 2) := ⟨(k + 1) / 2 - 1, Nat.sub_lt hr Nat.one_pos⟩
  calc
    V.qipPrimalObj hk ρ = (V.finalAcceptOp hk * ρ last).trace.re := rfl
    _ ≤ ((Y last ⊗ₖ (1 : Matrix μ μ ℂ)) * ρ last).trace.re := by
          rw [trace_mul_comm _ (ρ last), trace_mul_comm _ (ρ last)]
          exact re_trace_mul_mono_right (hρ.1 last) hY.2.2
    _ ≤ V.qipDualObj hk Y := hchain last.val last.isLt

/-- **Soundness of the `QIP(k)` SDP relaxation**: every prover strategy `P` generates a
primal-feasible SDP trajectory whose objective equals `V.acceptProb P`. -/
theorem isQIPPrimalFeasible_of_prover [Fintype ζ] [DecidableEq ζ]
    (V : QIPVerifier k ν μ) (hk : 1 ≤ k) (P : QIPProver k μ ζ) :
    let ρ : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ :=
      fun t => partialTraceRight (V.jointStateAfterProver P t)
    V.IsQIPPrimalFeasible ρ ∧ V.qipPrimalObj hk ρ = V.acceptProb P := by
  intro ρ
  have hr : 0 < (k + 1) / 2 := by omega
  have hpt_ver (t : Fin ((k + 1) / 2)) :
      partialTraceRight (V.jointStateAfterVerifier P (t.val + 1)) = V.steps t (ρ t) := by
    rw [jointStateAfterVerifier, dite_eq_left t.isLt]
    exact partialTraceRight_tensorId (V.steps t) (V.jointStateAfterProver P t)
  refine ⟨⟨fun t => (V.isDensityMatrix_jointStateAfterProver P t).partialTraceRight.posSemidef,
    fun h0 => ?_, fun t ht => ?_⟩, ?_⟩
  · change partialTraceRight (partialTraceRight (liftProverChannel ν (P.steps ⟨0, h0⟩)
      (V.initState ⊗ₖ P.initMemory))) = partialTraceRight V.initState
    rw [partialTraceRight_liftProverChannel, partialTraceRight_kronecker,
      P.isDensityMatrix_init.trace_eq_one, one_smul]
  · change partialTraceRight (partialTraceRight (liftProverChannel ν (P.steps ⟨t + 1, ht⟩)
      (V.jointStateAfterVerifier P (t + 1)))) =
      partialTraceRight (V.steps ⟨t, Nat.lt_of_succ_lt ht⟩ (ρ ⟨t, Nat.lt_of_succ_lt ht⟩))
    rw [partialTraceRight_liftProverChannel, hpt_ver ⟨t, Nat.lt_of_succ_lt ht⟩]
  · let last : Fin ((k + 1) / 2) := ⟨(k + 1) / 2 - 1, Nat.sub_lt hr Nat.one_pos⟩
    have hlast_succ : last.val + 1 = (k + 1) / 2 := Nat.sub_add_cancel hr
    rw [qipPrimalObj, finalAcceptOp, trace_adjointMap_mul, acceptProb, POVM.densityProb,
      finalVerifierState]
    conv_rhs => rw [← hlast_succ, hpt_ver last]

/-- Every prover's acceptance probability is bounded above by every dual certificate `Y`. -/
theorem acceptProb_le_qipDualObj [Fintype ζ] [DecidableEq ζ]
    (V : QIPVerifier k ν μ) (hk : 1 ≤ k) (P : QIPProver k μ ζ)
    {Y : Fin ((k + 1) / 2) → Matrix ν ν ℂ} (hY : V.IsQIPDualFeasible hk Y) :
    V.acceptProb P ≤ V.qipDualObj hk Y := by
  obtain ⟨hfeas, hobj⟩ := V.isQIPPrimalFeasible_of_prover hk P
  rw [← hobj]
  exact V.qipSDP_weak_duality hk hfeas hY

/-- `maxAcceptProb V` is bounded above by every dual certificate `Y`. -/
theorem maxAcceptProb_le_qipDualObj [Nonempty μ] (V : QIPVerifier k ν μ) (hk : 1 ≤ k)
    {Y : Fin ((k + 1) / 2) → Matrix ν ν ℂ} (hY : V.IsQIPDualFeasible hk Y) :
    V.maxAcceptProb ≤ V.qipDualObj hk Y :=
  (V.maxAcceptProb_le_iff).mpr fun _ P => V.acceptProb_le_qipDualObj hk P hY

/-- Optimal value of the `QIP(k)` primal SDP. -/
noncomputable def qipSDPOpt (V : QIPVerifier k ν μ) (hk : 1 ≤ k) : ℝ :=
  sSup { v : ℝ | ∃ ρ, V.IsQIPPrimalFeasible ρ ∧ v = V.qipPrimalObj hk ρ }

/-- The SDP optimum always upper bounds `maxAcceptProb V`. -/
theorem maxAcceptProb_le_qipSDPOpt [Nonempty μ] (V : QIPVerifier k ν μ) (hk : 1 ≤ k) :
    V.maxAcceptProb ≤ V.qipSDPOpt hk := by
  have hbdd : BddAbove { v : ℝ | ∃ ρ, V.IsQIPPrimalFeasible ρ ∧ v = V.qipPrimalObj hk ρ } := by
    refine ⟨1, ?_⟩
    rintro v ⟨ρ, hρ, rfl⟩
    let last : Fin ((k + 1) / 2) := ⟨(k + 1) / 2 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
    have hdm : IsDensityMatrix (ρ last) := hρ.isDensityMatrix last
    rw [qipPrimalObj, trace_mul_comm]
    have h := re_trace_mul_le_of_le_smul_one hdm.posSemidef
      (show V.finalAcceptOp hk ≤ (1 : ℝ) • 1 by rw [one_smul]; exact V.finalAcceptOp_le_one hk)
    rwa [hdm.trace_eq_one, Complex.one_re, mul_one] at h
  rw [V.maxAcceptProb_le_iff]
  intro m P
  obtain ⟨hfeas, hobj⟩ := V.isQIPPrimalFeasible_of_prover hk P
  exact le_csSup hbdd ⟨_, hfeas, hobj.symm⟩

/-- Canonical purification of a density matrix `ρ` on `α` into `α × α`, defined by flattening
`√ρ` into a vector on `α × α`. -/
noncomputable def canonicalPurification {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Matrix α α ℂ) : EuclideanSpace ℂ (α × α) :=
  WithLp.toLp 2 fun p => CFC.sqrt ρ p.1 p.2

theorem partialTraceRight_pureState_canonicalPurification {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    partialTraceRight (pureState (canonicalPurification ρ)) = ρ := by
  have hQ : (CFC.sqrt ρ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hQ2 : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  ext a b
  rw [partialTraceRight_apply]
  conv_rhs => rw [← hQ2, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsym : CFC.sqrt ρ c b = star (CFC.sqrt ρ b c) := by
    have h := congrFun (congrFun hQ.isHermitian.eq c) b
    rw [conjTranspose_apply] at h
    exact h.symm
  simp only [pureState_apply, canonicalPurification, hsym]

theorem norm_canonicalPurification {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    ‖canonicalPurification ρ‖ = 1 := by
  have htr : (pureState (canonicalPurification ρ)).trace = 1 := by
    rw [← trace_partialTraceRight,
      partialTraceRight_pureState_canonicalPurification hρ.posSemidef, hρ.trace_eq_one]
  rw [trace_pureState] at htr
  have hsq : ‖canonicalPurification ρ‖ ^ 2 = 1 := by
    exact_mod_cast htr
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hsq)

/-- **Local unitary alignment of purifications**: if two vectors `ψ, φ ∈ ℂ^{(ν × μ) × ζ}` induce
the same reduced matrix on `ν`, then there exists a unitary `W ∈ U(μ × ζ)` such that
`liftProverChannel ν (ofUnitary W)` maps `|ψ⟩⟨ψ|` to `|φ⟩⟨φ|`. -/
theorem exists_prover_unitary_align [Fintype ζ] [DecidableEq ζ]
    (ψ φ : EuclideanSpace ℂ ((ν × μ) × ζ))
    (hmarg : partialTraceRight (partialTraceRight (pureState ψ)) =
      partialTraceRight (partialTraceRight (pureState φ))) :
    ∃ (W : Matrix (μ × ζ) (μ × ζ) ℂ) (hW : W ∈ unitaryGroup (μ × ζ) ℂ),
      liftProverChannel ν (QuantumChannel.ofUnitary W hW) (pureState ψ) = pureState φ := by
  let A : Matrix (μ × ζ) ν ℂ := Matrix.of fun mp v => ψ.ofLp ((v, mp.1), mp.2)
  let B : Matrix (μ × ζ) ν ℂ := Matrix.of fun mp v => φ.ofLp ((v, mp.1), mp.2)
  have hGram : Aᴴ * A = Bᴴ * B := by
    ext v₁ v₂
    have hm := congrArg star (congrFun (congrFun hmarg v₁) v₂)
    simp only [partialTraceRight_apply, pureState_apply, star_sum, star_mul', star_star] at hm
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simpa only [conjTranspose_apply, A, B, Matrix.of_apply, mul_comm] using hm
  obtain ⟨W, hW, hWAB⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq A B hGram
  refine ⟨W, hW, ?_⟩
  ext ⟨⟨v₁, m₁⟩, p₁⟩ ⟨⟨v₂, m₂⟩, p₂⟩
  simp only [liftProverChannel, QuantumChannel.comp_apply, reindexChannel_apply,
    QuantumChannel.idTensor_toLinearMap, idTensor_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_symm_apply,
    Equiv.prodAssoc_apply, QuantumChannel.ofUnitary_apply]
  have hW_entry (v : ν) (m : μ) (p : ζ) :
      (∑ mp : μ × ζ, W (m, p) mp * ψ.ofLp ((v, mp.1), mp.2)) = φ.ofLp ((v, m), p) := by
    have h := congrFun (congrFun hWAB (m, p)) v
    simpa only [Matrix.mul_apply, A, B, Matrix.of_apply] using h
  rw [Matrix.mul_apply, pureState_apply]
  have hinner : ∀ x : μ × ζ,
      ((W * Matrix.of fun i₁ i₂ : μ × ζ =>
          pureState ψ ((v₁, i₁.1), i₁.2) ((v₂, i₂.1), i₂.2)) (m₁, p₁) x) *
        Wᴴ x (m₂, p₂) =
      φ.ofLp ((v₁, m₁), p₁) * star (W (m₂, p₂) x * ψ.ofLp ((v₂, x.1), x.2)) := by
    intro x
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, pureState_apply, conjTranspose_apply]
    have hsum : (∑ i : μ × ζ, W (m₁, p₁) i *
        (ψ.ofLp ((v₁, i.1), i.2) * star (ψ.ofLp ((v₂, x.1), x.2)))) =
        φ.ofLp ((v₁, m₁), p₁) * star (ψ.ofLp ((v₂, x.1), x.2)) := by
      rw [← hW_entry v₁ m₁ p₁, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, star_mul']
    ring
  rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.mul_sum, ← star_sum, hW_entry v₂ m₂ p₂]

private theorem pureState_toLp_mulVec {α β : Type*} [Fintype α]
    (A : Matrix β α ℂ) (ψ : EuclideanSpace ℂ α) :
    pureState (WithLp.toLp 2 (A *ᵥ ψ.ofLp)) = A * pureState ψ * Aᴴ := by
  ext i j
  simp only [pureState_apply, Matrix.mul_apply, mulVec, dotProduct,
    conjTranspose_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Kitaev–Watrous exactness (unitary prover realization)**: for any `k ≥ 1` and any unitary
verifier `V` (pure initial state `|ψ₀⟩⟨ψ₀|` and unitary verifier steps `U_t`), every primal-feasible
SDP trajectory `ρ` is realized exactly by a unitary prover with private memory `ζ = ν × μ`. -/
theorem exists_unitary_prover_of_isQIPPrimalFeasible [Nonempty (ν × μ)]
    (V : QIPVerifier k ν μ) (hk : 1 ≤ k)
    (ψ₀ : EuclideanSpace ℂ (ν × μ)) (hinit : V.initState = pureState ψ₀)
    (U : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ)
    (hU : ∀ t, U t ∈ unitaryGroup (ν × μ) ℂ)
    (hsteps : ∀ t, V.steps t = QuantumChannel.ofUnitary (U t) (hU t))
    {ρ : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ} (hρ : V.IsQIPPrimalFeasible ρ) :
    ∃ P : QIPProver k μ (ν × μ), V.acceptProb P = V.qipPrimalObj hk ρ := by
  let ζ := ν × μ
  let p₀ : ζ := Classical.choice inferInstance
  let ket0 : EuclideanSpace ℂ ζ := ket p₀
  have hket0 : ‖ket0‖ = 1 := norm_ket p₀
  let φ : Fin ((k + 1) / 2) → EuclideanSpace ℂ ((ν × μ) × ζ) :=
    fun t => canonicalPurification (ρ t)
  have hφ_marg (t : Fin ((k + 1) / 2)) : partialTraceRight (pureState (φ t)) = ρ t :=
    partialTraceRight_pureState_canonicalPurification (hρ.1 t)
  let prevState : Fin ((k + 1) / 2) → EuclideanSpace ℂ ((ν × μ) × ζ) := fun t =>
    if ht : t.val = 0 then
      prodState ψ₀ ket0
    else
      have ht' : t.val - 1 < (k + 1) / 2 := by omega
      WithLp.toLp 2 (((U ⟨t.val - 1, ht'⟩) ⊗ₖ (1 : Matrix ζ ζ ℂ)) *ᵥ (φ ⟨t.val - 1, ht'⟩).ofLp)
  have hprev_pure (t : Fin ((k + 1) / 2)) :
      partialTraceRight (partialTraceRight (pureState (prevState t))) =
        partialTraceRight (partialTraceRight (pureState (φ t))) := by
    rw [hφ_marg t]
    dsimp only [prevState]
    split_ifs with ht
    · have h0 : 0 < (k + 1) / 2 := by omega
      have ht0 : t = ⟨0, h0⟩ := Fin.ext ht
      rw [ht0, hρ.2.1 h0, hinit]
      have hprod : pureState (prodState ψ₀ ket0) = pureState ψ₀ ⊗ₖ pureState ket0 := by
        ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
        simp only [pureState_apply, prodState_apply, kroneckerMap_apply, star_mul']
        ring
      rw [hprod, partialTraceRight_kronecker, (isDensityMatrix_pureState hket0).trace_eq_one,
        one_smul]
    · have htle : t.val < (k + 1) / 2 := t.isLt
      have hm : t.val - 1 + 1 < (k + 1) / 2 := by omega
      have hteq : t = ⟨t.val - 1 + 1, hm⟩ := Fin.ext (by dsimp; omega)
      have hconj : pureState (WithLp.toLp 2
          ((U ⟨t.val - 1, Nat.lt_of_succ_lt hm⟩ ⊗ₖ (1 : Matrix ζ ζ ℂ)) *ᵥ
            (φ ⟨t.val - 1, Nat.lt_of_succ_lt hm⟩).ofLp)) =
          ((V.steps ⟨t.val - 1, Nat.lt_of_succ_lt hm⟩).tensorId ζ)
            (pureState (φ ⟨t.val - 1, Nat.lt_of_succ_lt hm⟩)) := by
        rw [pureState_toLp_mulVec, hsteps ⟨t.val - 1, Nat.lt_of_succ_lt hm⟩]
        change _ = tensorId (krausMap (r := Unit) fun _ => U ⟨t.val - 1, Nat.lt_of_succ_lt hm⟩) ζ _
        rw [tensorId_krausMap, Finset.univ_unique, Finset.sum_singleton]
      rw [hconj, partialTraceRight_tensorId, hφ_marg ⟨t.val - 1, Nat.lt_of_succ_lt hm⟩]
      conv_rhs => rw [hteq, hρ.2.2 (t.val - 1) hm]
  choose W hW hWalign using fun t => exists_prover_unitary_align (prevState t) (φ t) (hprev_pure t)
  let P : QIPProver k μ ζ :=
    { initMemory := pureState ket0
      isDensityMatrix_init := isDensityMatrix_pureState hket0
      steps := fun t => QuantumChannel.ofUnitary (W t) (hW t) }
  have hinv : ∀ (t : ℕ) (ht : t ≤ (k + 1) / 2),
      V.jointStateAfterVerifier P t =
        if h0 : t = 0 then
          pureState (prodState ψ₀ ket0)
        else
          pureState (WithLp.toLp 2
            ((U ⟨t - 1, by omega⟩ ⊗ₖ (1 : Matrix ζ ζ ℂ)) *ᵥ (φ ⟨t - 1, by omega⟩).ofLp)) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [jointStateAfterVerifier, dite_eq_left rfl]
      simp only [P, hinit]
      ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      simp only [pureState_apply, prodState_apply, kroneckerMap_apply, star_mul']
      ring
    | succ m ih =>
      intro hm
      have hm_lt : m < (k + 1) / 2 := by omega
      rw [jointStateAfterVerifier, dite_eq_left hm_lt, dite_eq_right (Nat.succ_ne_zero m)]
      have hprev_eq : V.jointStateAfterVerifier P m = pureState (prevState ⟨m, hm_lt⟩) := by
        rw [ih (Nat.le_of_lt hm_lt)]
        dsimp only [prevState]
        split_ifs <;> rfl
      rw [hprev_eq]
      change ((V.steps ⟨m, hm_lt⟩).tensorId ζ)
        (liftProverChannel ν (QuantumChannel.ofUnitary (W ⟨m, hm_lt⟩) (hW ⟨m, hm_lt⟩))
          (pureState (prevState ⟨m, hm_lt⟩))) = _
      rw [hWalign ⟨m, hm_lt⟩, pureState_toLp_mulVec, hsteps ⟨m, hm_lt⟩]
      change tensorId (krausMap (r := Unit) fun _ => U ⟨m, hm_lt⟩) ζ _ = _
      rw [tensorId_krausMap, Finset.univ_unique, Finset.sum_singleton]
      rfl
  refine ⟨P, ?_⟩
  have hr : 0 < (k + 1) / 2 := by omega
  let last : Fin ((k + 1) / 2) := ⟨(k + 1) / 2 - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hfinal_eq : V.finalVerifierState P = V.steps last (ρ last) := by
    rw [finalVerifierState, hinv ((k + 1) / 2) le_rfl, dite_eq_right hr.ne',
      pureState_toLp_mulVec]
    have htensor : (U last ⊗ₖ (1 : Matrix ζ ζ ℂ)) * pureState (φ last) *
        (U last ⊗ₖ (1 : Matrix ζ ζ ℂ))ᴴ =
        ((V.steps last).tensorId ζ) (pureState (φ last)) := by
      rw [hsteps last]
      change _ = tensorId (krausMap (r := Unit) fun _ => U last) ζ _
      rw [tensorId_krausMap, Finset.univ_unique, Finset.sum_singleton]
    rw [htensor, partialTraceRight_tensorId, hφ_marg last]
  rw [acceptProb, hfinal_eq, POVM.densityProb, qipPrimalObj, finalAcceptOp, trace_adjointMap_mul]

/-- **Exact SDP characterization of `QIP(k)` for unitary verifiers**: the maximum acceptance
probability over all finite-memory provers equals the `QIP(k)` SDP optimum. -/
theorem maxAcceptProb_eq_qipSDPOpt_of_unitary [Nonempty ν] [Nonempty μ]
    (V : QIPVerifier k ν μ) (hk : 1 ≤ k)
    (ψ₀ : EuclideanSpace ℂ (ν × μ)) (hinit : V.initState = pureState ψ₀)
    (U : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ)
    (hU : ∀ t, U t ∈ unitaryGroup (ν × μ) ℂ)
    (hsteps : ∀ t, V.steps t = QuantumChannel.ofUnitary (U t) (hU t)) :
    V.maxAcceptProb = V.qipSDPOpt hk := by
  refine le_antisymm (V.maxAcceptProb_le_qipSDPOpt hk) ?_
  have hne : { v : ℝ | ∃ ρ, V.IsQIPPrimalFeasible ρ ∧ v = V.qipPrimalObj hk ρ }.Nonempty := by
    let P₀ : QIPProver k μ (Fin 1) :=
      { initMemory := maximallyMixed (Fin 1)
        isDensityMatrix_init := isDensityMatrix_maximallyMixed
        steps := fun _ => QuantumChannel.id (μ × Fin 1) }
    obtain ⟨hfeas, hobj⟩ := V.isQIPPrimalFeasible_of_prover hk P₀
    exact ⟨V.acceptProb P₀, _, hfeas, hobj.symm⟩
  refine csSup_le hne ?_
  rintro v ⟨ρ, hρ, rfl⟩
  obtain ⟨P, hP⟩ := V.exists_unitary_prover_of_isQIPPrimalFeasible hk ψ₀ hinit U hU hsteps hρ
  rw [← hP]
  exact V.acceptProb_le_maxAcceptProb P

/-! ### Exact strong duality for `QIP(1)` (1-message quantum proofs / QMA) -/

/-- For a 1-message verifier `V : QIPVerifier 1 Unit μ`, the pulled-back acceptance operator on the
witness register `μ` has maximum eigenvalue equal to `maxAcceptProb V`, attained by an eigenvector
prover and certified by the matching scalar dual certificate `λ_max • 1`. -/
theorem qip1_strong_duality [Nonempty μ] (V : QIPVerifier 1 Unit μ) :
    let e : (Unit × μ) ≃ μ := Equiv.punitProd μ
    let Q : Matrix μ μ ℂ := Matrix.reindex e e (V.finalAcceptOp le_rfl)
    ∃ (hQ : Q.IsHermitian) (m₀ : μ),
      (∀ m, hQ.eigenvalues m ≤ hQ.eigenvalues m₀) ∧
      V.maxAcceptProb = hQ.eigenvalues m₀ ∧
      (∃ P : QIPProver 1 μ Unit, V.acceptProb P = hQ.eigenvalues m₀) ∧
      (∃ Y : Fin 1 → Matrix Unit Unit ℂ,
        V.IsQIPDualFeasible le_rfl Y ∧ V.qipDualObj le_rfl Y = hQ.eigenvalues m₀) := by
  intro e Q
  have hQpsd : Q.PosSemidef := (V.finalAcceptOp_posSemidef le_rfl).submatrix _
  have hQ : Q.IsHermitian := hQpsd.isHermitian
  obtain ⟨m₀, -, hm₀⟩ := Finset.exists_max_image Finset.univ hQ.eigenvalues Finset.univ_nonempty
  have hmax : ∀ m, hQ.eigenvalues m ≤ hQ.eigenvalues m₀ := fun m => hm₀ m (Finset.mem_univ m)
  let lam := hQ.eigenvalues m₀
  let Y : Fin 1 → Matrix Unit Unit ℂ := fun _ => lam • (1 : Matrix Unit Unit ℂ)
  have hQle : Q ≤ lam • (1 : Matrix μ μ ℂ) := by
    rw [Matrix.le_iff]
    let U : Matrix μ μ ℂ := (hQ.eigenvectorUnitary : Matrix μ μ ℂ)
    have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
    have hdiag1 : diagonal (fun _ : μ => (lam : ℂ)) = lam • (1 : Matrix μ μ ℂ) := by
      ext a b
      by_cases hab : a = b <;> simp [hab, Complex.real_smul]
    have h1 : lam • (1 : Matrix μ μ ℂ) = U * diagonal (fun _ : μ => (lam : ℂ)) * Uᴴ := by
      rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    have hs : Q = U * diagonal (RCLike.ofReal ∘ hQ.eigenvalues) * Uᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, U] using hQ.spectral_theorem
    have hEq : lam • (1 : Matrix μ μ ℂ) - Q =
        U * diagonal (fun m => ((lam - hQ.eigenvalues m : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => arg 1; rw [h1]
      conv_lhs => arg 2; rw [hs]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.sub_apply, diagonal_apply_eq, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sub]
      · simp [hab]
    rw [hEq]
    exact (posSemidef_diagonal_iff.mpr fun m =>
      RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hmax m))).mul_mul_conjTranspose_same U
  have hYfeas : V.IsQIPDualFeasible le_rfl Y := by
    refine ⟨fun _ => ?_, fun t ht => absurd ht (by omega), ?_⟩
    · change (lam • (1 : Matrix Unit Unit ℂ))ᴴ = _
      rw [conjTranspose_smul, star_trivial, conjTranspose_one]
    · rw [Matrix.le_iff]
      have hsub := (Matrix.le_iff.mp hQle).submatrix e
      have hEq : (lam • (1 : Matrix μ μ ℂ) - Q).submatrix e e =
          Y ⟨0, by omega⟩ ⊗ₖ (1 : Matrix μ μ ℂ) - V.finalAcceptOp le_rfl := by
        ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
        simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Q, Matrix.reindex_apply, Y, kroneckerMap_apply, Complex.real_smul, e,
          Equiv.punitProd_apply]
        by_cases hab : a = b <;> simp [hab]
      rwa [hEq] at hsub
  have hYobj : V.qipDualObj le_rfl Y = lam := by
    rw [qipDualObj]
    change ((lam • (1 : Matrix Unit Unit ℂ)) * partialTraceRight V.initState).trace.re = lam
    rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_partialTraceRight,
      V.isDensityMatrix_init.trace_eq_one, Complex.real_smul, mul_one, Complex.ofReal_re]
  let w : EuclideanSpace ℂ μ := hQ.eigenvectorBasis m₀
  have hw : ‖w‖ = 1 := hQ.eigenvectorBasis.orthonormal.1 m₀
  let ρw : Matrix (μ × Unit) (μ × Unit) ℂ := pureState w ⊗ₖ (1 : Matrix Unit Unit ℂ)
  have hρw : IsDensityMatrix ρw :=
    (isDensityMatrix_pureState hw).kronecker
      ⟨PosSemidef.one, by simp [Matrix.trace]⟩
  let P : QIPProver 1 μ Unit :=
    { initMemory := 1
      isDensityMatrix_init := ⟨PosSemidef.one, by simp [Matrix.trace]⟩
      steps := fun _ => QuantumChannel.const (μ × Unit) ρw hρw }
  have hPacc : V.acceptProb P = lam := by
    obtain ⟨_, hobj⟩ := V.isQIPPrimalFeasible_of_prover le_rfl P
    rw [← hobj, qipPrimalObj]
    have hstate : partialTraceRight (V.jointStateAfterProver P ⟨0, by omega⟩) =
        Matrix.reindex e.symm e.symm (pureState w) := by
      ext ⟨⟨⟩, m₁⟩ ⟨⟨⟩, m₂⟩
      simp only [partialTraceRight_apply, jointStateAfterProver, jointStateAfterVerifier,
        liftProverChannel, QuantumChannel.comp_apply, reindexChannel_apply,
        QuantumChannel.idTensor_toLinearMap, idTensor_apply, P, QuantumChannel.const_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_symm_apply,
        Equiv.prodAssoc_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.smul_apply,
        smul_eq_mul, ρw, kroneckerMap_apply, Matrix.one_apply_eq, mul_one, e,
        Equiv.punitProd_apply]
      have htr1 : (Matrix.of fun i₁ i₂ : μ × Unit =>
          V.initState ((), i₁.1) ((), i₂.1)).trace = 1 := by
        have hEq : (Matrix.of fun i₁ i₂ : μ × Unit =>
            V.initState ((), i₁.1) ((), i₂.1)).trace = V.initState.trace := by
          simp only [Matrix.trace, diag_apply, Matrix.of_apply, Fintype.sum_prod_type,
            Finset.univ_unique, Finset.sum_singleton]
        rw [hEq, V.isDensityMatrix_init.trace_eq_one]
      rw [htr1, one_mul]
    change (V.finalAcceptOp le_rfl *
        partialTraceRight (V.jointStateAfterProver P ⟨0, by omega⟩)).trace.re = lam
    rw [hstate]
    have htr : (V.finalAcceptOp le_rfl * Matrix.reindex e.symm e.symm (pureState w)).trace =
        (Q * pureState w).trace := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Q, Matrix.reindex_apply,
        Matrix.submatrix_apply, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
      rfl
    rw [htr]
    have hp : pureState w = vecMulVec w.ofLp (star w.ofLp) := by
      ext a b
      simp only [pureState_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hmv : Q *ᵥ w.ofLp = lam • w.ofLp := hQ.mulVec_eigenvectorBasis m₀
    rw [hp, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm, hmv, dotProduct_smul]
    have hnorm : star w.ofLp ⬝ᵥ w.ofLp = 1 := by
      have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hw] at hi
      simpa only [RCLike.ofReal_one, one_pow] using hi
    rw [hnorm, Complex.real_smul, mul_one, Complex.ofReal_re]
  have hmax_eq : V.maxAcceptProb = lam :=
    le_antisymm (hYobj ▸ V.maxAcceptProb_le_qipDualObj le_rfl hYfeas)
      (hPacc ▸ V.acceptProb_le_maxAcceptProb P)
  exact ⟨hQ, m₀, hmax, hmax_eq, ⟨P, hPacc⟩, ⟨Y, hYfeas, hYobj⟩⟩

/-! ### Reduction of `QIP(k)` threshold feasibility to the MMW parallel SDP solver -/

section MMWReduction

omit [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] in
/-- Extract the `t`-th diagonal block (scaled by `r = (k + 1) / 2`) from a joint matrix on
`Fin ((k + 1) / 2) × (ν × μ)`. -/
@[expose] noncomputable def qipBlock (k : ℕ) (X : Matrix (Fin ((k + 1) / 2) × (ν × μ))
    (Fin ((k + 1) / 2) × (ν × μ)) ℂ) (t : Fin ((k + 1) / 2)) :
    Matrix (ν × μ) (ν × μ) ℂ :=
  (((k + 1) / 2 : ℕ) : ℂ) • X.submatrix (fun x => (t, x)) (fun x => (t, x))

omit [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] in
/-- Pack a tuple of density matrices `ρ : Fin r → Matrix (ν × μ) (ν × μ) ℂ` into a single
block-diagonal density matrix on `Fin r × (ν × μ)`. -/
@[expose] noncomputable def qipPack (k : ℕ)
    (ρ : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ) :
    Matrix (Fin ((k + 1) / 2) × (ν × μ)) (Fin ((k + 1) / 2) × (ν × μ)) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then ((((k + 1) / 2 : ℕ) : ℂ)⁻¹) * ρ p.1 p.2 q.2 else 0

omit [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] in
theorem qipBlock_qipPack (hk : 1 ≤ k)
    (ρ : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ) (t : Fin ((k + 1) / 2)) :
    qipBlock k (qipPack k ρ) t = ρ t := by
  have hr : (0 : ℕ) < (k + 1) / 2 := by omega
  have hne : (((k + 1) / 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  ext x y
  simp only [qipBlock, qipPack, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.of_apply,
    ite_true, smul_eq_mul, ← mul_assoc]
  rw [mul_inv_cancel₀ hne, one_mul]

omit [DecidableEq ν] [DecidableEq μ] in
theorem isDensityMatrix_qipPack (hk : 1 ≤ k)
    {ρ : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ}
    (hρ : ∀ t, IsDensityMatrix (ρ t)) :
    IsDensityMatrix (qipPack k ρ) := by
  have hr : 0 < (k + 1) / 2 := by omega
  have hinv_nn : (0 : ℂ) ≤ ((((k + 1) / 2 : ℕ) : ℂ)⁻¹) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine ⟨?_, ?_⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · ext ⟨t₁, x₁⟩ ⟨t₂, x₂⟩
      simp only [conjTranspose_apply, qipPack, Matrix.of_apply]
      by_cases h : t₂ = t₁
      · subst h
        simp only [ite_true, star_mul', ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
          Complex.star_def, Complex.conj_ofReal]
        have hh := congrFun (congrFun (hρ t₂).posSemidef.isHermitian.eq x₁) x₂
        rw [conjTranspose_apply, Complex.star_def] at hh
        rw [hh]
      · simp [h, Ne.symm h]
    · have hsum : star v ⬝ᵥ (qipPack k ρ *ᵥ v) =
          ∑ t : Fin ((k + 1) / 2),
            ((((k + 1) / 2 : ℕ) : ℂ)⁻¹) *
              (star (fun x => v (t, x)) ⬝ᵥ (ρ t *ᵥ fun x => v (t, x))) := by
        simp only [dotProduct, mulVec, Pi.star_apply, qipPack, Matrix.of_apply]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single t
          (fun t' _ ht' => Finset.sum_eq_zero fun y _ => by simp [Ne.symm ht']) (by simp)]
        simp only [ite_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsum]
      exact Finset.sum_nonneg fun t _ =>
        mul_nonneg hinv_nn ((hρ t).posSemidef.dotProduct_mulVec_nonneg _)
  · rw [Matrix.trace, Fintype.sum_prod_type]
    have hterm (t : Fin ((k + 1) / 2)) :
        (∑ x : ν × μ, qipPack k ρ (t, x) (t, x)) = ((((k + 1) / 2 : ℕ) : ℂ)⁻¹) := by
      simp only [qipPack, Matrix.of_apply, ite_true, ← Finset.mul_sum]
      have htr : (∑ x : ν × μ, ρ t x x) = 1 := (hρ t).trace_eq_one
      rw [htr, mul_one]
    simp_rw [diag_apply, hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr.ne')

/-- The block-structured constraint superoperator `Φ_QIP` encoding all `QIP(k)` marginal
consistency equations and the acceptance-threshold inequality into a single linear map into
`Matrix ((Fin r × Bool × ν) ⊕ Unit) ((Fin r × Bool × ν) ⊕ Unit) ℂ`. -/
noncomputable def qipConstraintMap (V : QIPVerifier k ν μ) (hk : 1 ≤ k) :
    Matrix (Fin ((k + 1) / 2) × (ν × μ)) (Fin ((k + 1) / 2) × (ν × μ)) ℂ →ₗ[ℂ]
      Matrix ((Fin ((k + 1) / 2) × Bool × ν) ⊕ Unit)
        ((Fin ((k + 1) / 2) × Bool × ν) ⊕ Unit) ℂ where
  toFun X :=
    let hr : 0 < (k + 1) / 2 := by omega
    let last : Fin ((k + 1) / 2) := ⟨(k + 1) / 2 - 1, Nat.sub_lt hr Nat.one_pos⟩
    let block (t : Fin ((k + 1) / 2)) : Matrix ν ν ℂ :=
      if h0 : t.val = 0 then
        partialTraceRight (qipBlock k X t)
      else
        partialTraceRight (qipBlock k X t) -
          partialTraceRight (V.steps ⟨t.val - 1, by omega⟩ (qipBlock k X ⟨t.val - 1, by omega⟩))
    Matrix.fromBlocks
      (Matrix.of fun p q : Fin ((k + 1) / 2) × Bool × ν =>
        if p.1 = q.1 ∧ p.2.1 = q.2.1 then
          (if p.2.1 then -(block p.1 p.2.2 q.2.2) else block p.1 p.2.2 q.2.2)
        else 0)
      0 0
      (Matrix.of fun _ _ : Unit => -(V.finalAcceptOp hk * qipBlock k X last).trace)
  map_add' X Y := by
    have hblk (t : Fin ((k + 1) / 2)) :
        qipBlock k (X + Y) t = qipBlock k X t + qipBlock k Y t := by
      ext x y
      simp only [qipBlock, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.add_apply,
        smul_add]
    ext a b
    rcases a with ⟨t₁, b₁, v₁⟩ | ⟨⟩ <;> rcases b with ⟨t₂, b₂, v₂⟩ | ⟨⟩
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.of_apply]
      by_cases h : t₁ = t₂ ∧ b₁ = b₂
      · rcases h with ⟨rfl, rfl⟩
        simp only [and_self, ite_true, hblk, partialTraceRight_add, QuantumChannel.map_add]
        by_cases h0 : t₁.val = 0
        · simp only [dite_eq_left h0]
          cases b₁ with
          | false => simp only [Bool.false_eq_true, ite_false, Matrix.add_apply]
          | true => simp only [ite_true, Matrix.add_apply]; ring
        · simp only [dite_eq_right h0]
          cases b₁ <;>
            simp only [ite_true, Bool.false_eq_true, ite_false, Matrix.sub_apply,
              Matrix.add_apply] <;> ring
      · simp [h]
    · simp
    · simp
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.of_apply, hblk,
        Matrix.mul_add, trace_add]
      ring
  map_smul' c X := by
    have hblk (t : Fin ((k + 1) / 2)) :
        qipBlock k (c • X) t = c • qipBlock k X t := by
      ext x y
      simp only [qipBlock, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
      ring
    ext a b
    rcases a with ⟨t₁, b₁, v₁⟩ | ⟨⟩ <;> rcases b with ⟨t₂, b₂, v₂⟩ | ⟨⟩
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply,
        smul_eq_mul]
      by_cases h : t₁ = t₂ ∧ b₁ = b₂
      · rcases h with ⟨rfl, rfl⟩
        simp only [and_self, ite_true, hblk, partialTraceRight_smul, QuantumChannel.map_smul]
        by_cases h0 : t₁.val = 0
        · simp only [dite_eq_left h0]
          cases b₁ with
          | false => simp only [Bool.false_eq_true, ite_false, Matrix.smul_apply, smul_eq_mul]
          | true => simp only [ite_true, Matrix.smul_apply, smul_eq_mul]; ring
        · simp only [dite_eq_right h0]
          cases b₁ <;>
            simp only [ite_true, Bool.false_eq_true, ite_false, Matrix.sub_apply,
              Matrix.smul_apply, smul_eq_mul] <;> ring
      · simp [h]
    · simp
    · simp
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply,
        hblk, Matrix.mul_smul, trace_smul, smul_eq_mul]
      ring

/-- Target right-hand side `B_QIP(γ)` for testing whether `QIP(k)` verifier `V` admits a strategy
achieving acceptance probability at least `γ`. -/
noncomputable def qipConstraintTarget (V : QIPVerifier k ν μ) (γ : ℝ) :
    Matrix ((Fin ((k + 1) / 2) × Bool × ν) ⊕ Unit)
      ((Fin ((k + 1) / 2) × Bool × ν) ⊕ Unit) ℂ :=
  Matrix.fromBlocks
    (Matrix.of fun p q : Fin ((k + 1) / 2) × Bool × ν =>
      if p.1 = q.1 ∧ p.2.1 = q.2.1 then
        if p.1.val = 0 then
          if p.2.1 then -(partialTraceRight V.initState p.2.2 q.2.2)
          else partialTraceRight V.initState p.2.2 q.2.2
        else 0
      else 0)
    0 0
    (Matrix.of fun _ _ : Unit => (-(γ : ℂ)))

omit [Fintype ν] [DecidableEq ν] in
/-- Helper: a block-diagonal Hermitian matrix over `Fin r × Bool` plus a scalar `Unit` block is
Hermitian iff every block is Hermitian and the scalar is real. -/
private theorem isHermitian_fromBlocks_qip {r : ℕ} (M : Fin r → Bool → Matrix ν ν ℂ)
    (hM : ∀ t b, (M t b).IsHermitian) (s : ℝ) :
    (Matrix.fromBlocks
      (Matrix.of fun p q : Fin r × Bool × ν =>
        if p.1 = q.1 ∧ p.2.1 = q.2.1 then M p.1 p.2.1 p.2.2 q.2.2 else 0)
      0 0
      (Matrix.of fun _ _ : Unit => (s : ℂ))).IsHermitian := by
  ext a b
  rcases a with ⟨t₁, b₁, v₁⟩ | ⟨⟩ <;> rcases b with ⟨t₂, b₂, v₂⟩ | ⟨⟩
  · simp only [conjTranspose_apply, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    by_cases h : t₁ = t₂ ∧ b₁ = b₂
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ite_true]
      have hh := congrFun (congrFun (hM t₁ b₁).eq v₁) v₂
      rwa [conjTranspose_apply] at hh
    · have h' : ¬(t₂ = t₁ ∧ b₂ = b₁) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
      simp [h, h']
  · simp
  · simp
  · simp [conjTranspose_apply]

omit [Fintype ν] [DecidableEq ν] in
/-- Helper: block-diagonal `fromBlocks` Loewner bound from per-block bounds. -/
private theorem fromBlocks_qip_posSemidef [Finite ν] {r : ℕ} (M : Fin r → Bool → Matrix ν ν ℂ)
    (hM : ∀ t b, (M t b).PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    (Matrix.fromBlocks
      (Matrix.of fun p q : Fin r × Bool × ν =>
        if p.1 = q.1 ∧ p.2.1 = q.2.1 then M p.1 p.2.1 p.2.2 q.2.2 else 0)
      0 0
      (Matrix.of fun _ _ : Unit => (s : ℂ))).PosSemidef := by
  have := Fintype.ofFinite ν
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_fromBlocks_qip M (fun t b => (hM t b).isHermitian) s) fun v => ?_
  have hquad : star v ⬝ᵥ ((Matrix.fromBlocks
      (Matrix.of fun p q : Fin r × Bool × ν =>
        if p.1 = q.1 ∧ p.2.1 = q.2.1 then M p.1 p.2.1 p.2.2 q.2.2 else 0)
      0 0
      (Matrix.of fun _ _ : Unit => (s : ℂ))) *ᵥ v) =
      (∑ t : Fin r, ∑ b : Bool,
        star (fun x => v (Sum.inl (t, b, x))) ⬝ᵥ
          (M t b *ᵥ fun x => v (Sum.inl (t, b, x)))) +
      (s : ℂ) * (star (v (Sum.inr ())) * v (Sum.inr ())) := by
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.star_apply,
      Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single t
        (fun t' _ ht' => Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun y _ => by
          simp [Ne.symm ht']) (by simp)]
      rw [Finset.sum_eq_single b
        (fun b' _ hb' => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hb']) (by simp)]
      simp only [and_self, ite_true]
    · ring
  rw [hquad]
  refine add_nonneg (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun b _ =>
    (hM t b).dotProduct_mulVec_nonneg _) ?_
  have h1 : (0 : ℂ) ≤ (s : ℂ) := RCLike.ofReal_nonneg.mpr hs
  have h2 : (0 : ℂ) ≤ star (v (Sum.inr ())) * v (Sum.inr ()) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)
  exact mul_nonneg h1 h2

theorem isHermiticityPreserving_qipConstraintMap (V : QIPVerifier k ν μ) (hk : 1 ≤ k) :
    IsHermiticityPreserving (V.qipConstraintMap hk) := by
  intro X hX
  have hblk_h (t : Fin ((k + 1) / 2)) : (qipBlock k X t).IsHermitian := by
    change ((((k + 1) / 2 : ℕ) : ℂ) • X.submatrix (fun x => (t, x)) (fun x => (t, x)))ᴴ = _
    rw [conjTranspose_smul, conjTranspose_submatrix, hX.eq, Complex.star_def, map_natCast]
    rfl
  have hpt_h {A : Matrix (ν × μ) (ν × μ) ℂ} (hA : A.IsHermitian) :
      (partialTraceRight A).IsHermitian := by
    ext v₁ v₂
    simp only [conjTranspose_apply, partialTraceRight_apply, star_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hh := congrFun (congrFun hA.eq (v₁, m)) (v₂, m)
    rwa [conjTranspose_apply] at hh
  have htr_re : ((V.finalAcceptOp hk * qipBlock k X ⟨(k + 1) / 2 - 1,
      Nat.sub_lt (by omega) Nat.one_pos⟩).trace.re : ℂ) =
      (V.finalAcceptOp hk * qipBlock k X ⟨(k + 1) / 2 - 1,
        Nat.sub_lt (by omega) Nat.one_pos⟩).trace := by
    have hconj := trace_conjTranspose
      (V.finalAcceptOp hk * qipBlock k X ⟨(k + 1) / 2 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
    rw [conjTranspose_mul, (V.finalAcceptOp_posSemidef hk).isHermitian.eq, (hblk_h _).eq,
      trace_mul_comm] at hconj
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)
  have hM : ∀ (t : Fin ((k + 1) / 2)) (b : Bool),
      (if b then
        -(if h0 : t.val = 0 then partialTraceRight (qipBlock k X t)
          else partialTraceRight (qipBlock k X t) -
            partialTraceRight (V.steps ⟨t.val - 1, by omega⟩ (qipBlock k X ⟨t.val - 1, by omega⟩)))
      else
        (if h0 : t.val = 0 then partialTraceRight (qipBlock k X t)
          else partialTraceRight (qipBlock k X t) -
            partialTraceRight (V.steps ⟨t.val - 1, by omega⟩
              (qipBlock k X ⟨t.val - 1, by omega⟩)))).IsHermitian := by
    intro t b
    have hbase : (if h0 : t.val = 0 then partialTraceRight (qipBlock k X t)
        else partialTraceRight (qipBlock k X t) -
          partialTraceRight (V.steps ⟨t.val - 1, by omega⟩
            (qipBlock k X ⟨t.val - 1, by omega⟩))).IsHermitian := by
      split_ifs
      · exact hpt_h (hblk_h t)
      · exact (hpt_h (hblk_h t)).sub
          (hpt_h ((V.steps _).completelyPositive.isHermiticityPreserving _ (hblk_h _)))
    cases b
    · exact hbase
    · exact hbase.neg
  have h := isHermitian_fromBlocks_qip _ hM
    (-(V.finalAcceptOp hk * qipBlock k X ⟨(k + 1) / 2 - 1,
      Nat.sub_lt (by omega) Nat.one_pos⟩).trace.re)
  convert h using 1
  ext a b
  rcases a with ⟨t₁, b₁, v₁⟩ | ⟨⟩ <;> rcases b with ⟨t₂, b₂, v₂⟩ | ⟨⟩
  · simp only [qipConstraintMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.fromBlocks_apply₁₁,
      Matrix.of_apply]
    by_cases heq : t₁ = t₂ ∧ b₁ = b₂
    · rcases heq with ⟨rfl, rfl⟩
      simp only [and_self, ite_true]
      cases b₁ <;> simp only [ite_true, Bool.false_eq_true, ite_false, Matrix.neg_apply]
    · simp [heq]
  · simp [qipConstraintMap]
  · simp [qipConstraintMap]
  · simp only [qipConstraintMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Complex.ofReal_neg, htr_re]

theorem isHermitian_qipConstraintTarget (V : QIPVerifier k ν μ) (γ : ℝ) :
    (V.qipConstraintTarget γ).IsHermitian := by
  have hpt : (partialTraceRight V.initState).IsHermitian :=
    (V.isDensityMatrix_init.partialTraceRight).posSemidef.isHermitian
  have h := isHermitian_fromBlocks_qip
    (fun (t : Fin ((k + 1) / 2)) (b : Bool) =>
      if t.val = 0 then
        if b then -partialTraceRight V.initState else partialTraceRight V.initState
      else 0)
    (fun t b => by
      split_ifs
      · exact hpt.neg
      · exact hpt
      · exact isHermitian_zero)
    (-γ)
  convert h using 1
  ext a b
  rcases a with ⟨t₁, b₁, v₁⟩ | ⟨⟩ <;> rcases b with ⟨t₂, b₂, v₂⟩ | ⟨⟩
  · simp only [qipConstraintTarget, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    by_cases heq : t₁ = t₂ ∧ b₁ = b₂
    · rcases heq with ⟨rfl, rfl⟩
      simp only [and_self, ite_true]
      by_cases h0 : t₁.val = 0
      · simp only [h0, ite_true]
        cases b₁ <;> simp only [ite_true, Bool.false_eq_true, ite_false, Matrix.neg_apply]
      · simp [h0]
    · simp [heq]
  · simp [qipConstraintTarget]
  · simp [qipConstraintTarget]
  · simp [qipConstraintTarget]

/-- Exact primal embedding: any primal-feasible QIP trajectory with acceptance probability `≥ γ`
yields a feasible density matrix for `qipConstraintMap V hk X ≤ qipConstraintTarget V γ`. -/
theorem qipConstraintMap_le_of_isQIPPrimalFeasible (V : QIPVerifier k ν μ) (hk : 1 ≤ k) {γ : ℝ}
    {ρ : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ}
    (hρ : V.IsQIPPrimalFeasible ρ) (hγ : γ ≤ V.qipPrimalObj hk ρ) :
    IsDensityMatrix (qipPack k ρ) ∧
      V.qipConstraintMap hk (qipPack k ρ) ≤ V.qipConstraintTarget γ := by
  refine ⟨isDensityMatrix_qipPack hk (fun t => hρ.isDensityMatrix t), ?_⟩
  rw [Matrix.le_iff]
  have hhr : 0 < (k + 1) / 2 := by omega
  let last : Fin ((k + 1) / 2) := ⟨(k + 1) / 2 - 1, Nat.sub_lt hhr Nat.one_pos⟩
  have htr_re : ((V.finalAcceptOp hk * ρ last).trace.re : ℂ) =
      (V.finalAcceptOp hk * ρ last).trace := by
    have hnn := (V.finalAcceptOp_posSemidef hk).trace_mul_nonneg (hρ.1 last)
    exact Complex.ext rfl (by simp only [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp hnn).2)
  have hEq : V.qipConstraintTarget γ - V.qipConstraintMap hk (qipPack k ρ) =
      Matrix.fromBlocks
        (Matrix.of fun p q : Fin ((k + 1) / 2) × Bool × ν =>
          if p.1 = q.1 ∧ p.2.1 = q.2.1 then (0 : Matrix ν ν ℂ) p.2.2 q.2.2 else 0)
        0 0
        (Matrix.of fun _ _ : Unit => (((V.qipPrimalObj hk ρ - γ : ℝ)) : ℂ)) := by
    ext a b
    rcases a with ⟨t₁, b₁, v₁⟩ | ⟨⟩ <;> rcases b with ⟨t₂, b₂, v₂⟩ | ⟨⟩
    · simp only [qipConstraintTarget, qipConstraintMap, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, qipBlock_qipPack hk]
      by_cases h : t₁ = t₂ ∧ b₁ = b₂
      · rcases h with ⟨rfl, rfl⟩
        simp only [and_self, ite_true, Matrix.zero_apply]
        by_cases h0 : t₁.val = 0
        · have ht0 : t₁ = ⟨0, hhr⟩ := Fin.ext h0
          rw [ite_eq_left h0, dite_eq_left h0, ht0, hρ.2.1 hhr]
          cases b₁ <;> simp
        · rw [ite_eq_right h0, dite_eq_right h0]
          have ht1 : t₁.val < (k + 1) / 2 := t₁.isLt
          have hm : t₁.val - 1 + 1 < (k + 1) / 2 := by omega
          have hcons : partialTraceRight (ρ t₁) =
              partialTraceRight (V.steps ⟨t₁.val - 1, by omega⟩ (ρ ⟨t₁.val - 1, by omega⟩)) := by
            have h := hρ.2.2 (t₁.val - 1) hm
            have hteq : (⟨t₁.val - 1 + 1, hm⟩ : Fin ((k + 1) / 2)) = t₁ := Fin.ext (by dsimp; omega)
            rwa [hteq] at h
          rw [hcons, sub_self]
          cases b₁ <;> simp
      · simp [h]
    · simp [qipConstraintTarget, qipConstraintMap]
    · simp [qipConstraintTarget, qipConstraintMap]
    · simp only [qipConstraintTarget, qipConstraintMap, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, qipBlock_qipPack hk,
        Complex.ofReal_sub, qipPrimalObj]
      change -(γ : ℂ) - -(V.finalAcceptOp hk * ρ last).trace =
        ((V.finalAcceptOp hk * ρ last).trace.re : ℂ) - (γ : ℂ)
      rw [htr_re]
      ring
  rw [hEq]
  exact fromBlocks_qip_posSemidef (fun _ _ => 0) (fun _ _ => PosSemidef.zero) (sub_nonneg.mpr hγ)

/-- Explicit Loewner width bound `W = 2 r + |γ| + 1` for the `QIP(k)` constraint superoperator
on every density matrix `X`. -/
theorem qipConstraintMap_width_bound (V : QIPVerifier k ν μ) (hk : 1 ≤ k) (γ : ℝ)
    {X : Matrix (Fin ((k + 1) / 2) × (ν × μ)) (Fin ((k + 1) / 2) × (ν × μ)) ℂ}
    (hX : IsDensityMatrix X) :
    let W : ℝ := 2 * (((k + 1) / 2 : ℕ) : ℝ) + |γ| + 1;
    -(W • 1) ≤ V.qipConstraintMap hk X - V.qipConstraintTarget γ ∧
      V.qipConstraintMap hk X - V.qipConstraintTarget γ ≤ W • 1 := by
  intro W
  let r : ℕ := (k + 1) / 2
  have hhr : 0 < r := by omega
  have hblk_psd (t : Fin r) : (qipBlock k X t).PosSemidef := by
    have hnn : (0 : ℂ) ≤ (r : ℂ) := RCLike.ofReal_nonneg.mpr (Nat.cast_nonneg r)
    exact (hX.posSemidef.submatrix _).smul hnn
  have hblk_tr_le (t : Fin r) : (qipBlock k X t).trace.re ≤ (r : ℝ) := by
    have hsub_tr : (X.submatrix (fun x => (t, x)) (fun x => (t, x))).trace.re ≤ 1 := by
      have hdiag_nn (p : Fin r × (ν × μ)) : 0 ≤ (X p p).re := by
        have h := (Complex.nonneg_iff.mp (hX.posSemidef.diag_nonneg (i := p))).1
        exact h
      have htot : (∑ t' : Fin r, ∑ x : ν × μ, (X (t', x) (t', x)).re) = 1 := by
        have h := congrArg Complex.re hX.trace_eq_one
        rw [Matrix.trace, Fintype.sum_prod_type, Complex.re_sum, Complex.one_re] at h
        simpa only [Complex.re_sum, diag_apply] using h
      rw [Matrix.trace, Complex.re_sum]
      rw [← htot]
      exact Finset.single_le_sum (fun t' _ => Finset.sum_nonneg fun x _ => hdiag_nn (t', x))
        (Finset.mem_univ t)
    rw [qipBlock, trace_smul]
    have h1 : ((r : ℂ) * (X.submatrix (fun x => (t, x)) (fun x => (t, x))).trace).re =
        (r : ℝ) * (X.submatrix (fun x => (t, x)) (fun x => (t, x))).trace.re := by
      rw [← Complex.ofReal_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    change ((r : ℂ) * _).re ≤ (r : ℝ)
    rw [h1]
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hpsd_le_tr {A : Matrix ν ν ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : A.trace.re ≤ c) :
      A ≤ c • (1 : Matrix ν ν ℂ) := by
    refine le_smul_one_of_forall_density_trace_le hA.isHermitian fun U hU => ?_
    have hU1 : U ≤ 1 := by
      rw [Matrix.le_iff]
      let hH := hU.posSemidef.isHermitian
      let U' : Matrix ν ν ℂ := (hH.eigenvectorUnitary : Matrix ν ν ℂ)
      have hUU : U' * U'ᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      have hsum1 : ∑ i, hH.eigenvalues i = 1 := by
        have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
        rw [hU.trace_eq_one, Complex.one_re, Complex.re_sum] at h
        have hre : (∑ i, (RCLike.ofReal (K := ℂ) (hH.eigenvalues i)).re) =
            ∑ i, hH.eigenvalues i := Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
        rw [hre] at h
        exact h.symm
      have hEq : (1 : Matrix ν ν ℂ) - U =
          U' * diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * U'ᴴ := by
        have hs : U = U' * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * U'ᴴ := by
          simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, U'] using
            hH.spectral_theorem
        have h1' : (1 : Matrix ν ν ℂ) = U' * (1 : Matrix ν ν ℂ) * U'ᴴ := by
          rw [Matrix.mul_one, hUU]
        conv_lhs => arg 1; rw [h1']
        conv_lhs => arg 2; rw [hs]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2
        ext a b
        by_cases hab : a = b
        · subst hab
          simp only [Matrix.sub_apply, Matrix.one_apply_eq, diagonal_apply_eq,
            Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sub,
            Complex.ofReal_one]
        · simp [hab]
      rw [hEq]
      exact (posSemidef_diagonal_iff.mpr fun i =>
        RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr <| hsum1 ▸
          Finset.single_le_sum (fun j _ => hU.posSemidef.eigenvalues_nonneg j)
            (Finset.mem_univ i))).mul_mul_conjTranspose_same U'
    have h2 := re_trace_mul_mono_right hA hU1
    rw [Matrix.mul_one, trace_mul_comm] at h2
    exact h2.trans hc
  have hpt_le (t : Fin r) : partialTraceRight (qipBlock k X t) ≤ (r : ℝ) • (1 : Matrix ν ν ℂ) :=
    hpsd_le_tr (posSemidef_partialTraceRight (hblk_psd t))
      (by rw [trace_partialTraceRight]; exact hblk_tr_le t)
  have hstep_le (t : Fin r) :
      partialTraceRight (V.steps t (qipBlock k X t)) ≤ (r : ℝ) • (1 : Matrix ν ν ℂ) :=
    hpsd_le_tr (posSemidef_partialTraceRight ((V.steps t).completelyPositive.posSemidef
      (hblk_psd t)))
      (by rw [trace_partialTraceRight, (V.steps t).map_trace]; exact hblk_tr_le t)
  have hinit_le : partialTraceRight V.initState ≤ (1 : ℝ) • (1 : Matrix ν ν ℂ) :=
    hpsd_le_tr (V.isDensityMatrix_init.partialTraceRight).posSemidef
      (by rw [trace_partialTraceRight, V.isDensityMatrix_init.trace_eq_one, Complex.one_re])
  have hreal_smul_one {c : ℝ} (hc : 0 ≤ c) : (c • (1 : Matrix ν ν ℂ)).PosSemidef := by
    have hEq : c • (1 : Matrix ν ν ℂ) = (c : ℂ) • (1 : Matrix ν ν ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hEq]
    exact PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr hc)
  have hdiff_bounds (t : Fin r) :
      let D : Matrix ν ν ℂ :=
        if h0 : t.val = 0 then partialTraceRight (qipBlock k X t) - partialTraceRight V.initState
        else partialTraceRight (qipBlock k X t) -
          partialTraceRight (V.steps ⟨t.val - 1, by omega⟩ (qipBlock k X ⟨t.val - 1, by omega⟩));
      (W • (1 : Matrix ν ν ℂ) - D).PosSemidef ∧ (W • (1 : Matrix ν ν ℂ) + D).PosSemidef := by
    intro D
    have hWr : (r : ℝ) ≤ W := by
      dsimp only [W]; linarith [abs_nonneg γ, Nat.cast_nonneg (α := ℝ) r]
    have hW1 : (1 : ℝ) ≤ W := by
      dsimp only [W]; linarith [abs_nonneg γ, Nat.cast_nonneg (α := ℝ) r]
    have hA_psd : (partialTraceRight (qipBlock k X t)).PosSemidef :=
      posSemidef_partialTraceRight (hblk_psd t)
    dsimp only [D]
    split_ifs with h0
    · have hB_psd : (partialTraceRight V.initState).PosSemidef :=
        (V.isDensityMatrix_init.partialTraceRight).posSemidef
      refine ⟨?_, ?_⟩
      · have h1 : (W • (1 : Matrix ν ν ℂ) - partialTraceRight (qipBlock k X t)).PosSemidef := by
          have hle : partialTraceRight (qipBlock k X t) ≤ W • (1 : Matrix ν ν ℂ) :=
            (hpt_le t).trans (by
              rw [Matrix.le_iff, ← sub_smul]
              exact hreal_smul_one (sub_nonneg.mpr hWr))
          exact Matrix.le_iff.mp hle
        have hEq : W • (1 : Matrix ν ν ℂ) -
            (partialTraceRight (qipBlock k X t) - partialTraceRight V.initState) =
            (W • (1 : Matrix ν ν ℂ) - partialTraceRight (qipBlock k X t)) +
            partialTraceRight V.initState := by abel
        rw [hEq]
        exact h1.add hB_psd
      · have h1 : (W • (1 : Matrix ν ν ℂ) - partialTraceRight V.initState).PosSemidef := by
          have hle : partialTraceRight V.initState ≤ W • (1 : Matrix ν ν ℂ) :=
            hinit_le.trans (by
              rw [Matrix.le_iff, ← sub_smul]
              exact hreal_smul_one (sub_nonneg.mpr hW1))
          exact Matrix.le_iff.mp hle
        have hEq : W • (1 : Matrix ν ν ℂ) +
            (partialTraceRight (qipBlock k X t) - partialTraceRight V.initState) =
            (W • (1 : Matrix ν ν ℂ) - partialTraceRight V.initState) +
            partialTraceRight (qipBlock k X t) := by abel
        rw [hEq]
        exact h1.add hA_psd
    · have hB_psd : (partialTraceRight (V.steps ⟨t.val - 1, by omega⟩
          (qipBlock k X ⟨t.val - 1, by omega⟩))).PosSemidef :=
        posSemidef_partialTraceRight ((V.steps _).completelyPositive.posSemidef (hblk_psd _))
      refine ⟨?_, ?_⟩
      · have h1 : (W • (1 : Matrix ν ν ℂ) - partialTraceRight (qipBlock k X t)).PosSemidef :=
          Matrix.le_iff.mp ((hpt_le t).trans (by
            rw [Matrix.le_iff, ← sub_smul]
            exact hreal_smul_one (sub_nonneg.mpr hWr)))
        have hEq : W • (1 : Matrix ν ν ℂ) -
            (partialTraceRight (qipBlock k X t) -
              partialTraceRight (V.steps ⟨t.val - 1, by omega⟩
                (qipBlock k X ⟨t.val - 1, by omega⟩))) =
            (W • (1 : Matrix ν ν ℂ) - partialTraceRight (qipBlock k X t)) +
            partialTraceRight (V.steps ⟨t.val - 1, by omega⟩
              (qipBlock k X ⟨t.val - 1, by omega⟩)) := by abel
        rw [hEq]
        exact h1.add hB_psd
      · have h1 : (W • (1 : Matrix ν ν ℂ) -
            partialTraceRight (V.steps ⟨t.val - 1, by omega⟩
              (qipBlock k X ⟨t.val - 1, by omega⟩))).PosSemidef :=
          Matrix.le_iff.mp ((hstep_le ⟨t.val - 1, by omega⟩).trans (by
            rw [Matrix.le_iff, ← sub_smul]
            exact hreal_smul_one (sub_nonneg.mpr hWr)))
        have hEq : W • (1 : Matrix ν ν ℂ) +
            (partialTraceRight (qipBlock k X t) -
              partialTraceRight (V.steps ⟨t.val - 1, by omega⟩
                (qipBlock k X ⟨t.val - 1, by omega⟩))) =
            (W • (1 : Matrix ν ν ℂ) -
              partialTraceRight (V.steps ⟨t.val - 1, by omega⟩
                (qipBlock k X ⟨t.val - 1, by omega⟩))) +
            partialTraceRight (qipBlock k X t) := by abel
        rw [hEq]
        exact h1.add hA_psd
  let last : Fin r := ⟨r - 1, Nat.sub_lt hhr Nat.one_pos⟩
  have hacc_nn : 0 ≤ (V.finalAcceptOp hk * qipBlock k X last).trace.re :=
    (Complex.nonneg_iff.mp ((V.finalAcceptOp_posSemidef hk).trace_mul_nonneg (hblk_psd last))).1
  have hacc_le : (V.finalAcceptOp hk * qipBlock k X last).trace.re ≤ (r : ℝ) := by
    rw [trace_mul_comm]
    have h := re_trace_mul_le_of_le_smul_one (hblk_psd last)
      (show V.finalAcceptOp hk ≤ (1 : ℝ) • 1 by rw [one_smul]; exact V.finalAcceptOp_le_one hk)
    linarith [hblk_tr_le last]
  have hacc_im : ((V.finalAcceptOp hk * qipBlock k X last).trace.re : ℂ) =
      (V.finalAcceptOp hk * qipBlock k X last).trace := by
    have hnn := (V.finalAcceptOp_posSemidef hk).trace_mul_nonneg (hblk_psd last)
    exact Complex.ext rfl (by simp only [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp hnn).2)
  have hγ_abs : -|γ| ≤ γ ∧ γ ≤ |γ| := ⟨neg_abs_le γ, le_abs_self γ⟩
  let Dmat : Fin r → Matrix ν ν ℂ := fun t =>
    if h0 : t.val = 0 then partialTraceRight (qipBlock k X t) - partialTraceRight V.initState
    else partialTraceRight (qipBlock k X t) -
      partialTraceRight (V.steps ⟨t.val - 1, by omega⟩ (qipBlock k X ⟨t.val - 1, by omega⟩))
  constructor
  · rw [Matrix.le_iff]
    have hEq : (V.qipConstraintMap hk X - V.qipConstraintTarget γ) - -(W • 1) =
        Matrix.fromBlocks
          (Matrix.of fun p q : Fin r × Bool × ν =>
            if p.1 = q.1 ∧ p.2.1 = q.2.1 then
              (if p.2.1 then W • (1 : Matrix ν ν ℂ) - Dmat p.1
                else W • (1 : Matrix ν ν ℂ) + Dmat p.1) p.2.2 q.2.2
            else 0)
          0 0
          (Matrix.of fun _ _ : Unit =>
            ((W + γ - (V.finalAcceptOp hk * qipBlock k X last).trace.re : ℝ) : ℂ)) := by
      ext a b
      rcases a with ⟨t₁, b₁, v₁⟩ | ⟨⟩ <;> rcases b with ⟨t₂, b₂, v₂⟩ | ⟨⟩
      · simp only [qipConstraintMap, qipConstraintTarget, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Sum.inl.injEq, Prod.mk.injEq, Dmat]
        by_cases h : t₁ = t₂ ∧ b₁ = b₂
        · rcases h with ⟨rfl, rfl⟩
          simp only [and_self, ite_true, true_and]
          by_cases h0 : t₁.val = 0
          · simp only [ite_eq_left h0, dite_eq_left h0]
            cases b₁ <;>
              simp only [ite_true, Bool.false_eq_true, ite_false, Matrix.add_apply,
                Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring
          · simp only [ite_eq_right h0, dite_eq_right h0]
            cases b₁ <;>
              simp only [ite_true, Bool.false_eq_true, ite_false, Matrix.add_apply,
                Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring
        · have hne : ¬(t₁ = t₂ ∧ b₁ = b₂ ∧ v₁ = v₂) := fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩
          simp [h, hne]
      · simp [qipConstraintMap, qipConstraintTarget]
      · simp [qipConstraintMap, qipConstraintTarget]
      · simp only [qipConstraintMap, qipConstraintTarget, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Complex.real_smul, mul_one,
          Complex.ofReal_sub, Complex.ofReal_add]
        change -(V.finalAcceptOp hk * qipBlock k X last).trace - -(γ : ℂ) - -(W : ℂ) =
          (W : ℂ) + (γ : ℂ) - ((V.finalAcceptOp hk * qipBlock k X last).trace.re : ℂ)
        rw [hacc_im]
        ring
    rw [hEq]
    refine fromBlocks_qip_posSemidef
      (fun t b => if b then W • (1 : Matrix ν ν ℂ) - Dmat t else W • (1 : Matrix ν ν ℂ) + Dmat t)
      (fun t b => by cases b with
        | false => exact (hdiff_bounds t).2
        | true => exact (hdiff_bounds t).1)
      (by dsimp only [W]; linarith)
  · rw [Matrix.le_iff]
    have hEq : W • 1 - (V.qipConstraintMap hk X - V.qipConstraintTarget γ) =
        Matrix.fromBlocks
          (Matrix.of fun p q : Fin r × Bool × ν =>
            if p.1 = q.1 ∧ p.2.1 = q.2.1 then
              (if p.2.1 then W • (1 : Matrix ν ν ℂ) + Dmat p.1
                else W • (1 : Matrix ν ν ℂ) - Dmat p.1) p.2.2 q.2.2
            else 0)
          0 0
          (Matrix.of fun _ _ : Unit =>
            ((W - γ + (V.finalAcceptOp hk * qipBlock k X last).trace.re : ℝ) : ℂ)) := by
      ext a b
      rcases a with ⟨t₁, b₁, v₁⟩ | ⟨⟩ <;> rcases b with ⟨t₂, b₂, v₂⟩ | ⟨⟩
      · simp only [qipConstraintMap, qipConstraintTarget, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.of_apply, Sum.inl.injEq, Prod.mk.injEq, Dmat]
        by_cases h : t₁ = t₂ ∧ b₁ = b₂
        · rcases h with ⟨rfl, rfl⟩
          simp only [and_self, ite_true, true_and]
          by_cases h0 : t₁.val = 0
          · simp only [ite_eq_left h0, dite_eq_left h0]
            cases b₁ with
            | false =>
              simp only [Bool.false_eq_true, ite_false, Matrix.sub_apply, Matrix.smul_apply,
                Matrix.one_apply]
            | true =>
              simp only [ite_true, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
                Matrix.one_apply]
              ring
          · simp only [ite_eq_right h0, dite_eq_right h0]
            cases b₁ <;>
              simp only [ite_true, Bool.false_eq_true, ite_false, Matrix.add_apply,
                Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring
        · have hne : ¬(t₁ = t₂ ∧ b₁ = b₂ ∧ v₁ = v₂) := fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩
          simp [h, hne]
      · simp [qipConstraintMap, qipConstraintTarget]
      · simp [qipConstraintMap, qipConstraintTarget]
      · simp only [qipConstraintMap, qipConstraintTarget, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Complex.real_smul, mul_one, Complex.ofReal_sub, Complex.ofReal_add]
        change (W : ℂ) - (-(V.finalAcceptOp hk * qipBlock k X last).trace - -(γ : ℂ)) =
          (W : ℂ) - (γ : ℂ) + ((V.finalAcceptOp hk * qipBlock k X last).trace.re : ℂ)
        rw [hacc_im]
        ring
    rw [hEq]
    refine fromBlocks_qip_posSemidef
      (fun t b => if b then W • (1 : Matrix ν ν ℂ) + Dmat t else W • (1 : Matrix ν ν ℂ) - Dmat t)
      (fun t b => by cases b with
        | false => exact (hdiff_bounds t).1
        | true => exact (hdiff_bounds t).2)
      (by dsimp only [W]; linarith)

/-- **MMW parallel SDP solver applied to `QIP(k)`**: for any `k`-message verifier `V` (`k ≥ 1`),
threshold `γ : ℝ`, and tolerance `ε > 0`, running `mmwSDPSolve_eps` on
`(qipConstraintMap V hk, qipConstraintTarget V γ)` yields an explicit dichotomy:
- either a dual infeasibility certificate proving that EVERY finite-memory quantum prover has
  strictly `V.acceptProb P < γ`,
- or an explicit `ε`-feasible QIP trajectory `ρ` whose marginal constraints hold within `±ε • 1`
  and whose acceptance objective satisfies `γ - ε ≤ V.qipPrimalObj hk ρ`. -/
theorem qip_mmw_sdp_solver [Nonempty ν] [Nonempty μ]
    (V : QIPVerifier k ν μ) (hk : 1 ≤ k) (γ ε : ℝ) (hε : 0 < ε) :
    (∀ (m : ℕ) (P : QIPProver k μ (Fin m)), V.acceptProb P < γ) ∨
      (∃ ρ : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ,
        (∀ t, (ρ t).PosSemidef) ∧
        (∀ h0 : 0 < (k + 1) / 2,
          -(ε • 1) ≤ partialTraceRight (ρ ⟨0, h0⟩) - partialTraceRight V.initState ∧
          partialTraceRight (ρ ⟨0, h0⟩) - partialTraceRight V.initState ≤ ε • 1) ∧
        (∀ (t : ℕ) (ht : t + 1 < (k + 1) / 2),
          -(ε • 1) ≤ partialTraceRight (ρ ⟨t + 1, ht⟩) -
            partialTraceRight (V.steps ⟨t, Nat.lt_of_succ_lt ht⟩
              (ρ ⟨t, Nat.lt_of_succ_lt ht⟩)) ∧
          partialTraceRight (ρ ⟨t + 1, ht⟩) -
            partialTraceRight (V.steps ⟨t, Nat.lt_of_succ_lt ht⟩
              (ρ ⟨t, Nat.lt_of_succ_lt ht⟩)) ≤ ε • 1) ∧
        γ - ε ≤ V.qipPrimalObj hk ρ) := by
  have hr : 0 < (k + 1) / 2 := by omega
  have : Nonempty (Fin ((k + 1) / 2) × (ν × μ)) :=
    ⟨(⟨0, hr⟩, Classical.choice inferInstance, Classical.choice inferInstance)⟩
  let W : ℝ := 2 * (((k + 1) / 2 : ℕ) : ℝ) + |γ| + 1
  have hWpos : 0 < W := by
    dsimp only [W]
    linarith [abs_nonneg γ, Nat.cast_nonneg (α := ℝ) ((k + 1) / 2)]
  have hdic := mmwSDPSolve_eps (V.isHermiticityPreserving_qipConstraintMap hk)
    (V.isHermitian_qipConstraintTarget γ) hWpos hε
    (fun X hX => V.qipConstraintMap_width_bound hk γ hX)
  rcases hdic with ⟨Y, hY, hcert⟩ | ⟨havg, hfeas⟩
  · left
    intro m P
    by_contra hge
    push Not at hge
    obtain ⟨hρ, hobj⟩ := V.isQIPPrimalFeasible_of_prover hk P
    obtain ⟨hpack_dm, hpack_le⟩ :=
      V.qipConstraintMap_le_of_isQIPPrimalFeasible hk hρ (hobj.symm ▸ hge)
    exact not_feasible_of_dual_certificate hY hcert _ hpack_dm hpack_le
  · right
    set X := mmwSDPAvgPrimal (V.qipConstraintMap hk) (V.qipConstraintTarget γ) (ε / W ^ 2)
      (Nat.ceil (2 * W ^ 2 * (Real.log (Fintype.card
        ((Fin ((k + 1) / 2) × Bool × ν) ⊕ Unit)) + 1) / ε ^ 2))
    let ρ : Fin ((k + 1) / 2) → Matrix (ν × μ) (ν × μ) ℂ := qipBlock k X
    have hpsd : (V.qipConstraintTarget γ + ε • 1 - V.qipConstraintMap hk X).PosSemidef :=
      Matrix.le_iff.mp hfeas
    have hblock_psd (t : Fin ((k + 1) / 2)) (b : Bool) :
        ((V.qipConstraintTarget γ + ε • 1 - V.qipConstraintMap hk X).submatrix
          (fun v : ν => Sum.inl (t, b, v)) (fun v : ν => Sum.inl (t, b, v))).PosSemidef :=
      hpsd.submatrix _
    refine ⟨ρ, fun t => ?_, fun h0 => ?_, fun t ht => ?_, ?_⟩
    · have hnn : (0 : ℂ) ≤ (((k + 1) / 2 : ℕ) : ℂ) :=
        RCLike.ofReal_nonneg.mpr (Nat.cast_nonneg _)
      exact (havg.posSemidef.submatrix _).smul hnn
    · constructor
      · rw [Matrix.le_iff]
        have h := hblock_psd ⟨0, h0⟩ true
        have hEq : (V.qipConstraintTarget γ + ε • 1 - V.qipConstraintMap hk X).submatrix
            (fun v : ν => Sum.inl (⟨0, h0⟩, true, v))
            (fun v : ν => Sum.inl (⟨0, h0⟩, true, v)) =
            (partialTraceRight (ρ ⟨0, h0⟩) - partialTraceRight V.initState) - -(ε • 1) := by
          ext v₁ v₂
          simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
            Matrix.smul_apply, Matrix.one_apply, qipConstraintTarget, qipConstraintMap,
            LinearMap.coe_mk, AddHom.coe_mk, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
            and_self, ite_true, dite_true, Sum.inl.injEq, Prod.mk.injEq, true_and,
            Matrix.neg_apply, ρ]
          ring
        rwa [hEq] at h
      · rw [Matrix.le_iff]
        have h := hblock_psd ⟨0, h0⟩ false
        have hEq : (V.qipConstraintTarget γ + ε • 1 - V.qipConstraintMap hk X).submatrix
            (fun v : ν => Sum.inl (⟨0, h0⟩, false, v))
            (fun v : ν => Sum.inl (⟨0, h0⟩, false, v)) =
            ε • 1 - (partialTraceRight (ρ ⟨0, h0⟩) - partialTraceRight V.initState) := by
          ext v₁ v₂
          simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
            Matrix.smul_apply, Matrix.one_apply, qipConstraintTarget, qipConstraintMap,
            LinearMap.coe_mk, AddHom.coe_mk, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
            and_self, ite_true, dite_true, Sum.inl.injEq, Prod.mk.injEq, true_and,
            Bool.false_eq_true, ite_false, ρ]
          ring
        rwa [hEq] at h
    · constructor
      · rw [Matrix.le_iff]
        have h := hblock_psd ⟨t + 1, ht⟩ true
        have hEq : (V.qipConstraintTarget γ + ε • 1 - V.qipConstraintMap hk X).submatrix
            (fun v : ν => Sum.inl (⟨t + 1, ht⟩, true, v))
            (fun v : ν => Sum.inl (⟨t + 1, ht⟩, true, v)) =
            (partialTraceRight (ρ ⟨t + 1, ht⟩) -
              partialTraceRight (V.steps ⟨t, Nat.lt_of_succ_lt ht⟩
                (ρ ⟨t, Nat.lt_of_succ_lt ht⟩))) - -(ε • 1) := by
          ext v₁ v₂
          simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
            Matrix.smul_apply, Matrix.one_apply, qipConstraintTarget, qipConstraintMap,
            LinearMap.coe_mk, AddHom.coe_mk, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
            and_self, ite_true, Sum.inl.injEq, Prod.mk.injEq, true_and,
            ite_eq_right (Nat.succ_ne_zero t), dite_eq_right (Nat.succ_ne_zero t),
            Nat.add_sub_cancel, Matrix.neg_apply, ρ]
          ring
        rwa [hEq] at h
      · rw [Matrix.le_iff]
        have h := hblock_psd ⟨t + 1, ht⟩ false
        have hEq : (V.qipConstraintTarget γ + ε • 1 - V.qipConstraintMap hk X).submatrix
            (fun v : ν => Sum.inl (⟨t + 1, ht⟩, false, v))
            (fun v : ν => Sum.inl (⟨t + 1, ht⟩, false, v)) =
            ε • 1 - (partialTraceRight (ρ ⟨t + 1, ht⟩) -
              partialTraceRight (V.steps ⟨t, Nat.lt_of_succ_lt ht⟩
                (ρ ⟨t, Nat.lt_of_succ_lt ht⟩))) := by
          ext v₁ v₂
          simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
            Matrix.smul_apply, Matrix.one_apply, qipConstraintTarget, qipConstraintMap,
            LinearMap.coe_mk, AddHom.coe_mk, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
            and_self, ite_true, Sum.inl.injEq, Prod.mk.injEq, true_and,
            ite_eq_right (Nat.succ_ne_zero t), dite_eq_right (Nat.succ_ne_zero t),
            Nat.add_sub_cancel, Bool.false_eq_true, ite_false, ρ]
          ring
        rwa [hEq] at h
    · have hsc := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := Sum.inr ()))).1
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        qipConstraintTarget, qipConstraintMap, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Complex.sub_re, Complex.add_re,
        Complex.neg_re, Complex.real_smul, mul_one, Complex.ofReal_re] at hsc
      unfold qipPrimalObj
      linarith

end MMWReduction

end QIPVerifier

end QIPModel

/-! ### Concrete non-vacuity examples on qubits -/

section Examples

private theorem posSemidef_single_one {α : Type*} [DecidableEq α] (p : α) :
    (Matrix.single p p (1 : ℂ)).PosSemidef := by
  have hEq : Matrix.single p p (1 : ℂ) = pureState (ket p) := by
    ext a b
    by_cases ha : p = a <;> by_cases hb : p = b <;>
      simp [Matrix.single_apply, pureState_apply, ket_apply, ha, hb, eq_comm]
  rw [hEq]
  exact posSemidef_pureState (ket p)

/-- The single-qubit Pauli-X gate `!![0, 1; 1, 0]`. -/
@[expose] def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

theorem pauliX_mem_unitaryGroup : pauliX ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Pauli-X unitary quantum channel on a single qubit. -/
@[expose] noncomputable def pauliXChannel : QuantumChannel (Fin 2) (Fin 2) :=
  QuantumChannel.ofUnitary pauliX pauliX_mem_unitaryGroup

/-- **Non-vacuity for `diamondNorm`**: the Pauli-X channel and the identity channel have diamond
distance exactly `2` (perfectly distinguishable). -/
theorem diamondNorm_pauliX_sub_id :
    diamondNorm (pauliXChannel.toLinearMap - (QuantumChannel.id (Fin 2)).toLinearMap) = 2 := by
  refine le_antisymm (diamondNorm_sub_le_two pauliXChannel (QuantumChannel.id (Fin 2))) ?_
  let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pureState (ket ((0 : Fin 2), (0 : Fin 2)))
  have hρ : IsDensityMatrix ρ := isDensityMatrix_pureState (norm_ket _)
  have hle := traceNorm_tensorId_le_diamondNorm_of_le_one
    (pauliXChannel.toLinearMap - (QuantumChannel.id (Fin 2)).toLinearMap) hρ.traceNorm_eq_one.le
  let Δ := tensorId (pauliXChannel.toLinearMap - (QuantumChannel.id (Fin 2)).toLinearMap) (Fin 2) ρ
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    diagonal fun p => if p = (1, 0) then (1 : ℂ) else -1
  have hU : U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.mul_apply, U, diagonal_apply, Matrix.one_apply_eq]
      rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
      by_cases h : a = (1, 0) <;> simp [h]
    · simp only [Matrix.mul_apply, U, diagonal_apply, Matrix.one_apply_ne hab]
      exact Finset.sum_eq_zero fun x _ => by
        by_cases hx : a = x
        · subst hx; simp [Ne.symm hab]
        · simp [hx]
  have hlow := re_trace_conjTranspose_mul_le_traceNorm Δ U hU
  have hΔval : (Uᴴ * Δ).trace.re = 2 := by
    have hΔeq (p q : Fin 2 × Fin 2) :
        Δ p q = (if p = (1, 0) ∧ q = (1, 0) then 1 else 0) -
          (if p = (0, 0) ∧ q = (0, 0) then 1 else 0) := by
      rcases p with ⟨i₁, a₁⟩
      rcases q with ⟨i₂, a₂⟩
      dsimp only [Δ]
      rw [tensorId_sub, Matrix.sub_apply, tensorId_apply, tensorId_apply]
      change pauliXChannel (Matrix.of fun x y => ρ (x, a₁) (y, a₂)) i₁ i₂ -
        QuantumChannel.id (Fin 2) (Matrix.of fun x y => ρ (x, a₁) (y, a₂)) i₁ i₂ = _
      rw [pauliXChannel, QuantumChannel.ofUnitary_apply, QuantumChannel.id_apply]
      fin_cases i₁ <;> fin_cases a₁ <;> fin_cases i₂ <;> fin_cases a₂ <;>
        simp [pauliX, ρ, pureState_apply, ket_apply, Matrix.mul_apply, Matrix.of_apply,
          Matrix.vecHead, Matrix.vecTail]
    rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
    simp only [diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, U,
      diagonal_apply, hΔeq, Fin.sum_univ_two]
    norm_num
  linarith

/-- A **2-message entangled `QIP(2)` verifier** that prepares the maximally entangled Bell state
`|Φ⁺⟩` on `Fin 2 × Fin 2`, sends the second qubit to the prover, receives it back, and accepts iff
a computational-basis measurement finds `(0, 0)`. -/
noncomputable def bellZeroZeroVerifier : QIPVerifier 2 (Fin 2) (Fin 2) where
  initState := pureState (maxEntangled (Fin 2))
  isDensityMatrix_init := isDensityMatrix_pureState norm_maxEntangled
  init_product_of_odd := fun h => absurd h (by decide)
  steps := fun _ => QuantumChannel.id (Fin 2 × Fin 2)
  acceptPOVM :=
    { effect := fun b =>
        if b then Matrix.single ((0 : Fin 2), (0 : Fin 2)) (0, 0) 1
        else 1 - Matrix.single ((0 : Fin 2), (0 : Fin 2)) (0, 0) 1
      posSemidef := fun b => by
        cases b
        · simp only [Bool.false_eq_true, ite_false]
          have hEq : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
              Matrix.single ((0 : Fin 2), (0 : Fin 2)) (0, 0) 1 =
              Matrix.single ((0 : Fin 2), (1 : Fin 2)) (0, 1) 1 +
              Matrix.single ((1 : Fin 2), (0 : Fin 2)) (1, 0) 1 +
              Matrix.single ((1 : Fin 2), (1 : Fin 2)) (1, 1) 1 := by
            ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
            fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp
          rw [hEq]
          exact ((posSemidef_single_one _).add (posSemidef_single_one _)).add
            (posSemidef_single_one _)
        · simp only [ite_true]
          exact posSemidef_single_one _
      sum_effect := by
        rw [Fintype.sum_bool]
        simp }

/-- **Non-trivial `QIP(2)` soundness and completeness**: `bellZeroZeroVerifier` has maximum
acceptance probability **exactly `1 / 2`**, achieved by the identity prover and bounded above for
all arbitrary finite-memory quantum provers via the `QIP` SDP dual certificate `Y = |0⟩⟨0|`. -/
theorem maxAcceptProb_bellZeroZeroVerifier :
    bellZeroZeroVerifier.maxAcceptProb = 1 / 2 := by
  let Y : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => Matrix.single (0 : Fin 2) 0 1
  have hYfeas : bellZeroZeroVerifier.IsQIPDualFeasible (by decide) Y := by
    refine ⟨fun _ => by simp [Y, Matrix.IsHermitian, conjTranspose_single],
      fun t ht => absurd ht (by omega), ?_⟩
    rw [Matrix.le_iff]
    have hacc : bellZeroZeroVerifier.finalAcceptOp (by decide) =
        Matrix.single ((0 : Fin 2), (0 : Fin 2)) (0, 0) 1 := by
      ext p q
      simp only [QIPVerifier.finalAcceptOp, bellZeroZeroVerifier, QuantumChannel.id,
        adjointMap_apply, LinearMap.id_apply, ite_true]
      rw [trace_mul_comm, trace_single_mul, one_smul]
    rw [hacc]
    have hEq : Y ⟨0, by omega⟩ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Matrix.single ((0 : Fin 2), (0 : Fin 2)) (0, 0) 1 =
        Matrix.single ((0 : Fin 2), (1 : Fin 2)) (0, 1) 1 := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        simp [Y, kroneckerMap_apply]
    rw [hEq]
    exact posSemidef_single_one _
  have hYobj : bellZeroZeroVerifier.qipDualObj (by decide) Y = 1 / 2 := by
    rw [QIPVerifier.qipDualObj]
    change (Matrix.single (0 : Fin 2) 0 (1 : ℂ) *
      partialTraceRight (pureState (maxEntangled (Fin 2)))).trace.re = 1 / 2
    rw [partialTraceRight_pureState_maxEntangled, Matrix.mul_smul, Matrix.mul_one, trace_smul,
      trace_single_one]
    simp only [ite_true, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_one]
    norm_num
  have hupper : bellZeroZeroVerifier.maxAcceptProb ≤ 1 / 2 :=
    hYobj ▸ bellZeroZeroVerifier.maxAcceptProb_le_qipDualObj (by decide) hYfeas
  let P_id : QIPProver 2 (Fin 2) Unit :=
    { initMemory := 1
      isDensityMatrix_init := ⟨PosSemidef.one, by simp [Matrix.trace]⟩
      steps := fun _ => QuantumChannel.id (Fin 2 × Unit) }
  have hlower : bellZeroZeroVerifier.acceptProb P_id = 1 / 2 := by
    have hfinal : bellZeroZeroVerifier.finalVerifierState P_id =
        pureState (maxEntangled (Fin 2)) := by
      ext p q
      simp only [QIPVerifier.finalVerifierState, QIPVerifier.jointStateAfterVerifier,
        bellZeroZeroVerifier, P_id, liftProverChannel, QuantumChannel.comp_apply,
        QuantumChannel.id_apply, reindexChannel_apply, partialTraceRight_apply,
        QuantumChannel.tensorId_toLinearMap, QuantumChannel.idTensor_toLinearMap, tensorId_apply,
        idTensor_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
        Finset.univ_unique, Finset.sum_singleton, kroneckerMap_apply, Matrix.one_apply_eq,
        mul_one, Matrix.of_apply, dite_eq_left (by decide : 0 < 1)]
      rfl
    rw [QIPVerifier.acceptProb, hfinal, POVM.densityProb]
    change (Matrix.single ((0 : Fin 2), (0 : Fin 2)) (0, 0) (1 : ℂ) *
      pureState (maxEntangled (Fin 2))).trace.re = 1 / 2
    rw [trace_single_mul, one_smul, pureState_apply, maxEntangled_apply_self]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact le_antisymm hupper (hlower ▸ bellZeroZeroVerifier.acceptProb_le_maxAcceptProb P_id)

/-- A concrete **3-message `QIP(3)` verifier** on single qubits: the verifier starts in `|0⟩⟨0|`
on both registers, receives message 1, applies the identity, receives message 2, and accepts iff
the second qubit (message 2) is measured in state `|1⟩`. -/
noncomputable def threeMessageQubitVerifier : QIPVerifier 3 (Fin 2) (Fin 2) where
  initState := pureState (ket (0 : Fin 2)) ⊗ₖ pureState (ket (0 : Fin 2))
  isDensityMatrix_init :=
    (isDensityMatrix_pureState (norm_ket _)).kronecker (isDensityMatrix_pureState (norm_ket _))
  init_product_of_odd := fun _ =>
    ⟨pureState (ket 0), pureState (ket 0), isDensityMatrix_pureState (norm_ket _),
      isDensityMatrix_pureState (norm_ket _), rfl⟩
  steps := fun _ => QuantumChannel.id (Fin 2 × Fin 2)
  acceptPOVM :=
    { effect := fun b =>
        if b then (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Matrix.single (1 : Fin 2) 1 1
        else (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Matrix.single (0 : Fin 2) 0 1
      posSemidef := fun b => by
        cases b
        · exact PosSemidef.one.kronecker (posSemidef_single_one 0)
        · exact PosSemidef.one.kronecker (posSemidef_single_one 1)
      sum_effect := by
        rw [Fintype.sum_bool]
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
          simp [kroneckerMap_apply] }

/-- **Non-vacuity for `QIP(3)`**: `threeMessageQubitVerifier` has maximum acceptance probability
equal to `1`, achieved by a 3-message prover that sends `|1⟩` in its final message. -/
theorem maxAcceptProb_threeMessageQubitVerifier :
    threeMessageQubitVerifier.maxAcceptProb = 1 := by
  let P : QIPProver 3 (Fin 2) Unit :=
    { initMemory := 1
      isDensityMatrix_init := ⟨PosSemidef.one, by simp [Matrix.trace]⟩
      steps := fun _ =>
        QuantumChannel.const (Fin 2 × Unit)
          (pureState (ket (1 : Fin 2)) ⊗ₖ (1 : Matrix Unit Unit ℂ))
          ((isDensityMatrix_pureState (norm_ket _)).kronecker
            ⟨PosSemidef.one, by simp [Matrix.trace]⟩) }
  have hupper : threeMessageQubitVerifier.maxAcceptProb ≤ 1 :=
    (threeMessageQubitVerifier.maxAcceptProb_le_iff).mpr fun _ Q =>
      threeMessageQubitVerifier.acceptProb_le_one Q
  have hlower : threeMessageQubitVerifier.acceptProb P = 1 := by
    have hfinal : threeMessageQubitVerifier.finalVerifierState P =
        pureState (ket (0 : Fin 2)) ⊗ₖ pureState (ket (1 : Fin 2)) := by
      have h1 : threeMessageQubitVerifier.jointStateAfterVerifier P 1 =
          (pureState (ket (0 : Fin 2)) ⊗ₖ pureState (ket (1 : Fin 2))) ⊗ₖ
            (1 : Matrix Unit Unit ℂ) := by
        ext ⟨⟨v₁, m₁⟩, ⟨⟩⟩ ⟨⟨v₂, m₂⟩, ⟨⟩⟩
        simp only [QIPVerifier.jointStateAfterVerifier, threeMessageQubitVerifier, P,
          dite_eq_left (by decide : 0 < 2), liftProverChannel, QuantumChannel.comp_apply,
          QuantumChannel.id_apply, reindexChannel_apply, QuantumChannel.tensorId_toLinearMap,
          QuantumChannel.idTensor_toLinearMap, tensorId_apply, idTensor_apply,
          QuantumChannel.const_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.prodAssoc_symm_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
          Matrix.one_apply_eq, mul_one, Matrix.trace, diag_apply, Matrix.of_apply,
          Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
        fin_cases v₁ <;> fin_cases m₁ <;> fin_cases v₂ <;> fin_cases m₂ <;>
          simp [pureState_apply, ket_apply]
      have h2 : threeMessageQubitVerifier.jointStateAfterVerifier P 2 =
          (pureState (ket (0 : Fin 2)) ⊗ₖ pureState (ket (1 : Fin 2))) ⊗ₖ
            (1 : Matrix Unit Unit ℂ) := by
        rw [QIPVerifier.jointStateAfterVerifier, dite_eq_left (by decide : 1 < 2), h1]
        ext ⟨⟨v₁, m₁⟩, ⟨⟩⟩ ⟨⟨v₂, m₂⟩, ⟨⟩⟩
        simp only [threeMessageQubitVerifier, P, liftProverChannel, QuantumChannel.comp_apply,
          QuantumChannel.id_apply, reindexChannel_apply, QuantumChannel.tensorId_toLinearMap,
          QuantumChannel.idTensor_toLinearMap, tensorId_apply, idTensor_apply,
          QuantumChannel.const_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.prodAssoc_symm_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
          Matrix.one_apply_eq, mul_one, Matrix.trace, diag_apply, Matrix.of_apply,
          Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
        fin_cases v₁ <;> fin_cases m₁ <;> fin_cases v₂ <;> fin_cases m₂ <;>
          simp [pureState_apply, ket_apply]
      rw [QIPVerifier.finalVerifierState]
      change partialTraceRight (threeMessageQubitVerifier.jointStateAfterVerifier P 2) = _
      rw [h2, partialTraceRight_kronecker]
      simp [Matrix.trace]
    rw [QIPVerifier.acceptProb, hfinal, POVM.densityProb]
    change (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Matrix.single (1 : Fin 2) 1 1) *
      (pureState (ket (0 : Fin 2)) ⊗ₖ pureState (ket (1 : Fin 2)))).trace.re = 1
    rw [← mul_kronecker_mul, Matrix.one_mul, ← trace_partialTraceLeft, partialTraceLeft_kronecker,
      (isDensityMatrix_pureState (norm_ket (0 : Fin 2))).trace_eq_one, one_smul, trace_single_mul,
      one_smul, pureState_apply, ket_apply]
    simp
  exact le_antisymm hupper (hlower ▸ threeMessageQubitVerifier.acceptProb_le_maxAcceptProb P)

end Examples

end Cslib.Quantum
