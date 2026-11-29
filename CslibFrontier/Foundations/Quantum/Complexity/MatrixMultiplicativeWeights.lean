/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Complexity.Channels
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Normalize
public import CslibFrontier.Foundations.Quantum.DensityMatrix.QuantumPinsker
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix Multiplicative Weights and parallel SDP feasibility

This module formalizes the finite-dimensional matrix exponential, the log-partition potential,
Gibbs density states, and the **Matrix Multiplicative Weights (`MMW`)** online learning algorithm,
together with its application to solving semidefinite programming (`SDP`) feasibility problems.

The smoothness of the log-partition potential `Φ(S) = log Tr(exp S)` is established directly from
Quantum Pinsker's inequality (`Cslib.Quantum.traceNorm_sub_sq_div_two_le_relativeEntropy`) and
matrix Hölder duality (`Cslib.Quantum.re_trace_mul_le_mul_traceNorm`), yielding the sharp
variance constant `(b - a)^2 / 8` for Hermitian updates bounded in `[a • 1, b • 1]` for all
learning rates `η > 0`.

## Main definitions

* `Cslib.Quantum.matrixExp`: the Hermitian matrix exponential `cfc Real.exp S`.
* `Cslib.Quantum.logPartition`: the log-partition potential `Real.log (matrixExp S).trace.re`.
* `Cslib.Quantum.gibbsState`: the Gibbs density state `normalizeDensity (matrixExp S)`.
* `Cslib.Quantum.mmwCumulativeLoss`, `Cslib.Quantum.mmwState`: cumulative exponent and density
  matrix iterate of Matrix Multiplicative Weights.
* `Cslib.Quantum.sdpMinOracle`: concrete minimum-eigenvector oracle for a Hermiticity-preserving
  superoperator.
* `Cslib.Quantum.mmwSDPCumul`, `Cslib.Quantum.mmwSDPDual`, `Cslib.Quantum.mmwSDPPrimal`,
  `Cslib.Quantum.mmwSDPAvgPrimal`: the primal-dual MMW SDP solver iterates.

## Main results

* `Cslib.Quantum.isDensityMatrix_gibbsState`: the Gibbs state of any Hermitian matrix is a
  strictly positive definite density matrix.
* `Cslib.Quantum.cfc_log_gibbsState`: `log (gibbsState S) = S - logPartition S • 1`.
* `Cslib.Quantum.re_trace_mul_le_logPartition`: Gibbs variational bound `Tr(U S) ≤ logPartition S`.
* `Cslib.Quantum.logPartition_add_le_of_Icc`: smoothness of `logPartition` on `[a • 1, b • 1]`.
* `Cslib.Quantum.mmw_regret_le`: general-width MMW regret bound
  `∑ t, Tr(ρ_t M_t) ≤ ∑ t, Tr(U M_t) + (η W^2 / 2) T + log |ι| / η`.
* `Cslib.Quantum.mmw_regret_le_zero_one`: sharpened `[0, 1]` MMW regret bound with constant `η / 8`.
* `Cslib.Quantum.mmw_regret_le_sqrt`: tuned `W √(2 T log |ι|)` regret bound.
* `Cslib.Quantum.mmw_gain_regret_le`: gain-maximization form of MMW regret.
* `Cslib.Quantum.mmwSDPSolve_dichotomy` and `Cslib.Quantum.mmwSDPSolve_eps`: completeness,
  soundness, and approximate strong duality (matrix Farkas dichotomy) for the MMW SDP solver.
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped ComplexOrder MatrixOrder

/-! ### Matrix exponential, log-partition function, and Gibbs state -/

section MatrixExp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **matrix exponential** `exp S` of a Hermitian matrix via continuous functional calculus. -/
@[expose] noncomputable def matrixExp (S : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.exp S

/-- The **log-partition potential** `Φ(S) = log Tr(exp S)`. -/
@[expose] noncomputable def logPartition (S : Matrix ι ι ℂ) : ℝ :=
  Real.log (matrixExp S).trace.re

/-- The **Gibbs density state** `exp(S) / Tr(exp S)`. -/
@[expose] noncomputable def gibbsState (S : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  normalizeDensity (matrixExp S)

/-- The matrix exponential of a Hermitian matrix is positive definite. -/
theorem matrixExp_posDef {S : Matrix ι ι ℂ} (hS : S.IsHermitian) :
    (matrixExp S).PosDef := by
  let U : Matrix ι ι ℂ := (hS.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ Real.exp ∘ hS.eigenvalues)
  have hEq : matrixExp S = U * D * Uᴴ := by
    have hc : cfc Real.exp S = Unitary.conjStarAlgAut ℂ _ hS.eigenvectorUnitary D :=
      hS.cfc_eq Real.exp
    simpa only [matrixExp, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, U, D] using hc
  have hD : D.PosDef :=
    posDef_diagonal_iff.mpr fun i => RCLike.ofReal_pos.mpr (Real.exp_pos _)
  have hU : IsUnit U := by
    refine ⟨⟨U, Uᴴ, Unitary.coe_mul_star_self hS.eigenvectorUnitary,
      Unitary.coe_star_mul_self hS.eigenvectorUnitary⟩, rfl⟩
  rw [hEq, ← star_eq_conjTranspose]
  exact (IsUnit.posDef_star_right_conjugate_iff hU).mpr hD

/-- The matrix exponential of a Hermitian matrix is positive semidefinite. -/
theorem matrixExp_posSemidef {S : Matrix ι ι ℂ} (hS : S.IsHermitian) :
    (matrixExp S).PosSemidef :=
  (matrixExp_posDef hS).posSemidef

/-- The real trace of `exp S` is the sum of exponentials of the eigenvalues of `S`. -/
theorem matrixExp_trace_re {S : Matrix ι ι ℂ} (hS : S.IsHermitian) :
    (matrixExp S).trace.re = ∑ i, Real.exp (hS.eigenvalues i) := by
  let U := hS.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal fun i => ((Real.exp (hS.eigenvalues i) : ℝ) : ℂ)
  have hEq : matrixExp S = Unitary.conjStarAlgAut ℂ _ U D := hS.cfc_eq Real.exp
  rw [hEq, trace_conjStarAlgAut, trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _

/-- On a nonempty finite register, `Tr(exp S) > 0`. -/
theorem matrixExp_trace_pos [Nonempty ι] {S : Matrix ι ι ℂ} (hS : S.IsHermitian) :
    0 < (matrixExp S).trace.re := by
  rw [matrixExp_trace_re hS]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The Gibbs state of any Hermitian matrix on a nonempty register is a density matrix. -/
theorem isDensityMatrix_gibbsState [Nonempty ι] {S : Matrix ι ι ℂ} (hS : S.IsHermitian) :
    IsDensityMatrix (gibbsState S) :=
  isDensityMatrix_normalizeDensity (matrixExp_posSemidef hS) (matrixExp_trace_pos hS)

/-- The Gibbs state is strictly positive definite. -/
theorem gibbsState_posDef [Nonempty ι] {S : Matrix ι ι ℂ} (hS : S.IsHermitian) :
    (gibbsState S).PosDef := by
  rw [gibbsState, normalizeDensity_apply]
  have hpos : 0 < (matrixExp S).trace.re⁻¹ := inv_pos.mpr (matrixExp_trace_pos hS)
  have hsmul : ((matrixExp S).trace.re⁻¹ : ℝ) • matrixExp S =
      (((matrixExp S).trace.re⁻¹ : ℝ) : ℂ) • matrixExp S := rfl
  rw [hsmul]
  exact (matrixExp_posDef hS).smul (RCLike.ofReal_pos.mpr hpos)

/-- Every matrix has its support contained in the support of a Gibbs state. -/
theorem supportLE_gibbsState [Nonempty ι] {S : Matrix ι ι ℂ} (hS : S.IsHermitian)
    (ρ : Matrix ι ι ℂ) : SupportLE ρ (gibbsState S) := by
  intro v hv
  have hv0 : v = 0 := by
    by_contra hne
    have hpos := (gibbsState_posDef hS).dotProduct_mulVec_pos hne
    rw [hv, dotProduct_zero] at hpos
    exact lt_irrefl _ hpos
  rw [hv0, mulVec_zero]

/-- `matrixExp 0 = 1`. -/
@[simp] theorem matrixExp_zero : matrixExp (0 : Matrix ι ι ℂ) = 1 := by
  let h0 : (0 : Matrix ι ι ℂ).IsHermitian := isHermitian_zero
  have h : matrixExp (0 : Matrix ι ι ℂ) =
      Unitary.conjStarAlgAut ℂ _ h0.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ Real.exp ∘ h0.eigenvalues)) :=
    h0.cfc_eq Real.exp
  have hdiag : diagonal (RCLike.ofReal (K := ℂ) ∘ Real.exp ∘ h0.eigenvalues) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hev : h0.eigenvalues i = 0 := by
        have hv := h0.mulVec_eigenvectorBasis i
        rw [zero_mulVec] at hv
        have hne : (h0.eigenvectorBasis i : ι → ℂ) ≠ 0 := by
          intro hz
          have hn := h0.eigenvectorBasis.orthonormal.1 i
          have hv0 : h0.eigenvectorBasis i = 0 := by
            ext k
            exact congrFun hz k
          rw [hv0, norm_zero] at hn
          exact zero_ne_one hn
        have hsc := (smul_eq_zero.mp hv.symm).resolve_right hne
        exact hsc
      simp [hev]
    · simp [hij]
  rw [h, hdiag, map_one]

/-- `logPartition 0 = log |ι|`. -/
@[simp] theorem logPartition_zero :
    logPartition (0 : Matrix ι ι ℂ) = Real.log (Fintype.card ι) := by
  rw [logPartition, matrixExp_zero, trace_one]
  simp only [Complex.natCast_re]

/-- `gibbsState 0 = maximallyMixed ι`. -/
theorem gibbsState_zero [Nonempty ι] :
    gibbsState (0 : Matrix ι ι ℂ) = maximallyMixed ι := by
  rw [gibbsState, normalizeDensity_apply, matrixExp_zero, trace_one, Complex.natCast_re,
    maximallyMixed]
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast]

/-- The matrix logarithm of `gibbsState S` is `S - logPartition S • 1`. -/
theorem cfc_log_gibbsState [Nonempty ι] {S : Matrix ι ι ℂ} (hS : S.IsHermitian) :
    cfc Real.log (gibbsState S) = S - (logPartition S : ℝ) • (1 : Matrix ι ι ℂ) := by
  let Z := (matrixExp S).trace.re
  have hZ : 0 < Z := matrixExp_trace_pos hS
  let g : ℝ → ℝ := fun x => Z⁻¹ * Real.exp x
  have hgibbs : gibbsState S = cfc g S := by
    have he1 : matrixExp S = Unitary.conjStarAlgAut ℂ _ hS.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ Real.exp ∘ hS.eigenvalues)) := hS.cfc_eq Real.exp
    have he2 : cfc g S = Unitary.conjStarAlgAut ℂ _ hS.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues)) := hS.cfc_eq g
    rw [gibbsState, normalizeDensity_apply]
    have hsm : Z⁻¹ • matrixExp S = ((Z⁻¹ : ℝ) : ℂ) • matrixExp S := rfl
    change Z⁻¹ • matrixExp S = cfc g S
    rw [hsm, he1, he2, ← map_smul]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, diagonal_apply_eq, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, g, smul_eq_mul, Complex.ofReal_mul]
    · simp [hij]
  have hcomp : cfc Real.log (cfc g S) = cfc (Real.log ∘ g) S := by
    refine (cfc_comp Real.log g S (hf := ?_) (hg := ?_) (ha := hS.isSelfAdjoint)).symm
    · refine Real.continuousOn_log.mono ?_
      rintro y ⟨x, -, rfl⟩
      exact (mul_pos (inv_pos.mpr hZ) (Real.exp_pos x)).ne'
    · exact (continuous_const.mul Real.continuous_exp).continuousOn
  have he3 : cfc (Real.log ∘ g) S = Unitary.conjStarAlgAut ℂ _ hS.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ (Real.log ∘ g) ∘ hS.eigenvalues)) := hS.cfc_eq (Real.log ∘ g)
  rw [hgibbs, hcomp, he3]
  have hdiag : diagonal (RCLike.ofReal (K := ℂ) ∘ (Real.log ∘ g) ∘ hS.eigenvalues) =
      diagonal (RCLike.ofReal ∘ hS.eigenvalues) -
        ((logPartition S : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, smul_eq_mul, mul_one, g,
        logPartition, Z]
      rw [Real.log_mul (inv_pos.mpr hZ).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
      push_cast
      ring
    · simp [hij]
  rw [hdiag, map_sub, map_smul, map_one, ← hS.spectral_theorem]
  rfl

/-- Exact relative entropy identity between two Gibbs states:
`D(gibbsState S' ‖ gibbsState S) = Tr(gibbsState S' · (S' - S)) - (Φ(S') - Φ(S))`. -/
theorem relativeEntropyReal_gibbsState [Nonempty ι] {S S' : Matrix ι ι ℂ}
    (hS : S.IsHermitian) (hS' : S'.IsHermitian) :
    relativeEntropyReal (gibbsState S') (gibbsState S) =
      (gibbsState S' * (S' - S)).trace.re - (logPartition S' - logPartition S) := by
  have hρ' : IsDensityMatrix (gibbsState S') := isDensityMatrix_gibbsState hS'
  rw [relativeEntropyReal, cfc_log_gibbsState hS', cfc_log_gibbsState hS]
  have hsub : (S' - (logPartition S' : ℝ) • (1 : Matrix ι ι ℂ)) -
      (S - (logPartition S : ℝ) • (1 : Matrix ι ι ℂ)) =
      (S' - S) - ((logPartition S' - logPartition S : ℝ) • (1 : Matrix ι ι ℂ)) := by
    rw [sub_smul]
    abel
  rw [hsub, Matrix.mul_sub, trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.mul_one, trace_smul,
    hρ'.trace_eq_one, Complex.real_smul, mul_one, Complex.ofReal_re]

/-- **Gibbs variational bound**: for every density matrix `U` and Hermitian `S`,
`Re(Tr(U S)) ≤ logPartition S`. -/
theorem re_trace_mul_le_logPartition [Nonempty ι] {U S : Matrix ι ι ℂ}
    (hU : IsDensityMatrix U) (hS : S.IsHermitian) :
    (U * S).trace.re ≤ logPartition S := by
  have hnonneg : 0 ≤ relativeEntropyReal U (gibbsState S) :=
    relativeEntropyReal_nonneg hU (isDensityMatrix_gibbsState hS) (supportLE_gibbsState hS U)
  rw [relativeEntropyReal, cfc_log_gibbsState hS] at hnonneg
  have hneg_ent : (U * cfc Real.log U).trace.re ≤ 0 := by
    let hH := hU.posSemidef.isHermitian
    let e := hH.eigenvalues
    let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ e)
    let L : Matrix ι ι ℂ := diagonal fun i => ((Real.log (e i) : ℝ) : ℂ)
    have htr : (U * cfc Real.log U).trace = (D * L).trace := by
      have hlog : cfc Real.log U = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary L :=
        hH.cfc_eq Real.log
      rw [hlog]
      conv_lhs => arg 1; arg 1; rw [hH.spectral_theorem]
      rw [← map_mul, trace_conjStarAlgAut]
    rw [htr, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    have hsum1 : ∑ i, e i = 1 := by
      have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
      rw [hU.trace_eq_one, Complex.one_re, Complex.re_sum] at h
      have hre : (∑ i, (RCLike.ofReal (K := ℂ) (e i)).re) = ∑ i, e i :=
        Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
      rw [hre] at h
      exact h.symm
    refine Finset.sum_nonpos fun i _ => ?_
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    have hi_nn : 0 ≤ e i := hU.posSemidef.eigenvalues_nonneg i
    have hi_le : e i ≤ 1 := by
      rw [← hsum1]
      exact Finset.single_le_sum (fun j _ => hU.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
    rcases hi_nn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos hi_nn (Real.log_nonpos hi_nn hi_le)
  have hexp : (U * (cfc Real.log U - (S - (logPartition S : ℝ) • (1 : Matrix ι ι ℂ)))).trace.re =
      (U * cfc Real.log U).trace.re - (U * S).trace.re + logPartition S := by
    rw [Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re,
      Matrix.mul_smul, Matrix.mul_one, trace_smul, hU.trace_eq_one, Complex.real_smul, mul_one,
      Complex.ofReal_re]
    ring
  rw [hexp] at hnonneg
  linarith

/-- **Smoothness of `logPartition` via Quantum Pinsker**: for any Hermitian `S` and `X` with
`a • 1 ≤ X ≤ b • 1`,
`logPartition (S + X) - logPartition S ≤ Re(Tr(gibbsState S · X)) + (b - a)^2 / 8`. -/
theorem logPartition_add_le_of_Icc [Nonempty ι] {S X : Matrix ι ι ℂ}
    (hS : S.IsHermitian) (hX : X.IsHermitian) {a b : ℝ}
    (hlo : a • (1 : Matrix ι ι ℂ) ≤ X) (hhi : X ≤ b • (1 : Matrix ι ι ℂ)) :
    logPartition (S + X) - logPartition S ≤
      (gibbsState S * X).trace.re + (b - a) ^ 2 / 8 := by
  let ρ := gibbsState S
  let ρ' := gibbsState (S + X)
  have hSX : (S + X).IsHermitian := hS.add hX
  have hρ : IsDensityMatrix ρ := isDensityMatrix_gibbsState hS
  have hρ' : IsDensityMatrix ρ' := isDensityMatrix_gibbsState hSX
  have hrel := relativeEntropyReal_gibbsState hS hSX
  rw [add_sub_cancel_left] at hrel
  have hpinsker : (ρ' - ρ).traceNorm ^ 2 / 2 ≤ relativeEntropyReal ρ' ρ := by
    have hp := traceNorm_sub_sq_div_two_le_relativeEntropy hρ' hρ
    rw [relativeEntropy_of_supportLE (supportLE_gibbsState hS ρ'), WithTop.coe_le_coe] at hp
    exact hp
  let m : ℝ := (a + b) / 2
  let R : ℝ := (b - a) / 2
  have hXm_lo : -(R • (1 : Matrix ι ι ℂ)) ≤ X - m • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.le_iff]
    have hEq : (X - m • (1 : Matrix ι ι ℂ)) - -(R • (1 : Matrix ι ι ℂ)) =
        X - a • (1 : Matrix ι ι ℂ) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
        Complex.real_smul, m, R]
      split_ifs <;> push_cast <;> ring
    rw [hEq]
    exact Matrix.le_iff.mp hlo
  have hXm_hi : X - m • (1 : Matrix ι ι ℂ) ≤ R • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.le_iff]
    have hEq : R • (1 : Matrix ι ι ℂ) - (X - m • (1 : Matrix ι ι ℂ)) =
        b • (1 : Matrix ι ι ℂ) - X := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul, m, R]
      split_ifs <;> push_cast <;> ring
    rw [hEq]
    exact Matrix.le_iff.mp hhi
  have hholder : ((ρ' - ρ) * (X - m • (1 : Matrix ι ι ℂ))).trace.re ≤
      R * (ρ' - ρ).traceNorm :=
    re_trace_mul_le_mul_traceNorm (hρ'.posSemidef.isHermitian.sub hρ.posSemidef.isHermitian)
      hXm_lo hXm_hi
  have hshift : ((ρ' - ρ) * (X - m • (1 : Matrix ι ι ℂ))).trace.re =
      (ρ' * X).trace.re - (ρ * X).trace.re := by
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.mul_one, trace_smul,
      trace_sub, hρ'.trace_eq_one, hρ.trace_eq_one, sub_self, smul_zero, Complex.zero_re,
      sub_zero, Matrix.sub_mul, trace_sub, Complex.sub_re]
  rw [hshift] at hholder
  have hsq : 0 ≤ ((ρ' - ρ).traceNorm - R) ^ 2 := sq_nonneg _
  have hR2 : R ^ 2 / 2 = (b - a) ^ 2 / 8 := by dsimp only [R]; ring
  nlinarith

/-- Symmetric smoothness of `logPartition` for `-R • 1 ≤ X ≤ R • 1`. -/
theorem logPartition_add_le [Nonempty ι] {S X : Matrix ι ι ℂ}
    (hS : S.IsHermitian) (hX : X.IsHermitian) {R : ℝ}
    (hlo : -(R • (1 : Matrix ι ι ℂ)) ≤ X) (hhi : X ≤ R • (1 : Matrix ι ι ℂ)) :
    logPartition (S + X) - logPartition S ≤ (gibbsState S * X).trace.re + R ^ 2 / 2 := by
  have hlo' : (-R) • (1 : Matrix ι ι ℂ) ≤ X := by rwa [neg_smul]
  have h := logPartition_add_le_of_Icc hS hX hlo' hhi
  have hconst : (R - -R) ^ 2 / 8 = R ^ 2 / 2 := by ring
  rwa [hconst] at h

end MatrixExp

/-! ### Matrix Multiplicative Weights regret bounds -/

section MMW

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cumulative exponent `-η • ∑_{s < t} M s` of Matrix Multiplicative Weights. -/
@[expose] noncomputable def mmwCumulativeLoss (η : ℝ) (M : ℕ → Matrix ι ι ℂ) (t : ℕ) :
    Matrix ι ι ℂ :=
  (-η) • ∑ s ∈ Finset.range t, M s

/-- The density matrix iterate `ρ_t = gibbsState (-η • ∑_{s < t} M s)` of MMW. -/
@[expose] noncomputable def mmwState (η : ℝ) (M : ℕ → Matrix ι ι ℂ) (t : ℕ) :
    Matrix ι ι ℂ :=
  gibbsState (mmwCumulativeLoss η M t)

omit [Fintype ι] [DecidableEq ι] in
theorem mmwCumulativeLoss_isHermitian (η : ℝ) (M : ℕ → Matrix ι ι ℂ) {t : ℕ}
    (hM : ∀ s < t, (M s).IsHermitian) :
    (mmwCumulativeLoss η M t).IsHermitian := by
  have hsum : (∑ s ∈ Finset.range t, M s).IsHermitian := by
    change (∑ s ∈ Finset.range t, M s)ᴴ = _
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun s hs => (hM s (Finset.mem_range.mp hs)).eq
  rw [mmwCumulativeLoss]
  change ((-η) • ∑ s ∈ Finset.range t, M s)ᴴ = _
  rw [conjTranspose_smul, star_trivial, hsum.eq]

theorem isDensityMatrix_mmwState [Nonempty ι] (η : ℝ) (M : ℕ → Matrix ι ι ℂ) {t : ℕ}
    (hM : ∀ s < t, (M s).IsHermitian) :
    IsDensityMatrix (mmwState η M t) :=
  isDensityMatrix_gibbsState (mmwCumulativeLoss_isHermitian η M hM)

@[simp] theorem mmwState_zero [Nonempty ι] (η : ℝ) (M : ℕ → Matrix ι ι ℂ) :
    mmwState η M 0 = maximallyMixed ι := by
  simp [mmwState, mmwCumulativeLoss, gibbsState_zero]

/-- **General interval MMW regret bound**: for Hermitian loss matrices `M t` satisfying
`a • 1 ≤ M t ≤ b • 1`, any learning rate `η > 0`, and any comparator density matrix `U`,
`∑_{t < T} Tr(ρ_t M_t) ≤ ∑_{t < T} Tr(U M_t) + (η (b - a)^2 / 8) T + log |ι| / η`. -/
theorem mmw_regret_le_of_Icc [Nonempty ι] {η a b : ℝ} (hη : 0 < η) {T : ℕ}
    {M : ℕ → Matrix ι ι ℂ}
    (hM : ∀ t < T, (M t).IsHermitian ∧ a • (1 : Matrix ι ι ℂ) ≤ M t ∧ M t ≤ b • (1 : Matrix ι ι ℂ))
    {U : Matrix ι ι ℂ} (hU : IsDensityMatrix U) :
    ∑ t ∈ Finset.range T, (mmwState η M t * M t).trace.re ≤
      ∑ t ∈ Finset.range T, (U * M t).trace.re +
        (η * (b - a) ^ 2 / 8) * T + Real.log (Fintype.card ι) / η := by
  have hstep : ∀ t < T,
      logPartition (mmwCumulativeLoss η M (t + 1)) - logPartition (mmwCumulativeLoss η M t) ≤
        -η * (mmwState η M t * M t).trace.re + (η * (b - a)) ^ 2 / 8 := by
    intro t ht
    have hS : (mmwCumulativeLoss η M t).IsHermitian :=
      mmwCumulativeLoss_isHermitian η M fun s hs => (hM s (hs.trans ht)).1
    have hMt := hM t ht
    have hX : ((-η) • M t).IsHermitian := by
      change ((-η) • M t)ᴴ = _
      rw [conjTranspose_smul, star_trivial, hMt.1.eq]
    have hadd : mmwCumulativeLoss η M (t + 1) = mmwCumulativeLoss η M t + (-η) • M t := by
      rw [mmwCumulativeLoss, mmwCumulativeLoss, Finset.sum_range_succ, smul_add]
    have hlo : (-η * b) • (1 : Matrix ι ι ℂ) ≤ (-η) • M t := by
      rw [Matrix.le_iff]
      have h1 : (b • (1 : Matrix ι ι ℂ) - M t).PosSemidef := Matrix.le_iff.mp hMt.2.2
      have h2 := h1.smul hη.le
      have hEq : (-η) • M t - (-η * b) • (1 : Matrix ι ι ℂ) =
          η • (b • (1 : Matrix ι ι ℂ) - M t) := by
        rw [smul_sub, smul_smul, neg_mul, neg_smul, neg_smul, sub_neg_eq_add, add_comm,
          ← sub_eq_add_neg]
      rwa [hEq]
    have hhi : (-η) • M t ≤ (-η * a) • (1 : Matrix ι ι ℂ) := by
      rw [Matrix.le_iff]
      have h1 : (M t - a • (1 : Matrix ι ι ℂ)).PosSemidef := Matrix.le_iff.mp hMt.2.1
      have h2 := h1.smul hη.le
      have hEq : (-η * a) • (1 : Matrix ι ι ℂ) - (-η) • M t =
          η • (M t - a • (1 : Matrix ι ι ℂ)) := by
        rw [smul_sub, smul_smul, neg_mul, neg_smul, neg_smul, sub_neg_eq_add, add_comm,
          ← sub_eq_add_neg]
      rwa [hEq]
    have hsmooth := logPartition_add_le_of_Icc hS hX hlo hhi
    rw [← hadd] at hsmooth
    have htr : (gibbsState (mmwCumulativeLoss η M t) * ((-η) • M t)).trace.re =
        -η * (mmwState η M t * M t).trace.re := by
      rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    have hsq : (-η * a - -η * b) ^ 2 / 8 = (η * (b - a)) ^ 2 / 8 := by ring
    rwa [htr, hsq] at hsmooth
  have htelesc : logPartition (mmwCumulativeLoss η M T) - Real.log (Fintype.card ι) ≤
      -η * (∑ t ∈ Finset.range T, (mmwState η M t * M t).trace.re) +
        ((η * (b - a)) ^ 2 / 8) * T := by
    have h0 : logPartition (mmwCumulativeLoss η M 0) = Real.log (Fintype.card ι) := by
      simp [mmwCumulativeLoss]
    rw [← h0, ← Finset.sum_range_sub (fun t => logPartition (mmwCumulativeLoss η M t)) T]
    calc
      ∑ t ∈ Finset.range T,
          (logPartition (mmwCumulativeLoss η M (t + 1)) - logPartition (mmwCumulativeLoss η M t))
          ≤ ∑ t ∈ Finset.range T,
              (-η * (mmwState η M t * M t).trace.re + (η * (b - a)) ^ 2 / 8) :=
            Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp ht)
      _ = -η * (∑ t ∈ Finset.range T, (mmwState η M t * M t).trace.re) +
            ((η * (b - a)) ^ 2 / 8) * T := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_comm (T : ℝ)]
  have hlower : -η * (∑ t ∈ Finset.range T, (U * M t).trace.re) ≤
      logPartition (mmwCumulativeLoss η M T) := by
    have hST := mmwCumulativeLoss_isHermitian η M fun s hs => (hM s hs).1
    have hv := re_trace_mul_le_logPartition hU hST
    have htr : (U * mmwCumulativeLoss η M T).trace.re =
        -η * (∑ t ∈ Finset.range T, (U * M t).trace.re) := by
      rw [mmwCumulativeLoss, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_sum, trace_sum,
        Complex.re_sum]
    rwa [htr] at hv
  refine le_of_mul_le_mul_left ?_ hη
  rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
  nlinarith

/-- **Matrix Multiplicative Weights regret bound (symmetric width `W`)**: for Hermitian loss
matrices satisfying `-W • 1 ≤ M t ≤ W • 1`, `η > 0`, and any density matrix `U`,
`∑_{t < T} Tr(ρ_t M_t) ≤ ∑_{t < T} Tr(U M_t) + (η W^2 / 2) T + log |ι| / η`. -/
theorem mmw_regret_le [Nonempty ι] {η W : ℝ} (hη : 0 < η) {T : ℕ}
    {M : ℕ → Matrix ι ι ℂ}
    (hM : ∀ t < T, (M t).IsHermitian ∧ -(W • (1 : Matrix ι ι ℂ)) ≤ M t ∧
      M t ≤ W • (1 : Matrix ι ι ℂ))
    {U : Matrix ι ι ℂ} (hU : IsDensityMatrix U) :
    ∑ t ∈ Finset.range T, (mmwState η M t * M t).trace.re ≤
      ∑ t ∈ Finset.range T, (U * M t).trace.re +
        (η * W ^ 2 / 2) * T + Real.log (Fintype.card ι) / η := by
  have h := mmw_regret_le_of_Icc (a := -W) (b := W) hη
    (fun t ht => ⟨(hM t ht).1, by rw [neg_smul]; exact (hM t ht).2.1, (hM t ht).2.2⟩) hU
  have hconst : η * (W - -W) ^ 2 / 8 = η * W ^ 2 / 2 := by ring
  rwa [hconst] at h

/-- **Sharpened `[0, 1]` MMW regret bound**: for positive semidefinite contractions
`0 ≤ M t ≤ 1`, the quadratic penalty drops from `η / 2` to `η / 8`. -/
theorem mmw_regret_le_zero_one [Nonempty ι] {η : ℝ} (hη : 0 < η) {T : ℕ}
    {M : ℕ → Matrix ι ι ℂ}
    (hM : ∀ t < T, (M t).IsHermitian ∧ (0 : Matrix ι ι ℂ) ≤ M t ∧ M t ≤ 1)
    {U : Matrix ι ι ℂ} (hU : IsDensityMatrix U) :
    ∑ t ∈ Finset.range T, (mmwState η M t * M t).trace.re ≤
      ∑ t ∈ Finset.range T, (U * M t).trace.re +
        (η / 8) * T + Real.log (Fintype.card ι) / η := by
  have h := mmw_regret_le_of_Icc (a := 0) (b := 1) hη
    (fun t ht => ⟨(hM t ht).1, by simpa only [zero_smul] using (hM t ht).2.1,
      by simpa only [one_smul] using (hM t ht).2.2⟩) hU
  have hconst : η * (1 - 0) ^ 2 / 8 = η / 8 := by ring
  rwa [hconst] at h

/-- **Tuned `O(W √(T log n))` MMW regret bound** with learning rate
`η = √(2 log |ι| / (T W^2))`. -/
theorem mmw_regret_le_sqrt {W : ℝ} (hW : 0 < W) {T : ℕ} (hT : 0 < T)
    (hn : 2 ≤ Fintype.card ι) {M : ℕ → Matrix ι ι ℂ}
    (hM : ∀ t < T, (M t).IsHermitian ∧ -(W • (1 : Matrix ι ι ℂ)) ≤ M t ∧
      M t ≤ W • (1 : Matrix ι ι ℂ))
    {U : Matrix ι ι ℂ} (hU : IsDensityMatrix U) :
    let η := Real.sqrt (2 * Real.log (Fintype.card ι) / (T * W ^ 2))
    ∑ t ∈ Finset.range T, (mmwState η M t * M t).trace.re ≤
      ∑ t ∈ Finset.range T, (U * M t).trace.re +
        W * Real.sqrt (2 * T * Real.log (Fintype.card ι)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  intro η
  set L := Real.log (Fintype.card ι)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hn)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTW : 0 < (T : ℝ) * W ^ 2 := mul_pos hTpos (sq_pos_of_pos hW)
  have hη : 0 < η := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hL) hTW)
  have hreg := mmw_regret_le hη hM hU
  have hterm : (η * W ^ 2 / 2) * T + L / η = W * Real.sqrt (2 * T * L) := by
    have hηsq : η ^ 2 = 2 * L / (T * W ^ 2) :=
      Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hL.le) hTW.le)
    have hrhs_pos : 0 ≤ W * Real.sqrt (2 * T * L) :=
      mul_nonneg hW.le (Real.sqrt_nonneg _)
    have hlhs_pos : 0 ≤ (η * W ^ 2 / 2) * T + L / η :=
      add_nonneg (mul_nonneg (div_nonneg (mul_nonneg hη.le (sq_nonneg W)) zero_le_two) hTpos.le)
        (div_nonneg hL.le hη.le)
    refine (sq_eq_sq₀ hlhs_pos hrhs_pos).mp ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hTpos.le) hL.le)]
    field_simp [hη.ne', hTpos.ne', hW.ne']
    have hη2 : η ^ 2 * ((T : ℝ) * W ^ 2) = 2 * L := by
      rw [hηsq, div_mul_cancel₀ _ hTW.ne']
    have hη4 : η ^ 4 * ((T : ℝ) * W ^ 2) ^ 2 = (2 * L) ^ 2 := by
      have : η ^ 4 * ((T : ℝ) * W ^ 2) ^ 2 = (η ^ 2 * ((T : ℝ) * W ^ 2)) ^ 2 := by ring
      rw [this, hη2]
    nlinarith [hη2, hη4]
  linarith

/-- **Gain-maximization form of MMW regret**: updating with `+η • G t` (i.e. `mmwState (-η) G t`)
achieves `∑_{t < T} Tr(U G_t) ≤ ∑_{t < T} Tr(ρ_t G_t) + (η W^2 / 2) T + log |ι| / η`. -/
theorem mmw_gain_regret_le [Nonempty ι] {η W : ℝ} (hη : 0 < η) {T : ℕ}
    {G : ℕ → Matrix ι ι ℂ}
    (hG : ∀ t < T, (G t).IsHermitian ∧ -(W • (1 : Matrix ι ι ℂ)) ≤ G t ∧
      G t ≤ W • (1 : Matrix ι ι ℂ))
    {U : Matrix ι ι ℂ} (hU : IsDensityMatrix U) :
    ∑ t ∈ Finset.range T, (U * G t).trace.re ≤
      ∑ t ∈ Finset.range T, (mmwState (-η) G t * G t).trace.re +
        (η * W ^ 2 / 2) * T + Real.log (Fintype.card ι) / η := by
  let M : ℕ → Matrix ι ι ℂ := fun t => -G t
  have hM : ∀ t < T, (M t).IsHermitian ∧ -(W • (1 : Matrix ι ι ℂ)) ≤ M t ∧
      M t ≤ W • (1 : Matrix ι ι ℂ) := by
    intro t ht
    refine ⟨(hG t ht).1.neg, ?_, ?_⟩
    · rw [Matrix.le_iff]
      have hEq : -G t - -(W • (1 : Matrix ι ι ℂ)) = W • (1 : Matrix ι ι ℂ) - G t := by abel
      rw [hEq]
      exact Matrix.le_iff.mp (hG t ht).2.2
    · rw [Matrix.le_iff]
      have hEq : W • (1 : Matrix ι ι ℂ) - -G t = G t - -(W • (1 : Matrix ι ι ℂ)) := by abel
      rw [hEq]
      exact Matrix.le_iff.mp (hG t ht).2.1
  have hreg := mmw_regret_le hη hM hU
  have hstate (t : ℕ) : mmwState η M t = mmwState (-η) G t := by
    simp only [mmwState, mmwCumulativeLoss, M, Finset.sum_neg_distrib, smul_neg, neg_smul, neg_neg]
  have hlhs : (∑ t ∈ Finset.range T, (mmwState η M t * M t).trace.re) =
      -(∑ t ∈ Finset.range T, (mmwState (-η) G t * G t).trace.re) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hstate t]
    simp only [M, Matrix.mul_neg, trace_neg, Complex.neg_re]
  have hrhs : (∑ t ∈ Finset.range T, (U * M t).trace.re) =
      -(∑ t ∈ Finset.range T, (U * G t).trace.re) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [M, Matrix.mul_neg, trace_neg, Complex.neg_re]
  rw [hlhs, hrhs] at hreg
  linarith

end MMW

/-! ### Parallel MMW SDP feasibility solver and approximate strong duality -/

section SDPSolver

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A concrete minimum-eigenvector oracle for a Hermiticity-preserving superoperator `Φ` and a
Hermitian dual matrix `Y`: it returns the pure state `|v_min⟩⟨v_min|` associated with a minimum
eigenvalue of `Φ*(Y)`. -/
noncomputable def sdpMinOracle [Nonempty ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Y : Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  open Classical in
  if hA : (adjointMap Φ Y).IsHermitian then
    let i₀ : ι := Classical.choose (Finset.exists_min_image Finset.univ hA.eigenvalues
      Finset.univ_nonempty)
    pureState (hA.eigenvectorBasis i₀)
  else
    maximallyMixed ι

omit [DecidableEq κ] in
/-- The oracle always outputs a valid density matrix. -/
theorem isDensityMatrix_sdpMinOracle [Nonempty ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Y : Matrix κ κ ℂ) :
    IsDensityMatrix (sdpMinOracle Φ Y) := by
  classical
  unfold sdpMinOracle
  split_ifs with hA
  · exact isDensityMatrix_pureState (hA.eigenvectorBasis.orthonormal.1 _)
  · exact isDensityMatrix_maximallyMixed

omit [DecidableEq κ] in
/-- Optimality of the minimum-eigenvector oracle: for a Hermiticity-preserving `Φ` and Hermitian
`Y`, `sdpMinOracle Φ Y` minimizes `Re(Tr(Y · Φ(X)))` over all density matrices `X`. -/
theorem sdpMinOracle_le [Nonempty ι]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hHP : IsHermiticityPreserving Φ)
    {Y : Matrix κ κ ℂ} (hY : Y.IsHermitian)
    {X : Matrix ι ι ℂ} (hX : IsDensityMatrix X) :
    (Y * Φ (sdpMinOracle Φ Y)).trace.re ≤ (Y * Φ X).trace.re := by
  classical
  have hA : (adjointMap Φ Y).IsHermitian := adjointMap_isHermitian_of_hp hHP hY
  have horacle : sdpMinOracle Φ Y =
      pureState (hA.eigenvectorBasis (Classical.choose
        (Finset.exists_min_image Finset.univ hA.eigenvalues Finset.univ_nonempty))) := by
    simp only [sdpMinOracle, dite_eq_left hA]
  let i₀ : ι := Classical.choose
    (Finset.exists_min_image Finset.univ hA.eigenvalues Finset.univ_nonempty)
  have hi₀ : ∀ i : ι, hA.eigenvalues i₀ ≤ hA.eigenvalues i := fun i =>
    (Classical.choose_spec
      (Finset.exists_min_image Finset.univ hA.eigenvalues Finset.univ_nonempty)).2 i
      (Finset.mem_univ i)
  rw [← trace_adjointMap_mul, ← trace_adjointMap_mul, horacle]
  have hlhs : (adjointMap Φ Y * pureState (hA.eigenvectorBasis i₀)).trace.re =
      hA.eigenvalues i₀ := by
    have hmv : adjointMap Φ Y *ᵥ (hA.eigenvectorBasis i₀).ofLp =
        hA.eigenvalues i₀ • (hA.eigenvectorBasis i₀).ofLp :=
      hA.mulVec_eigenvectorBasis i₀
    have hp : pureState (hA.eigenvectorBasis i₀) =
        vecMulVec (hA.eigenvectorBasis i₀).ofLp (star (hA.eigenvectorBasis i₀).ofLp) := by
      ext a b
      simp only [pureState_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [hp, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm, hmv, dotProduct_smul]
    have hnorm : star (hA.eigenvectorBasis i₀).ofLp ⬝ᵥ (hA.eigenvectorBasis i₀).ofLp = 1 := by
      have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hA.eigenvectorBasis i₀)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
        hA.eigenvectorBasis.orthonormal.1 i₀] at hi
      simpa only [RCLike.ofReal_one, one_pow] using hi
    rw [hnorm, Complex.real_smul, mul_one, Complex.ofReal_re]
  have hAle : hA.eigenvalues i₀ • (1 : Matrix ι ι ℂ) ≤ adjointMap Φ Y := by
    rw [Matrix.le_iff]
    let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
    have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hEq : adjointMap Φ Y - hA.eigenvalues i₀ • (1 : Matrix ι ι ℂ) =
        U * diagonal (fun i => ((hA.eigenvalues i - hA.eigenvalues i₀ : ℝ) : ℂ)) * Uᴴ := by
      have hs : adjointMap Φ Y = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
        simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, U] using
          hA.spectral_theorem
      have hdiag1 : diagonal (fun _ : ι => (hA.eigenvalues i₀ : ℂ)) =
          hA.eigenvalues i₀ • (1 : Matrix ι ι ℂ) := by
        ext a b
        by_cases hab : a = b <;> simp [hab, Complex.real_smul]
      have h1 : hA.eigenvalues i₀ • (1 : Matrix ι ι ℂ) =
          U * diagonal (fun _ : ι => (hA.eigenvalues i₀ : ℂ)) * Uᴴ := by
        rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      conv_lhs => arg 1; rw [hs]
      conv_lhs => arg 2; rw [h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.sub_apply, diagonal_apply_eq, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sub]
      · simp [hab]
    rw [hEq]
    exact (posSemidef_diagonal_iff.mpr fun i =>
      RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hi₀ i))).mul_mul_conjTranspose_same U
  rw [hlhs, trace_mul_comm]
  have hge := smul_one_le_re_trace_mul hX.posSemidef hAle
  rwa [hX.trace_eq_one, Complex.one_re, mul_one] at hge

/-- Cumulative dual exponent maintained by the MMW parallel SDP feasibility solver for
`Φ(X) ≤ B`, `IsDensityMatrix X`. -/
noncomputable def mmwSDPCumul [Nonempty ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (η : ℝ) :
    ℕ → Matrix κ κ ℂ
  | 0 => 0
  | t + 1 =>
    let S := mmwSDPCumul Φ B η t
    S + η • (Φ (sdpMinOracle Φ (gibbsState S)) - B)

/-- Dual density matrix iterate `Y_t` of the MMW SDP solver. -/
noncomputable def mmwSDPDual [Nonempty ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (η : ℝ) (t : ℕ) :
    Matrix κ κ ℂ :=
  gibbsState (mmwSDPCumul Φ B η t)

/-- Primal density matrix iterate `X_t` returned by the oracle at round `t`. -/
noncomputable def mmwSDPPrimal [Nonempty ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (η : ℝ) (t : ℕ) :
    Matrix ι ι ℂ :=
  sdpMinOracle Φ (mmwSDPDual Φ B η t)

/-- Average primal density matrix `X̄ = (1/T) ∑_{t < T} X_t` produced after `T` MMW rounds. -/
noncomputable def mmwSDPAvgPrimal [Nonempty ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (η : ℝ) (T : ℕ) :
    Matrix ι ι ℂ :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, mmwSDPPrimal Φ B η t

theorem mmwSDPCumul_eq_mmwCumulativeLoss [Nonempty ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (η : ℝ) (t : ℕ) :
    mmwSDPCumul Φ B η t =
      mmwCumulativeLoss (-η) (fun s => Φ (mmwSDPPrimal Φ B η s) - B) t := by
  induction t with
  | zero => simp [mmwSDPCumul, mmwCumulativeLoss]
  | succ t ih =>
    rw [mmwSDPCumul, mmwCumulativeLoss, Finset.sum_range_succ, smul_add, neg_neg]
    have h1 : mmwSDPCumul Φ B η t =
        η • ∑ s ∈ Finset.range t, (Φ (mmwSDPPrimal Φ B η s) - B) := by
      simpa only [mmwCumulativeLoss, neg_neg] using ih
    rw [h1]
    congr 3
    rw [← h1]
    rfl

theorem isDensityMatrix_mmwSDPDual [Nonempty ι] [Nonempty κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hHP : IsHermiticityPreserving Φ)
    {B : Matrix κ κ ℂ} (hB : B.IsHermitian) (η : ℝ) (t : ℕ) :
    IsDensityMatrix (mmwSDPDual Φ B η t) := by
  rw [mmwSDPDual, mmwSDPCumul_eq_mmwCumulativeLoss]
  exact isDensityMatrix_mmwState (-η) _ fun s _ =>
    (hHP _ (isDensityMatrix_sdpMinOracle Φ _).posSemidef.isHermitian).sub hB

theorem isDensityMatrix_mmwSDPAvgPrimal [Nonempty ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (η : ℝ) {T : ℕ} (hT : 0 < T) :
    IsDensityMatrix (mmwSDPAvgPrimal Φ B η T) := by
  rw [mmwSDPAvgPrimal, Finset.smul_sum]
  refine IsDensityMatrix.convex_sum (Finset.range T) (fun _ => (T : ℝ)⁻¹)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg T)) ?_ _
    (fun _ _ => isDensityMatrix_sdpMinOracle Φ _)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hT.ne')]

/-- Helper: if `Re(Tr(U H)) ≤ c` for every density matrix `U` (in particular every pure state),
and `H` is Hermitian, then `H ≤ c • 1` in the Loewner order. -/
theorem le_smul_one_of_forall_density_trace_le {H : Matrix κ κ ℂ} (hH : H.IsHermitian) {c : ℝ}
    (h : ∀ U : Matrix κ κ ℂ, IsDensityMatrix U → (U * H).trace.re ≤ c) :
    H ≤ c • (1 : Matrix κ κ ℂ) := by
  have hc1 : (c • (1 : Matrix κ κ ℂ)).IsHermitian := by
    change (c • (1 : Matrix κ κ ℂ))ᴴ = _
    rw [conjTranspose_smul, star_trivial, conjTranspose_one]
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hc1.sub hH) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  · let w : EuclideanSpace ℂ κ := WithLp.toLp 2 v
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr fun hw0 => hv (funext fun k => congrFun (congrArg
      WithLp.ofLp hw0) k)
    let u : EuclideanSpace ℂ κ := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
    have hle := h (pureState u) (isDensityMatrix_pureState hu)
    have htr : (pureState u * H).trace.re = (‖w‖ ^ 2)⁻¹ * (star v ⬝ᵥ (H *ᵥ v)).re := by
      have hp : pureState u = vecMulVec u.ofLp (star u.ofLp) := by
        ext a b
        simp only [pureState_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      rw [Matrix.trace_mul_comm, hp, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
      have huof : u.ofLp = ((‖w‖⁻¹ : ℝ) : ℂ) • v := rfl
      rw [huof, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv, ← sq,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [htr, inv_mul_le_iff₀ (sq_pos_of_pos hwn)] at hle
    have hvnorm : star v ⬝ᵥ v = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hi
      have hof : w.ofLp = v := rfl
      rw [hof, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at hi
      exact hi
    have hre : (star v ⬝ᵥ ((c • (1 : Matrix κ κ ℂ) - H) *ᵥ v)).re =
        c * ‖w‖ ^ 2 - (star v ⬝ᵥ (H *ᵥ v)).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        hvnorm, Complex.sub_re, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have him : (star v ⬝ᵥ ((c • (1 : Matrix κ κ ℂ) - H) *ᵥ v)).im = 0 := by
      have hcomm := (hc1.sub hH).star_dotProduct_mulVec_comm v v
      have hi := congrArg Complex.im hcomm
      simp only [Complex.star_def, Complex.conj_im] at hi
      linarith
    rw [Complex.nonneg_iff]
    exact ⟨by linarith, him.symm⟩

/-- **MMW parallel SDP solver dichotomy**: given a Hermiticity-preserving superoperator `Φ`,
Hermitian `B`, width bound `W`, learning rate `η > 0`, and horizon `T > 0`, after `T` rounds:
- either some dual iterate `Y_t` (`t < T`) is a strict infeasibility certificate proving
  `∀ X, IsDensityMatrix X → Re(Tr(Y_t B)) < Re(Tr(Y_t Φ(X)))` (hence no density matrix satisfies
  `Φ(X) ≤ B`),
- or the average primal iterate `X̄` is a density matrix satisfying
  `Φ(X̄) ≤ B + (η W^2 / 2 + log |κ| / (η T)) • 1`. -/
theorem mmwSDPSolve_dichotomy [Nonempty ι] [Nonempty κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hHP : IsHermiticityPreserving Φ)
    {B : Matrix κ κ ℂ} (hB : B.IsHermitian) {W η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 0 < T)
    (hW : ∀ X : Matrix ι ι ℂ, IsDensityMatrix X →
      -(W • (1 : Matrix κ κ ℂ)) ≤ Φ X - B ∧ Φ X - B ≤ W • (1 : Matrix κ κ ℂ)) :
    (∃ t < T, IsDensityMatrix (mmwSDPDual Φ B η t) ∧
        ∀ X : Matrix ι ι ℂ, IsDensityMatrix X →
          (mmwSDPDual Φ B η t * B).trace.re < (mmwSDPDual Φ B η t * Φ X).trace.re) ∨
      (IsDensityMatrix (mmwSDPAvgPrimal Φ B η T) ∧
        Φ (mmwSDPAvgPrimal Φ B η T) ≤
          B + (η * W ^ 2 / 2 + Real.log (Fintype.card κ) / (η * T)) • (1 : Matrix κ κ ℂ)) := by
  by_cases hcert : ∃ t < T,
      0 < (mmwSDPDual Φ B η t * (Φ (mmwSDPPrimal Φ B η t) - B)).trace.re
  · left
    obtain ⟨t, ht, hpos⟩ := hcert
    refine ⟨t, ht, isDensityMatrix_mmwSDPDual hHP hB η t, fun X hX => ?_⟩
    have hY := (isDensityMatrix_mmwSDPDual hHP hB η t).posSemidef.isHermitian
    have horacle := sdpMinOracle_le hHP hY hX
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at hpos
    change (mmwSDPDual Φ B η t * Φ (mmwSDPPrimal Φ B η t)).trace.re ≤ _ at horacle
    linarith
  · right
    push Not at hcert
    have havg : IsDensityMatrix (mmwSDPAvgPrimal Φ B η T) :=
      isDensityMatrix_mmwSDPAvgPrimal Φ B η hT
    refine ⟨havg, ?_⟩
    let G : ℕ → Matrix κ κ ℂ := fun t => Φ (mmwSDPPrimal Φ B η t) - B
    have hG : ∀ t < T, (G t).IsHermitian ∧ -(W • (1 : Matrix κ κ ℂ)) ≤ G t ∧
        G t ≤ W • (1 : Matrix κ κ ℂ) := by
      intro t _
      have hXt : IsDensityMatrix (mmwSDPPrimal Φ B η t) := isDensityMatrix_sdpMinOracle Φ _
      exact ⟨(hHP _ hXt.posSemidef.isHermitian).sub hB, (hW _ hXt).1, (hW _ hXt).2⟩
    have hH : (Φ (mmwSDPAvgPrimal Φ B η T) - B).IsHermitian :=
      (hHP _ havg.posSemidef.isHermitian).sub hB
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hle_sub : Φ (mmwSDPAvgPrimal Φ B η T) - B ≤
        (η * W ^ 2 / 2 + Real.log (Fintype.card κ) / (η * T)) • (1 : Matrix κ κ ℂ) := by
      refine le_smul_one_of_forall_density_trace_le hH fun U hU => ?_
      have hreg := mmw_gain_regret_le hη hG hU
      have hsum_nonpos : ∑ t ∈ Finset.range T, (mmwState (-η) G t * G t).trace.re ≤ 0 := by
        refine Finset.sum_nonpos fun t ht => ?_
        have hst : mmwState (-η) G t = mmwSDPDual Φ B η t := by
          rw [mmwSDPDual, mmwSDPCumul_eq_mmwCumulativeLoss, mmwState]
        rw [hst]
        exact hcert t (Finset.mem_range.mp ht)
      have havg_eq : Φ (mmwSDPAvgPrimal Φ B η T) - B =
          (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, G t := by
        have hΦavg : Φ (mmwSDPAvgPrimal Φ B η T) =
            (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, Φ (mmwSDPPrimal Φ B η t) := by
          rw [mmwSDPAvgPrimal]
          have hr : ∀ (r : ℝ) (A : Matrix ι ι ℂ), Φ (r • A) = r • Φ A := fun r A => by
            change Φ ((r : ℂ) • A) = (r : ℂ) • Φ A
            exact Φ.map_smul (r : ℂ) A
          rw [hr, map_sum]
        rw [hΦavg]
        simp only [G, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
        rw [← Nat.cast_smul_eq_nsmul ℝ T B, smul_smul, inv_mul_cancel₀ hTpos.ne', one_smul]
      rw [havg_eq, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_sum, trace_sum,
        Complex.re_sum, inv_mul_le_iff₀ hTpos]
      have hdiv : (T : ℝ) * (η * W ^ 2 / 2 + Real.log (Fintype.card κ) / (η * T)) =
          (η * W ^ 2 / 2) * T + Real.log (Fintype.card κ) / η := by
        field_simp [hη.ne', hTpos.ne']
      linarith
    rw [Matrix.le_iff] at hle_sub ⊢
    have hEq : B + (η * W ^ 2 / 2 + Real.log (Fintype.card κ) / (η * T)) • (1 : Matrix κ κ ℂ) -
        Φ (mmwSDPAvgPrimal Φ B η T) =
        (η * W ^ 2 / 2 + Real.log (Fintype.card κ) / (η * T)) • (1 : Matrix κ κ ℂ) -
        (Φ (mmwSDPAvgPrimal Φ B η T) - B) := by abel
    rwa [hEq]

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Soundness of dual infeasibility certificates**: if `Y` is a density matrix with
`Re(Tr(Y B)) < Re(Tr(Y Φ(X)))` for every density matrix `X`, then no density matrix satisfies
`Φ(X) ≤ B`. -/
theorem not_feasible_of_dual_certificate {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} {B Y : Matrix κ κ ℂ}
    (hY : IsDensityMatrix Y)
    (hcert : ∀ X : Matrix ι ι ℂ, IsDensityMatrix X → (Y * B).trace.re < (Y * Φ X).trace.re) :
    ∀ X : Matrix ι ι ℂ, IsDensityMatrix X → ¬(Φ X ≤ B) := by
  intro X hX hle
  have h1 := re_trace_mul_mono_right hY.posSemidef hle
  linarith [hcert X hX]

/-- **Constructive `ε`-approximate SDP feasibility and Matrix Farkas duality**: for any
`ε > 0` and width `W > 0`, running `T = ⌈2 W^2 (log |κ| + 1) / ε^2⌉` rounds of MMW either
produces a dual infeasibility certificate proving no density matrix satisfies `Φ(X) ≤ B`,
or outputs a density matrix `X̄` satisfying `Φ(X̄) ≤ B + ε • 1`. -/
theorem mmwSDPSolve_eps [Nonempty ι] [Nonempty κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hHP : IsHermiticityPreserving Φ)
    {B : Matrix κ κ ℂ} (hB : B.IsHermitian) {W ε : ℝ} (hWpos : 0 < W) (hε : 0 < ε)
    (hW : ∀ X : Matrix ι ι ℂ, IsDensityMatrix X →
      -(W • (1 : Matrix κ κ ℂ)) ≤ Φ X - B ∧ Φ X - B ≤ W • (1 : Matrix κ κ ℂ)) :
    let η := ε / W ^ 2
    let T := Nat.ceil (2 * W ^ 2 * (Real.log (Fintype.card κ) + 1) / ε ^ 2)
    (∃ Y : Matrix κ κ ℂ, IsDensityMatrix Y ∧
        ∀ X : Matrix ι ι ℂ, IsDensityMatrix X → (Y * B).trace.re < (Y * Φ X).trace.re) ∨
      (IsDensityMatrix (mmwSDPAvgPrimal Φ B η T) ∧
        Φ (mmwSDPAvgPrimal Φ B η T) ≤ B + ε • (1 : Matrix κ κ ℂ)) := by
  intro η T
  have hη : 0 < η := div_pos hε (sq_pos_of_pos hWpos)
  have hlog_nn : 0 ≤ Real.log (Fintype.card κ) :=
    Real.log_nonneg (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card κ))
  have hnum_pos : 0 < 2 * W ^ 2 * (Real.log (Fintype.card κ) + 1) / ε ^ 2 := by positivity
  have hT : 0 < T := Nat.ceil_pos.mpr hnum_pos
  have hT_ge : 2 * W ^ 2 * (Real.log (Fintype.card κ) + 1) / ε ^ 2 ≤ (T : ℝ) := Nat.le_ceil _
  rcases mmwSDPSolve_dichotomy hHP hB hη hT hW with ⟨t, -, hYt, hcert⟩ | ⟨havg, hfeas⟩
  · exact Or.inl ⟨mmwSDPDual Φ B η t, hYt, hcert⟩
  · refine Or.inr ⟨havg, hfeas.trans ?_⟩
    rw [Matrix.le_iff]
    have hbound : η * W ^ 2 / 2 + Real.log (Fintype.card κ) / (η * T) ≤ ε := by
      have h1 : η * W ^ 2 / 2 = ε / 2 := by
        dsimp only [η]
        field_simp [hWpos.ne']
      have h2 : Real.log (Fintype.card κ) / (η * T) ≤ ε / 2 := by
        have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
        rw [div_le_iff₀ (mul_pos hη hTpos)]
        have h3 : 2 * (Real.log (Fintype.card κ) + 1) ≤ (ε ^ 2 / W ^ 2) * T := by
          have hmul := mul_le_mul_of_nonneg_left hT_ge (div_nonneg (sq_nonneg ε) (sq_nonneg W))
          have hsimp : (ε ^ 2 / W ^ 2) * (2 * W ^ 2 * (Real.log (Fintype.card κ) + 1) / ε ^ 2) =
              2 * (Real.log (Fintype.card κ) + 1) := by
            field_simp [hWpos.ne', hε.ne']
          linarith
        have h4 : (ε / 2) * (η * T) = ((ε ^ 2 / W ^ 2) * T) / 2 := by
          dsimp only [η]
          ring
        linarith
      linarith
    have hEq : (B + ε • (1 : Matrix κ κ ℂ)) -
        (B + (η * W ^ 2 / 2 + Real.log (Fintype.card κ) / (η * T)) • (1 : Matrix κ κ ℂ)) =
        (ε - (η * W ^ 2 / 2 + Real.log (Fintype.card κ) / (η * T))) • (1 : Matrix κ κ ℂ) := by
      rw [sub_smul]
      abel
    rw [hEq]
    exact PosSemidef.one.smul (sub_nonneg.mpr hbound)

end SDPSolver

end Cslib.Quantum
