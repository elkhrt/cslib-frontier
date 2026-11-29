/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Synthesis.UnitaryMetric
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.UnitarySpectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Special unitary Lie algebra `𝔰𝔲(d)`, matrix logarithm, and balanced commutators

This module defines the special unitary Lie algebra `𝔰𝔲(d)` and its Lie exponential map
`exp : 𝔰𝔲(d) → SU(d)`, constructs the matrix logarithm on a neighborhood of the identity in
`SU(d)` via unitary diagonalization, proves an unconditional balanced commutator decomposition
in `𝔰𝔲(d)` using a tridiagonal skew-Hermitian factorization, and combines it with the
Baker–Campbell–Hausdorff bound to obtain approximate balanced group commutators in `SU(d)`.

## Main definitions

* `Cslib.Quantum.Synthesis.specialUnitaryLieAlgebra`: the real Lie algebra `𝔰𝔲(d)` of traceless
  skew-Hermitian `d × d` complex matrices as a real submodule closed under the matrix commutator.
* `Cslib.Quantum.Synthesis.expSpecialUnitary`: the Lie exponential map `exp : 𝔰𝔲(d) → SU(d)`.

## Main results

* `Cslib.Quantum.Synthesis.lieBracket_mem_specialUnitaryLieAlgebra`,
  `Cslib.Quantum.Synthesis.unitary_conj_mem_specialUnitaryLieAlgebra`: closure of `𝔰𝔲(d)` under
  the Lie bracket and the unitary adjoint action.
* `Cslib.Quantum.Synthesis.exp_mem_specialUnitaryGroup`,
  `Cslib.Quantum.Synthesis.dist_expSpecialUnitary_one_le`: exponential mapping `𝔰𝔲(d) → SU(d)`
  and `1`-Lipschitz distance bound `dist (expSpecialUnitary X) 1 ≤ ‖X‖`.
* `Cslib.Quantum.Synthesis.exists_log_specialUnitary`: every `Δ ∈ SU(d)` with `dist Δ 1 < 4 / d`
  admits `Z ∈ 𝔰𝔲(d)` with `expSpecialUnitary Z = Δ` and `‖Z‖ ≤ (π / 2) * dist Δ 1`.
* `Cslib.Quantum.Synthesis.exists_balanced_lie_commutator`: every `Z ∈ 𝔰𝔲(d)` decomposes as
  `X * Y - Y * X = Z` with `X, Y ∈ 𝔰𝔲(d)` satisfying `‖X‖, ‖Y‖ ≤ √d * √‖Z‖`.
* `Cslib.Quantum.Synthesis.exists_balanced_group_commutator`: every `Δ ∈ SU(d)` with
  `dist Δ 1 ≤ 1 / (8 * d)` admits `V, W ∈ SU(d)` with `dist V 1, dist W 1 ≤ √(2 * d) * √(dist Δ 1)`
  and `dist ⁅V, W⁆ Δ ≤ 16 * (2 * d)^(3/2) * (dist Δ 1)^(3/2)`.
-/

public section

namespace Cslib.Quantum.Synthesis

open Matrix Finset Filter
open scoped commutatorElement

/-! ## Spectral exponential, matrix logarithm on `SU(d)`, and balanced Lie commutators -/

section LieAndLog

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Chord-length identity `‖e^{i t} - 1‖ = 2 |sin(t / 2)|` on the unit circle. -/
theorem norm_exp_I_mul_sub_one (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ = 2 * |Real.sin (t / 2)| := by
  have h1 : Complex.exp (Complex.I * (t : ℂ)) - 1 =
      ((Real.cos t - 1 : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [h1, Complex.norm_def, Complex.normSq_add_mul_I]
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h2 : t = 2 * (t / 2) := by ring
    conv_lhs => rw [h2]
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hsq : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq t, hcos]
  rw [hsq, Real.sqrt_sq (by positivity)]

private theorem norm_exp_I_mul_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  rw [norm_exp_I_mul_sub_one]
  have h := Real.abs_sin_le_abs (x := t / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

private theorem abs_le_pi_div_two_mul_norm_exp_I_mul_sub_one {t : ℝ} (ht : |t| ≤ Real.pi) :
    |t| ≤ (Real.pi / 2) * ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ := by
  rw [norm_exp_I_mul_sub_one]
  have hhalf_nonneg : 0 ≤ |t| / 2 := by positivity
  have hhalf_le : |t| / 2 ≤ Real.pi / 2 := by linarith
  have hjordan := Real.mul_le_sin hhalf_nonneg hhalf_le
  have hsin_abs : Real.sin (|t| / 2) = |Real.sin (t / 2)| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [Real.pi_pos, abs_of_nonneg h])
    · rw [abs_of_nonpos h, neg_div, Real.sin_neg, abs_of_nonpos]
      have hneg : 0 ≤ -(t / 2) := by linarith
      have hle : -(t / 2) ≤ Real.pi := by linarith [Real.pi_pos, abs_of_nonpos h]
      have := Real.sin_nonneg_of_nonneg_of_le_pi hneg hle
      rw [Real.sin_neg] at this
      linarith
  rw [hsin_abs] at hjordan
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left hjordan (le_of_lt hpi)
  have hsimp : Real.pi * (2 / Real.pi * (|t| / 2)) = |t| := by
    field_simp [hpi.ne']
  linarith

private theorem exp_unitary_conj (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    NormedSpace.exp ((U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ)) =
      (U : Matrix ι ι ℂ) * NormedSpace.exp A * star (U : Matrix ι ι ℂ) := by
  have h1 : ((Unitary.toUnits U : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) := rfl
  have h2 : (((Unitary.toUnits U)⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) =
      star (U : Matrix ι ι ℂ) := rfl
  simpa only [h1, h2] using Matrix.exp_units_conj (Unitary.toUnits U) A

private theorem exp_diagonal_complex (v : ι → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun j => Complex.exp (v j)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  ext j
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

private theorem skewAdjoint_spectral (X : Matrix ι ι ℂ)
    (hX : X ∈ skewAdjoint (Matrix ι ι ℂ)) :
    ∃ (U : Matrix.unitaryGroup ι ℂ) (lam : ι → ℝ),
      X = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun j => Complex.I * (lam j : ℂ)) *
        star (U : Matrix ι ι ℂ) := by
  let H : Matrix ι ι ℂ := (-Complex.I) • X
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, ← star_eq_conjTranspose]
    simp only [H, star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      skewAdjoint.mem_iff.mp hX, smul_neg, neg_smul]
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_⟩
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hXeq : X = Complex.I • H := by
    simp only [H, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [hXeq]
  conv_lhs => rw [hspec]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  rfl

/-- For any skew-Hermitian matrix `X`, `det (exp X) = exp (trace X)`. -/
theorem det_exp_of_mem_skewAdjoint {X : Matrix ι ι ℂ} (hX : X ∈ skewAdjoint (Matrix ι ι ℂ)) :
    (NormedSpace.exp X).det = Complex.exp X.trace := by
  rcases skewAdjoint_spectral X hX with ⟨U, lam, rfl⟩
  rw [exp_unitary_conj, exp_diagonal_complex, det_unitary_conj, Matrix.det_diagonal,
    trace_unitary_conj, Matrix.trace_diagonal, Complex.exp_sum]

/-- The exponential of a traceless skew-Hermitian matrix belongs to `SU(d)`. -/
theorem exp_mem_specialUnitaryGroup {X : Matrix ι ι ℂ} (hX : X ∈ skewAdjoint (Matrix ι ι ℂ))
    (htr : X.trace = 0) :
    NormedSpace.exp X ∈ Matrix.specialUnitaryGroup ι ℂ := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hX, ?_⟩
  rw [det_exp_of_mem_skewAdjoint hX, htr, Complex.exp_zero]

/-- For any skew-Hermitian matrix `X`, `‖exp X - 1‖ ≤ ‖X‖` in the `ℓ²` operator norm. -/
theorem norm_exp_sub_one_le_of_mem_skewAdjoint {X : Matrix ι ι ℂ}
    (hX : X ∈ skewAdjoint (Matrix ι ι ℂ)) :
    ‖NormedSpace.exp X - 1‖ ≤ ‖X‖ := by
  rcases skewAdjoint_spectral X hX with ⟨U, lam, rfl⟩
  have hsub :
      NormedSpace.exp ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun j => Complex.I * (lam j : ℂ)) *
          star (U : Matrix ι ι ℂ)) - 1 =
        (U : Matrix ι ι ℂ) *
          Matrix.diagonal (fun j => Complex.exp (Complex.I * (lam j : ℂ)) - 1) *
          star (U : Matrix ι ι ℂ) := by
    rw [exp_unitary_conj, exp_diagonal_complex]
    have h1 : (1 : Matrix ι ι ℂ) =
        (U : Matrix ι ι ℂ) * Matrix.diagonal (fun _ => (1 : ℂ)) * star (U : Matrix ι ι ℂ) := by
      rw [Matrix.diagonal_one, Matrix.mul_one, U.2.2]
    conv_lhs => rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [hsub, norm_unitary_conj, norm_unitary_conj, Matrix.l2_opNorm_diagonal,
    Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  calc
    ‖Complex.exp (Complex.I * (lam j : ℂ)) - 1‖ ≤ |lam j| := norm_exp_I_mul_sub_one_le (lam j)
    _ = ‖Complex.I * (lam j : ℂ)‖ := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    _ ≤ ‖fun k => Complex.I * (lam k : ℂ)‖ := norm_le_pi_norm (fun k => Complex.I * (lam k : ℂ)) j

/-- The special unitary Lie algebra `𝔰𝔲(d)` of traceless skew-Hermitian `ι × ι` complex matrices,
realized as a real submodule of `Matrix ι ι ℂ`. -/
def specialUnitaryLieAlgebra (ι : Type*) [Fintype ι] :
    Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {X | X ∈ skewAdjoint (Matrix ι ι ℂ) ∧ X.trace = 0}
  add_mem' {X Y} hX hY := ⟨add_mem hX.1 hY.1, by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, Matrix.trace_zero ι ℂ⟩
  smul_mem' r X hX := by
    refine ⟨?_, ?_⟩
    · rw [skewAdjoint.mem_iff, star_smul, star_trivial, skewAdjoint.mem_iff.mp hX.1, smul_neg]
    · rw [Matrix.trace_smul, hX.2, smul_zero]

omit [DecidableEq ι] in
@[simp]
theorem mem_specialUnitaryLieAlgebra {X : Matrix ι ι ℂ} :
    X ∈ specialUnitaryLieAlgebra ι ↔ X ∈ skewAdjoint (Matrix ι ι ℂ) ∧ X.trace = 0 := by
  rfl

omit [DecidableEq ι] in
/-- The special unitary Lie algebra `𝔰𝔲(d)` is closed under the matrix Lie bracket
`[X, Y] = X * Y - Y * X`. -/
theorem lieBracket_mem_specialUnitaryLieAlgebra {X Y : Matrix ι ι ℂ}
    (hX : X ∈ specialUnitaryLieAlgebra ι) (hY : Y ∈ specialUnitaryLieAlgebra ι) :
    X * Y - Y * X ∈ specialUnitaryLieAlgebra ι := by
  classical
  rw [mem_specialUnitaryLieAlgebra] at hX hY ⊢
  refine ⟨?_, ?_⟩
  · rw [skewAdjoint.mem_iff, star_sub, star_mul, star_mul, skewAdjoint.mem_iff.mp hX.1,
      skewAdjoint.mem_iff.mp hY.1, neg_mul_neg, neg_mul_neg, neg_sub]
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm Y X, sub_self]

/-- The special unitary Lie algebra `𝔰𝔲(d)` is invariant under the unitary adjoint action
`X ↦ U X Uᴴ`. -/
theorem unitary_conj_mem_specialUnitaryLieAlgebra (U : Matrix.unitaryGroup ι ℂ)
    {X : Matrix ι ι ℂ} (hX : X ∈ specialUnitaryLieAlgebra ι) :
    (U : Matrix ι ι ℂ) * X * star (U : Matrix ι ι ℂ) ∈ specialUnitaryLieAlgebra ι := by
  rw [mem_specialUnitaryLieAlgebra] at hX ⊢
  refine ⟨?_, ?_⟩
  · rw [skewAdjoint.mem_iff]
    simp only [star_mul, star_star, skewAdjoint.mem_iff.mp hX.1, mul_assoc, Matrix.mul_neg,
      Matrix.neg_mul]
  · rw [trace_unitary_conj, hX.2]

/-- The Lie exponential map `exp : 𝔰𝔲(d) → SU(d)`. -/
noncomputable def expSpecialUnitary (X : specialUnitaryLieAlgebra ι) :
    Matrix.specialUnitaryGroup ι ℂ :=
  ⟨NormedSpace.exp (X : Matrix ι ι ℂ), exp_mem_specialUnitaryGroup X.2.1 X.2.2⟩

@[simp]
theorem coe_expSpecialUnitary (X : specialUnitaryLieAlgebra ι) :
    ((expSpecialUnitary X : Matrix.specialUnitaryGroup ι ℂ) : Matrix ι ι ℂ) =
      NormedSpace.exp (X : Matrix ι ι ℂ) := by
  rfl

@[simp]
theorem expSpecialUnitary_zero : expSpecialUnitary (0 : specialUnitaryLieAlgebra ι) = 1 := by
  ext i j
  change (NormedSpace.exp (0 : Matrix ι ι ℂ)) i j = (1 : Matrix ι ι ℂ) i j
  rw [NormedSpace.exp_zero]

theorem expSpecialUnitary_neg (X : specialUnitaryLieAlgebra ι) :
    expSpecialUnitary (-X) = (expSpecialUnitary X)⁻¹ := by
  ext i j
  change (NormedSpace.exp (-(X : Matrix ι ι ℂ))) i j =
    (star (NormedSpace.exp (X : Matrix ι ι ℂ))) i j
  rw [NormedSpace.star_exp, skewAdjoint.mem_iff.mp X.2.1]

/-- The Lie exponential map `exp : 𝔰𝔲(d) → SU(d)` satisfies `dist (exp X) 1 ≤ ‖X‖`. -/
theorem dist_expSpecialUnitary_one_le (X : specialUnitaryLieAlgebra ι) :
    dist (expSpecialUnitary X) 1 ≤ ‖(X : Matrix ι ι ℂ)‖ := by
  rw [dist_specialUnitary_eq_norm_sub, coe_expSpecialUnitary, OneMemClass.coe_one]
  exact norm_exp_sub_one_le_of_mem_skewAdjoint X.2.1

/-- **Matrix logarithm on `SU(d)` near the identity**: every `Δ ∈ SU(d)` with
`dist Δ 1 < 4 / d` admits `Z ∈ 𝔰𝔲(d)` satisfying `expSpecialUnitary Z = Δ` and
`‖Z‖ ≤ (π / 2) * dist Δ 1`. -/
theorem exists_log_specialUnitary [Nonempty ι] (Δ : Matrix.specialUnitaryGroup ι ℂ)
    (hΔ : dist Δ 1 < 4 / (Fintype.card ι : ℝ)) :
    ∃ Z : specialUnitaryLieAlgebra ι,
      expSpecialUnitary Z = Δ ∧
      ‖(Z : Matrix ι ι ℂ)‖ ≤ (Real.pi / 2) * dist Δ 1 := by
  let R : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    Unitary.linearIsometryEquiv
      ⟨Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Δ : Matrix ι ι ℂ), Unitary.map_mem _ Δ.2.1⟩
  rcases R.exists_orthonormalBasis_eigenvectors with ⟨b, μ, ν, hunit, heig⟩
  let e : ι ≃ Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)) :=
    Fintype.equivOfCardEq (by simp [finrank_euclideanSpace])
  let b' : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := b.reindex e.symm
  let lam : ι → ℂ := fun j => (μ (e j) : ℂ) + Complex.I * (ν (e j) : ℂ)
  have hlam_norm : ∀ j, ‖lam j‖ = 1 := by
    intro j
    rw [Complex.norm_def, show lam j = (μ (e j) : ℂ) + (ν (e j) : ℂ) * Complex.I by
      simp only [lam]; ring, Complex.normSq_add_mul_I, hunit (e j), Real.sqrt_one]
  let Umat : Matrix ι ι ℂ := Matrix.of fun i j => (b' j).ofLp i
  have hU_mem : Umat ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff_orthonormal_cols]
    exact b'.orthonormal
  let U : Matrix.unitaryGroup ι ℂ := ⟨Umat, hU_mem⟩
  have hΔ_diag : (Δ : Matrix ι ι ℂ) =
      (U : Matrix ι ι ℂ) * Matrix.diagonal lam * star (U : Matrix ι ι ℂ) := by
    have hmul : (Δ : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) =
        (U : Matrix ι ι ℂ) * Matrix.diagonal lam := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      have hj := heig (e j)
      have hRi : (R (b (e j))).ofLp i = ((Δ : Matrix ι ι ℂ) *ᵥ (b (e j)).ofLp) i := rfl
      have hbi : b' j = b (e j) := by simp [b']
      have hcoord : ((Δ : Matrix ι ι ℂ) *ᵥ (b (e j)).ofLp) i = lam j * (b (e j)).ofLp i := by
        rw [← hRi, hj]
        simp [lam]
      change ∑ k : ι, (Δ : Matrix ι ι ℂ) i k * (b' j).ofLp k = (b' j).ofLp i * lam j
      rw [hbi]
      simpa only [Matrix.mulVec, dotProduct, mul_comm] using hcoord
    calc
      (Δ : Matrix ι ι ℂ) = (Δ : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ)) := by
        rw [U.2.2, Matrix.mul_one]
      _ = ((Δ : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) * star (U : Matrix ι ι ℂ) := by
        rw [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * Matrix.diagonal lam * star (U : Matrix ι ι ℂ) := by rw [hmul]
  let θ : ι → ℝ := fun j => Complex.arg (lam j)
  have hexp_θ : ∀ j, Complex.exp (Complex.I * (θ j : ℂ)) = lam j := by
    intro j
    have h := Complex.norm_mul_exp_arg_mul_I (lam j)
    rw [hlam_norm j, Complex.ofReal_one, one_mul, mul_comm (θ j : ℂ) Complex.I] at h
    exact h
  have hθ_abs : ∀ j, |θ j| ≤ Real.pi := by
    intro j
    exact abs_le.mpr ⟨le_of_lt (Complex.neg_pi_lt_arg _), Complex.arg_le_pi _⟩
  have hlam_sub : ∀ j, ‖lam j - 1‖ ≤ dist Δ 1 := by
    intro j
    rw [dist_specialUnitary_eq_norm_sub, OneMemClass.coe_one, hΔ_diag]
    have h1 : (1 : Matrix ι ι ℂ) =
        (U : Matrix ι ι ℂ) * Matrix.diagonal (fun _ => (1 : ℂ)) * star (U : Matrix ι ι ℂ) := by
      rw [Matrix.diagonal_one, Matrix.mul_one, U.2.2]
    conv_rhs => rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub, norm_unitary_conj,
      Matrix.l2_opNorm_diagonal]
    exact norm_le_pi_norm (fun k => lam k - 1) j
  have hθ_bound : ∀ j, |θ j| ≤ (Real.pi / 2) * dist Δ 1 := by
    intro j
    calc
      |θ j| ≤ (Real.pi / 2) * ‖Complex.exp (Complex.I * (θ j : ℂ)) - 1‖ :=
        abs_le_pi_div_two_mul_norm_exp_I_mul_sub_one (hθ_abs j)
      _ = (Real.pi / 2) * ‖lam j - 1‖ := by rw [hexp_θ j]
      _ ≤ (Real.pi / 2) * dist Δ 1 :=
        mul_le_mul_of_nonneg_left (hlam_sub j) (by positivity)
  have hsum_zero : ∑ j : ι, θ j = 0 := by
    have hdet : Complex.exp (Complex.I * ((∑ j : ι, θ j : ℝ) : ℂ)) = 1 := by
      have h1 : (Δ : Matrix ι ι ℂ).det = 1 := Δ.2.2
      rw [hΔ_diag, det_unitary_conj, Matrix.det_diagonal] at h1
      rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      simpa only [hexp_θ] using h1
    rcases Complex.exp_eq_one_iff.mp hdet with ⟨m, hm⟩
    have hm_real : ∑ j : ι, θ j = (m : ℝ) * (2 * Real.pi) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hEq : Complex.I * ((∑ j : ι, θ j : ℝ) : ℂ) =
          Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        rw [hm]
        simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]
        ring
      exact Complex.ofReal_injective (mul_left_cancel₀ hI hEq)
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_lt : |∑ j : ι, θ j| < 2 * Real.pi := by
      calc
        |∑ j : ι, θ j| ≤ ∑ j : ι, |θ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : ι, (Real.pi / 2) * dist Δ 1 := Finset.sum_le_sum fun j _ => hθ_bound j
        _ = (Fintype.card ι : ℝ) * ((Real.pi / 2) * dist Δ 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ < (Fintype.card ι : ℝ) * ((Real.pi / 2) * (4 / (Fintype.card ι : ℝ))) := by
            gcongr
        _ = 2 * Real.pi := by field_simp [hcard_pos.ne']; ring
    rw [hm_real, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hsum_lt
    have hm_abs : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hm_int : |m| < 1 := by exact_mod_cast hm_abs
    have hm_bounds := abs_lt.mp hm_int
    have hm_zero : m = 0 := by omega
    rw [hm_real, hm_zero, Int.cast_zero, zero_mul]
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun j => Complex.I * (θ j : ℂ))
  have hD_mem : D ∈ specialUnitaryLieAlgebra ι := by
    rw [mem_specialUnitaryLieAlgebra]
    refine ⟨?_, ?_⟩
    · rw [skewAdjoint.mem_iff]
      ext i j
      simp only [D, star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply,
        Matrix.neg_apply, Pi.star_apply, Complex.star_def]
      split_ifs <;> simp
    · rw [Matrix.trace_diagonal, ← Finset.mul_sum, ← Complex.ofReal_sum, hsum_zero,
        Complex.ofReal_zero, mul_zero]
  let Z : specialUnitaryLieAlgebra ι :=
    ⟨(U : Matrix ι ι ℂ) * D * star (U : Matrix ι ι ℂ),
      unitary_conj_mem_specialUnitaryLieAlgebra U hD_mem⟩
  refine ⟨Z, ?_, ?_⟩
  · apply Subtype.ext
    rw [coe_expSpecialUnitary]
    change NormedSpace.exp ((U : Matrix ι ι ℂ) * D * star (U : Matrix ι ι ℂ)) =
      (Δ : Matrix ι ι ℂ)
    rw [exp_unitary_conj, exp_diagonal_complex, hΔ_diag]
    congr 2
    ext i j
    simp only [Matrix.diagonal_apply, hexp_θ]
  · change ‖(U : Matrix ι ι ℂ) * D * star (U : Matrix ι ι ℂ)‖ ≤ (Real.pi / 2) * dist Δ 1
    rw [norm_unitary_conj, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hθ_bound j

/-! ### Balanced Lie algebra commutator decomposition in `𝔰𝔲(d)` -/

private def partialSum {d : ℕ} (lam : Fin d → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ k), lam j

private theorem partialSum_nonneg {d : ℕ} {lam : Fin d → ℝ} (hanti : Antitone lam)
    (hsum : ∑ j : Fin d, lam j = 0) (k : ℕ) :
    0 ≤ partialSum lam k := by
  by_cases hk : k < d
  · by_cases hval : 0 ≤ lam ⟨k, hk⟩
    · refine Finset.sum_nonneg fun j hj => ?_
      have hjk : j ≤ ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2
      exact hval.trans (hanti hjk)
    · have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ j.1 ≤ k), lam j ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        have hkj : (⟨k, hk⟩ : Fin d) ≤ j :=
          Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2)
        exact (hanti hkj).trans (le_of_lt (not_le.mp hval))
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.1 ≤ k) lam
      rw [hsum] at hpart
      rw [partialSum]
      linarith
  · have hfilt : Finset.univ.filter (fun j : Fin d => j.1 ≤ k) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [partialSum, hfilt, hsum]

private theorem partialSum_eq_zero_of_ge {d : ℕ} {lam : Fin d → ℝ}
    (hsum : ∑ j : Fin d, lam j = 0) {k : ℕ} (hk : d - 1 ≤ k) :
    partialSum lam k = 0 := by
  have hfilt : Finset.univ.filter (fun j : Fin d => j.1 ≤ k) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [partialSum, hfilt, hsum]

private theorem partialSum_le {d : ℕ} {lam : Fin d → ℝ} (hsum : ∑ j : Fin d, lam j = 0) (k : ℕ) :
    partialSum lam k ≤ ((d : ℝ) / 2) * ‖lam‖ := by
  let S₁ := Finset.univ.filter (fun j : Fin d => j.1 ≤ k)
  let S₂ := Finset.univ.filter (fun j : Fin d => ¬ j.1 ≤ k)
  have h1 : partialSum lam k ≤ (S₁.card : ℝ) * ‖lam‖ := by
    calc
      partialSum lam k ≤ ∑ j ∈ S₁, |lam j| := Finset.sum_le_sum fun j _ => le_abs_self _
      _ ≤ ∑ _j ∈ S₁, ‖lam‖ := Finset.sum_le_sum fun j _ => by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm lam j
      _ = (S₁.card : ℝ) * ‖lam‖ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.1 ≤ k) lam
  rw [hsum] at hpart
  have h2 : partialSum lam k ≤ (S₂.card : ℝ) * ‖lam‖ := by
    have hneg : partialSum lam k = ∑ j ∈ S₂, (-lam j) := by
      rw [Finset.sum_neg_distrib]
      linarith [show partialSum lam k = ∑ j ∈ S₁, lam j from rfl]
    calc
      partialSum lam k = ∑ j ∈ S₂, (-lam j) := hneg
      _ ≤ ∑ j ∈ S₂, |lam j| := Finset.sum_le_sum fun j _ => neg_le_abs _
      _ ≤ ∑ _j ∈ S₂, ‖lam‖ := Finset.sum_le_sum fun j _ => by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm lam j
      _ = (S₂.card : ℝ) * ‖lam‖ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : S₁.card + S₂.card = d := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
      (fun j : Fin d => j.1 ≤ k) (fun _ => (1 : ℕ))
    simpa [S₁, S₂] using h
  have hcardR : (S₁.card : ℝ) + (S₂.card : ℝ) = (d : ℝ) := by exact_mod_cast hcard
  have hmul : ((S₁.card : ℝ) + (S₂.card : ℝ)) * ‖lam‖ = (d : ℝ) * ‖lam‖ := by rw [hcardR]
  linarith

private theorem partialSum_diff {d : ℕ} (lam : Fin d → ℝ) (i : Fin d) :
    partialSum lam i.1 - (if i.1 = 0 then 0 else partialSum lam (i.1 - 1)) = lam i := by
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte, sub_zero, partialSum]
    have hfilt : Finset.univ.filter (fun j : Fin d => j.1 ≤ 0) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton]
  · simp only [hi, ↓reduceIte, partialSum]
    have hfilt : Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1) =
        insert i (Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 - 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : i ∉ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1 - 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hfilt, Finset.sum_insert hnotmem]
    ring

private def superdiag {d : ℕ} (a : ℕ → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if j.1 = i.1 + 1 then (a i.1 : ℂ) else 0

private theorem norm_superdiag_le {d : ℕ} (a : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ k, |a k| ≤ M) :
    ‖superdiag (d := d) a‖ ≤ M := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg v))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ i : Fin d,
      ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (superdiag a) v).ofLp i‖ ^ 2 ≤
        if h : i.1 + 1 < d then M ^ 2 * ‖v.ofLp ⟨i.1 + 1, h⟩‖ ^ 2 else 0 := by
    intro i
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, superdiag, Matrix.of_apply]
    by_cases h : i.1 + 1 < d
    · simp only [h, ↓reduceDIte]
      have hsum : (∑ j : Fin d, (if j.1 = i.1 + 1 then (a i.1 : ℂ) else 0) * v.ofLp j) =
          (a i.1 : ℂ) * v.ofLp ⟨i.1 + 1, h⟩ := by
        rw [Finset.sum_eq_single ⟨i.1 + 1, h⟩]
        · simp
        · intro j _ hj
          have hne : j.1 ≠ i.1 + 1 := fun heq => hj (Fin.ext heq)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsum, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (abs_nonneg _) hM).mpr (ha i.1)) (sq_nonneg _)
    · simp only [h, ↓reduceDIte]
      have hsum : (∑ j : Fin d, (if j.1 = i.1 + 1 then (a i.1 : ℂ) else 0) * v.ofLp j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : j.1 ≠ i.1 + 1 := by omega
        simp [hne]
      rw [hsum, norm_zero, zero_pow (by norm_num)]
  calc
    ∑ i : Fin d, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (superdiag a) v).ofLp i‖ ^ 2
      ≤ ∑ i : Fin d, (if h : i.1 + 1 < d then M ^ 2 * ‖v.ofLp ⟨i.1 + 1, h⟩‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ ≤ ∑ j : Fin d, M ^ 2 * ‖v.ofLp j‖ ^ 2 := by
        let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.1 + 1 < d)
        let T : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => 0 < j.1)
        have hsplit :
            (∑ i : Fin d, if h : i.1 + 1 < d then M ^ 2 * ‖v.ofLp ⟨i.1 + 1, h⟩‖ ^ 2 else 0) =
            ∑ i ∈ S, if h : i.1 + 1 < d then M ^ 2 * ‖v.ofLp ⟨i.1 + 1, h⟩‖ ^ 2 else 0 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          have hnot : ¬ i.1 + 1 < d := by simpa [S] using hi
          simp [hnot]
        rw [hsplit]
        have hbij :
            (∑ i ∈ S, if h : i.1 + 1 < d then M ^ 2 * ‖v.ofLp ⟨i.1 + 1, h⟩‖ ^ 2 else 0) =
            ∑ j ∈ T, M ^ 2 * ‖v.ofLp j‖ ^ 2 := by
          refine Finset.sum_nbij'
            (fun i : Fin d => if h : i.1 + 1 < d then ⟨i.1 + 1, h⟩ else i)
            (fun j : Fin d => if h : 0 < j.1 then ⟨j.1 - 1, by omega⟩ else j) ?_ ?_ ?_ ?_ ?_
          · intro i hi
            have hlt : i.1 + 1 < d := (Finset.mem_filter.mp hi).2
            simp [T, hlt]
          · intro j hj
            have hpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hpos, ↓reduceDIte]
            omega
          · intro i hi
            have hlt : i.1 + 1 < d := (Finset.mem_filter.mp hi).2
            ext
            simp [hlt]
          · intro j hj
            have hpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
            ext
            simp only [hpos, ↓reduceDIte]
            have hlt : j.1 - 1 + 1 < d := by omega
            simp only [hlt, ↓reduceDIte]
            omega
          · intro i hi
            have hlt : i.1 + 1 < d := (Finset.mem_filter.mp hi).2
            simp [hlt]
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = M ^ 2 * ∑ j : Fin d, ‖v.ofLp j‖ ^ 2 := by rw [← Finset.mul_sum]

private theorem superdiag_mul_conjTranspose {d : ℕ} (a : ℕ → ℝ) (ha_end : a (d - 1) = 0) :
    superdiag (d := d) a * (superdiag (d := d) a)ᴴ =
      Matrix.diagonal (fun i : Fin d => ((a i.1 ^ 2 : ℝ) : ℂ)) := by
  ext i l
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hil : i = l
  · subst hil
    simp only [↓reduceIte]
    by_cases hlt : i.1 + 1 < d
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hlt⟩]
      · simp [superdiag, Matrix.conjTranspose_apply, sq]
      · intro m _ hm
        have hne : m.1 ≠ i.1 + 1 := fun heq => hm (Fin.ext heq)
        simp [superdiag, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hi_end : i.1 = d - 1 := by omega
      rw [Finset.sum_eq_zero]
      · simp [hi_end, ha_end]
      · intro m _
        have hne : m.1 ≠ i.1 + 1 := by omega
        simp [superdiag, hne]
  · simp only [hil, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [superdiag, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h1 : m.1 = i.1 + 1
    · have h2 : ¬ i.1 + 1 = l.1 + 1 := fun heq => hil (Fin.ext (by omega))
      simp only [h1, h2, ↓reduceIte, star_zero, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

private theorem conjTranspose_mul_superdiag {d : ℕ} (a : ℕ → ℝ) :
    (superdiag (d := d) a)ᴴ * superdiag (d := d) a =
      Matrix.diagonal (fun i : Fin d => if i.1 = 0 then 0 else ((a (i.1 - 1) ^ 2 : ℝ) : ℂ)) := by
  ext i l
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hil : i = l
  · subst hil
    simp only [↓reduceIte]
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hne : i.1 ≠ m.1 + 1 := by omega
      simp [superdiag, Matrix.conjTranspose_apply, hne]
    · simp only [hi, ↓reduceIte]
      have hlt : i.1 - 1 < d := by omega
      rw [Finset.sum_eq_single ⟨i.1 - 1, hlt⟩]
      · have hcond : i.1 = (⟨i.1 - 1, hlt⟩ : Fin d).1 + 1 := by dsimp; omega
        have hite :
            (if i.1 = (⟨i.1 - 1, hlt⟩ : Fin d).1 + 1 then (a (⟨i.1 - 1, hlt⟩ : Fin d).1 : ℂ)
              else 0) = (a (i.1 - 1) : ℂ) := by
          rw [ite_eq_left_iff]
          intro hn
          exact absurd hcond hn
        simp only [superdiag, Matrix.conjTranspose_apply, Matrix.of_apply, hite,
          Complex.star_def, Complex.conj_ofReal, ← sq, Complex.ofReal_pow]
      · intro m _ hm
        have hne : ¬ i.1 = m.1 + 1 := fun heq => hm (Fin.ext (by change m.1 = i.1 - 1; omega))
        simp [superdiag, Matrix.conjTranspose_apply, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hil, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [superdiag, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h1 : i.1 = m.1 + 1
    · have h2 : ¬ l.1 = m.1 + 1 := fun heq => hil (Fin.ext (by omega))
      simp only [h1, h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, star_zero, zero_mul]

/-- **Balanced Lie algebra commutator decomposition in `𝔰𝔲(d)`**: every `Z ∈ 𝔰𝔲(d)` is an exact
Lie bracket `X * Y - Y * X = Z` of two elements `X, Y ∈ 𝔰𝔲(d)` satisfying
`‖X‖, ‖Y‖ ≤ √d * √‖Z‖`. -/
theorem exists_balanced_lie_commutator (Z : specialUnitaryLieAlgebra ι) :
    ∃ X Y : specialUnitaryLieAlgebra ι,
      (X : Matrix ι ι ℂ) * (Y : Matrix ι ι ℂ) - (Y : Matrix ι ι ℂ) * (X : Matrix ι ι ℂ) =
        (Z : Matrix ι ι ℂ) ∧
      ‖(X : Matrix ι ι ℂ)‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt ‖(Z : Matrix ι ι ℂ)‖ ∧
      ‖(Y : Matrix ι ι ℂ)‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt ‖(Z : Matrix ι ι ℂ)‖ := by
  rcases Z with ⟨Z, hZ_skew, hZ_tr⟩
  let d := Fintype.card ι
  let H : Matrix ι ι ℂ := (-Complex.I) • Z
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, ← star_eq_conjTranspose]
    simp only [H, star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      skewAdjoint.mem_iff.mp hZ_skew, smul_neg, neg_smul]
  let e : Fin d ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin d)
  let lam : Fin d → ℝ := hH.eigenvalues₀
  have hanti : Antitone lam := hH.eigenvalues₀_antitone
  have hZ_spec :
      Z = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i => Complex.I * (lam (e.symm i) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hZeq : Z = Complex.I • H := by
      simp only [H, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [hZeq]
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hlam_sum : ∑ j : Fin d, lam j = 0 := by
    have htr : Z.trace = Complex.I * ((∑ j : Fin d, lam j : ℝ) : ℂ) := by
      rw [hZ_spec, trace_unitary_conj, Matrix.trace_diagonal, ← Finset.mul_sum,
        ← Complex.ofReal_sum]
      congr 2
      exact Fintype.sum_equiv e.symm (fun i => lam (e.symm i)) lam (fun _ => rfl)
    rw [hZ_tr] at htr
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h0 : ((∑ j : Fin d, lam j : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp htr.symm).resolve_left hI
    exact Complex.ofReal_injective h0
  have hlam_norm : ‖lam‖ = ‖Z‖ := by
    rw [hZ_spec, norm_unitary_conj, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      have h := norm_le_pi_norm (fun i => Complex.I * (lam (e.symm i) : ℂ)) (e j)
      simpa only [Equiv.symm_apply_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        using h
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real] using
        norm_le_pi_norm lam (e.symm i)
  let a : ℕ → ℝ := fun k => Real.sqrt (partialSum lam k / 2)
  have ha_sq : ∀ k, a k ^ 2 = partialSum lam k / 2 := fun k =>
    Real.sq_sqrt (div_nonneg (partialSum_nonneg hanti hlam_sum k) (by norm_num))
  have ha_end : a (d - 1) = 0 := by
    simp [a, partialSum_eq_zero_of_ge hlam_sum le_rfl]
  have ha_bound : ∀ k, |a k| ≤ (Real.sqrt (d : ℝ) / 2) * Real.sqrt ‖Z‖ := by
    intro k
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hps := partialSum_le hlam_sum k
    rw [hlam_norm] at hps
    have hle : partialSum lam k / 2 ≤ ((d : ℝ) / 4) * ‖Z‖ := by linarith
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc
      Real.sqrt (partialSum lam k / 2) ≤ Real.sqrt (((d : ℝ) / 4) * ‖Z‖) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt ((d : ℝ) / 4) * Real.sqrt ‖Z‖ := Real.sqrt_mul (by positivity) _
      _ = (Real.sqrt (d : ℝ) / 2) * Real.sqrt ‖Z‖ := by
          rw [Real.sqrt_div (Nat.cast_nonneg d), hsqrt4]
  let A : Matrix (Fin d) (Fin d) ℂ := superdiag a
  let X₀ : Matrix (Fin d) (Fin d) ℂ := A - Aᴴ
  let Y₀ : Matrix (Fin d) (Fin d) ℂ := Complex.I • (A + Aᴴ)
  have hX₀_skew : X₀ ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ) := by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose]
    simp [X₀]
  have hY₀_skew : Y₀ ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ) := by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose]
    simp [Y₀]
  have hA_diag : ∀ i : Fin d, A i i = 0 := by
    intro i
    simp [A, superdiag]
  have hX₀_tr : X₀.trace = 0 := by
    simp [X₀, Matrix.trace, Matrix.diag, hA_diag]
  have hY₀_tr : Y₀.trace = 0 := by
    simp [Y₀, Matrix.trace, Matrix.diag, hA_diag]
  have hcomm₀ : X₀ * Y₀ - Y₀ * X₀ = Matrix.diagonal (fun j : Fin d => Complex.I * (lam j : ℂ)) := by
    have halg : X₀ * Y₀ - Y₀ * X₀ = (2 * Complex.I) • (A * Aᴴ - Aᴴ * A) := by
      simp only [X₀, Y₀, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      have hmid : (A - Aᴴ) * (A + Aᴴ) - (A + Aᴴ) * (A - Aᴴ) = (2 : ℂ) • (A * Aᴴ - Aᴴ * A) := by
        rw [two_smul]
        noncomm_ring
      rw [hmid, smul_smul, mul_comm]
    rw [halg, superdiag_mul_conjTranspose a ha_end, conjTranspose_mul_superdiag a,
      Matrix.diagonal_sub, ← Matrix.diagonal_smul]
    congr 1
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    have hdiff := partialSum_diff lam j
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte, sub_zero] at hdiff ⊢
      rw [ha_sq 0]
      have hcast : ((partialSum lam 0 / 2 : ℝ) : ℂ) = (partialSum lam 0 : ℂ) / 2 := by
        push_cast; ring
      rw [hcast, hdiff]
      ring
    · simp only [hj, ↓reduceIte] at hdiff ⊢
      rw [ha_sq j.1, ha_sq (j.1 - 1)]
      have hcast :
          ((partialSum lam j.1 / 2 : ℝ) : ℂ) - ((partialSum lam (j.1 - 1) / 2 : ℝ) : ℂ) =
          ((partialSum lam j.1 - partialSum lam (j.1 - 1) : ℝ) : ℂ) / 2 := by
        push_cast; ring
      rw [hcast, hdiff]
      ring
  have hA_norm : ‖A‖ ≤ (Real.sqrt (d : ℝ) / 2) * Real.sqrt ‖Z‖ :=
    norm_superdiag_le a (by positivity) ha_bound
  have hX₀_norm : ‖X₀‖ ≤ Real.sqrt (d : ℝ) * Real.sqrt ‖Z‖ := by
    calc
      ‖A - Aᴴ‖ ≤ ‖A‖ + ‖Aᴴ‖ := norm_sub_le _ _
      _ = ‖A‖ + ‖A‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ 2 * ((Real.sqrt (d : ℝ) / 2) * Real.sqrt ‖Z‖) := by linarith
      _ = Real.sqrt (d : ℝ) * Real.sqrt ‖Z‖ := by ring
  have hY₀_norm : ‖Y₀‖ ≤ Real.sqrt (d : ℝ) * Real.sqrt ‖Z‖ := by
    rw [show ‖Y₀‖ = ‖Complex.I‖ * ‖A + Aᴴ‖ from norm_smul _ _, Complex.norm_I, one_mul]
    calc
      ‖A + Aᴴ‖ ≤ ‖A‖ + ‖Aᴴ‖ := norm_add_le _ _
      _ = ‖A‖ + ‖A‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ 2 * ((Real.sqrt (d : ℝ) / 2) * Real.sqrt ‖Z‖) := by linarith
      _ = Real.sqrt (d : ℝ) * Real.sqrt ‖Z‖ := by ring
  let reindex : Matrix (Fin d) (Fin d) ℂ → Matrix ι ι ℂ := fun M => M.submatrix e.symm e.symm
  have hreindex_norm : ∀ M : Matrix (Fin d) (Fin d) ℂ, ‖reindex M‖ = ‖M‖ := by
    intro M
    refine le_antisymm ?_ ?_
    · rw [Matrix.cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v => ?_
      let v' : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (v.ofLp ∘ e)
      have hv' : ‖v'‖ = ‖v‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        exact Fintype.sum_equiv e (fun j => ‖v.ofLp (e j)‖ ^ 2) (fun i => ‖v.ofLp i‖ ^ 2)
          (fun _ => rfl)
      have hMv : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (reindex M) v‖ =
          ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M v'‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        refine Fintype.sum_equiv e.symm _ _ fun i => ?_
        congr 2
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, reindex,
          Matrix.submatrix_apply, v', Function.comp_apply]
        exact Fintype.sum_equiv e.symm _ _ fun k => by simp
      rw [hMv, ← hv']
      exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M).le_opNorm v'
    · rw [Matrix.cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (reindex M)) fun v => ?_
      let v' : EuclideanSpace ℂ ι := WithLp.toLp 2 (v.ofLp ∘ e.symm)
      have hv' : ‖v'‖ = ‖v‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        exact Fintype.sum_equiv e.symm (fun i => ‖v.ofLp (e.symm i)‖ ^ 2)
          (fun j => ‖v.ofLp j‖ ^ 2) (fun _ => rfl)
      have hMv : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M v‖ =
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (reindex M) v'‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        refine Fintype.sum_equiv e _ _ fun j => ?_
        congr 2
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, reindex,
          Matrix.submatrix_apply, v', Function.comp_apply, Equiv.symm_apply_apply]
        exact Fintype.sum_equiv e _ _ fun k => by simp
      rw [hMv, ← hv']
      exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (reindex M)).le_opNorm v'
  let U : Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary
  let X : Matrix ι ι ℂ := (U : Matrix ι ι ℂ) * reindex X₀ * star (U : Matrix ι ι ℂ)
  let Y : Matrix ι ι ℂ := (U : Matrix ι ι ℂ) * reindex Y₀ * star (U : Matrix ι ι ℂ)
  have hX_mem : X ∈ specialUnitaryLieAlgebra ι := by
    refine unitary_conj_mem_specialUnitaryLieAlgebra U ⟨?_, ?_⟩
    · rw [skewAdjoint.mem_iff]
      ext i j
      have h0 : X₀ᴴ (e.symm i) (e.symm j) = (-X₀) (e.symm i) (e.symm j) :=
        congrFun (congrFun ((star_eq_conjTranspose (M := X₀)).symm.trans
          (skewAdjoint.mem_iff.mp hX₀_skew)) (e.symm i)) (e.symm j)
      simpa [reindex, Matrix.submatrix_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply]
        using h0
    · calc
        (reindex X₀).trace = X₀.trace := Fintype.sum_equiv e.symm _ _ fun _ => rfl
        _ = 0 := hX₀_tr
  have hY_mem : Y ∈ specialUnitaryLieAlgebra ι := by
    refine unitary_conj_mem_specialUnitaryLieAlgebra U ⟨?_, ?_⟩
    · rw [skewAdjoint.mem_iff]
      ext i j
      have h0 : Y₀ᴴ (e.symm i) (e.symm j) = (-Y₀) (e.symm i) (e.symm j) :=
        congrFun (congrFun ((star_eq_conjTranspose (M := Y₀)).symm.trans
          (skewAdjoint.mem_iff.mp hY₀_skew)) (e.symm i)) (e.symm j)
      simpa [reindex, Matrix.submatrix_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply]
        using h0
    · calc
        (reindex Y₀).trace = Y₀.trace := Fintype.sum_equiv e.symm _ _ fun _ => rfl
        _ = 0 := hY₀_tr
  refine ⟨⟨X, hX_mem⟩, ⟨Y, hY_mem⟩, ?_, ?_, ?_⟩
  · have hXY : X * Y - Y * X =
        (U : Matrix ι ι ℂ) * (reindex X₀ * reindex Y₀ - reindex Y₀ * reindex X₀) *
          star (U : Matrix ι ι ℂ) := by
      have hU1 : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := U.2.1
      calc
        X * Y - Y * X
          = (U : Matrix ι ι ℂ) * reindex X₀ * (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) *
              reindex Y₀ * star (U : Matrix ι ι ℂ) -
            (U : Matrix ι ι ℂ) * reindex Y₀ * (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) *
              reindex X₀ * star (U : Matrix ι ι ℂ) := by
            simp only [X, Y, mul_assoc]
        _ = (U : Matrix ι ι ℂ) * (reindex X₀ * reindex Y₀ - reindex Y₀ * reindex X₀) *
              star (U : Matrix ι ι ℂ) := by
            rw [hU1, Matrix.mul_one, Matrix.mul_one]
            noncomm_ring
    rw [hXY]
    dsimp only [reindex]
    rw [Matrix.submatrix_mul_equiv X₀ Y₀ e.symm e.symm e.symm,
      Matrix.submatrix_mul_equiv Y₀ X₀ e.symm e.symm e.symm]
    have hsub : (X₀ * Y₀).submatrix e.symm e.symm - (Y₀ * X₀).submatrix e.symm e.symm =
        (X₀ * Y₀ - Y₀ * X₀).submatrix e.symm e.symm := rfl
    rw [hsub, hcomm₀, hZ_spec]
    congr 2
    ext i j
    simp [Matrix.submatrix_apply, Matrix.diagonal_apply]
  · rw [norm_unitary_conj, hreindex_norm]
    exact hX₀_norm
  · rw [norm_unitary_conj, hreindex_norm]
    exact hY₀_norm

/-- **Balanced approximate group commutator in `SU(d)`**: every `Δ ∈ SU(d)` with
`dist Δ 1 ≤ 1 / (8 * d)` admits `V, W ∈ SU(d)` at distance `≤ √(2 d) * √(dist Δ 1)` from `1`
whose commutator `[V, W]` approximates `Δ` to error `16 * (2 d)^(3/2) * (dist Δ 1)^(3/2)`. -/
theorem exists_balanced_group_commutator [Nonempty ι] (Δ : Matrix.specialUnitaryGroup ι ℂ)
    (hΔ : dist Δ 1 ≤ 1 / (8 * (Fintype.card ι : ℝ))) :
    ∃ V W : Matrix.specialUnitaryGroup ι ℂ,
      dist V 1 ≤ Real.sqrt (2 * (Fintype.card ι : ℝ)) * Real.sqrt (dist Δ 1) ∧
      dist W 1 ≤ Real.sqrt (2 * (Fintype.card ι : ℝ)) * Real.sqrt (dist Δ 1) ∧
      dist ⁅V, W⁆ Δ ≤
        16 * (2 * (Fintype.card ι : ℝ)) ^ ((3 : ℝ) / 2) * (dist Δ 1) ^ ((3 : ℝ) / 2) := by
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hΔ_lt : dist Δ 1 < 4 / d := by
    calc
      dist Δ 1 ≤ 1 / (8 * d) := hΔ
      _ < 4 / d := by
        rw [div_lt_div_iff₀ (by positivity) hd_pos]
        nlinarith
  rcases exists_log_specialUnitary Δ hΔ_lt with ⟨Z, hZ_exp, hZ_norm⟩
  have hZ_le_two : ‖(Z : Matrix ι ι ℂ)‖ ≤ 2 * dist Δ 1 := by
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    exact hZ_norm.trans (mul_le_mul_of_nonneg_right hpi dist_nonneg)
  rcases exists_balanced_lie_commutator Z with ⟨X, Y, hXY, hX_norm, hY_norm⟩
  let r : ℝ := Real.sqrt (2 * d) * Real.sqrt (dist Δ 1)
  have hXr : ‖(X : Matrix ι ι ℂ)‖ ≤ r := by
    calc
      ‖(X : Matrix ι ι ℂ)‖ ≤ Real.sqrt d * Real.sqrt ‖(Z : Matrix ι ι ℂ)‖ := hX_norm
      _ ≤ Real.sqrt d * Real.sqrt (2 * dist Δ 1) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hZ_le_two) (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * d) * Real.sqrt (dist Δ 1) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          ring
  have hYr : ‖(Y : Matrix ι ι ℂ)‖ ≤ r := by
    calc
      ‖(Y : Matrix ι ι ℂ)‖ ≤ Real.sqrt d * Real.sqrt ‖(Z : Matrix ι ι ℂ)‖ := hY_norm
      _ ≤ Real.sqrt d * Real.sqrt (2 * dist Δ 1) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hZ_le_two) (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * d) * Real.sqrt (dist Δ 1) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          ring
  have hr_le : r ≤ 1 / 2 := by
    have hr_sq : r ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have h1 : r ^ 2 = (2 * d) * dist Δ 1 := by
        simp only [r, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * d),
          Real.sq_sqrt dist_nonneg]
      rw [h1]
      calc
        (2 * d) * dist Δ 1 ≤ (2 * d) * (1 / (8 * d)) :=
          mul_le_mul_of_nonneg_left hΔ (by positivity)
        _ = (1 / 2 : ℝ) ^ 2 := by field_simp [hd_pos.ne']; ring
    exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hr_sq
  let V : Matrix.specialUnitaryGroup ι ℂ := expSpecialUnitary X
  let W : Matrix.specialUnitaryGroup ι ℂ := expSpecialUnitary Y
  refine ⟨V, W, (dist_expSpecialUnitary_one_le X).trans hXr,
    (dist_expSpecialUnitary_one_le Y).trans hYr, ?_⟩
  rw [dist_specialUnitary_eq_norm_sub]
  have hVinv :
      ((V⁻¹ : Matrix.specialUnitaryGroup ι ℂ) : Matrix ι ι ℂ) =
        NormedSpace.exp (-(X : Matrix ι ι ℂ)) := by
    rw [show V⁻¹ = expSpecialUnitary (-X) from (expSpecialUnitary_neg X).symm,
      coe_expSpecialUnitary]
    rfl
  have hWinv :
      ((W⁻¹ : Matrix.specialUnitaryGroup ι ℂ) : Matrix ι ι ℂ) =
        NormedSpace.exp (-(Y : Matrix ι ι ℂ)) := by
    rw [show W⁻¹ = expSpecialUnitary (-Y) from (expSpecialUnitary_neg Y).symm,
      coe_expSpecialUnitary]
    rfl
  have hcoe_comm : ((⁅V, W⁆ : Matrix.specialUnitaryGroup ι ℂ) : Matrix ι ι ℂ) =
      NormedSpace.exp (X : Matrix ι ι ℂ) * NormedSpace.exp (Y : Matrix ι ι ℂ) *
        NormedSpace.exp (-(X : Matrix ι ι ℂ)) * NormedSpace.exp (-(Y : Matrix ι ι ℂ)) := by
    simp only [commutatorElement_def, Submonoid.coe_mul, hVinv, hWinv, V, W, coe_expSpecialUnitary]
  have hΔ_eq : (Δ : Matrix ι ι ℂ) =
      NormedSpace.exp ((X : Matrix ι ι ℂ) * (Y : Matrix ι ι ℂ) -
        (Y : Matrix ι ι ℂ) * (X : Matrix ι ι ℂ)) := by
    rw [hXY, ← coe_expSpecialUnitary, hZ_exp]
  rw [hcoe_comm, hΔ_eq]
  have hbch := norm_exp_commutator_sub_exp_lie_le X.2.1 Y.2.1 (hXr.trans hr_le) (hYr.trans hr_le)
  have hr3 : 8 * ‖(X : Matrix ι ι ℂ)‖ * ‖(Y : Matrix ι ι ℂ)‖ *
      (‖(X : Matrix ι ι ℂ)‖ + ‖(Y : Matrix ι ι ℂ)‖) ≤ 16 * r ^ 3 := by
    have h1 : ‖(X : Matrix ι ι ℂ)‖ * ‖(Y : Matrix ι ι ℂ)‖ ≤ r * r :=
      mul_le_mul hXr hYr (norm_nonneg _) (by positivity)
    have h2 : ‖(X : Matrix ι ι ℂ)‖ + ‖(Y : Matrix ι ι ℂ)‖ ≤ 2 * r := by linarith
    have h3 : ‖(X : Matrix ι ι ℂ)‖ * ‖(Y : Matrix ι ι ℂ)‖ *
        (‖(X : Matrix ι ι ℂ)‖ + ‖(Y : Matrix ι ι ℂ)‖) ≤ (r * r) * (2 * r) :=
      mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    linarith
  have hr3_eq : r ^ 3 = (2 * d) ^ ((3 : ℝ) / 2) * (dist Δ 1) ^ ((3 : ℝ) / 2) := by
    have hpow : ∀ x : ℝ, 0 ≤ x → Real.sqrt x ^ 3 = x ^ ((3 : ℝ) / 2) := by
      intro x hx
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
    simp only [r, mul_pow, hpow (2 * d) (by positivity), hpow (dist Δ 1) dist_nonneg]
  calc
    ‖NormedSpace.exp (X : Matrix ι ι ℂ) * NormedSpace.exp (Y : Matrix ι ι ℂ) *
        NormedSpace.exp (-(X : Matrix ι ι ℂ)) * NormedSpace.exp (-(Y : Matrix ι ι ℂ)) -
        NormedSpace.exp ((X : Matrix ι ι ℂ) * (Y : Matrix ι ι ℂ) -
          (Y : Matrix ι ι ℂ) * (X : Matrix ι ι ℂ))‖
      ≤ 8 * ‖(X : Matrix ι ι ℂ)‖ * ‖(Y : Matrix ι ι ℂ)‖ *
          (‖(X : Matrix ι ι ℂ)‖ + ‖(Y : Matrix ι ι ℂ)‖) := hbch
    _ ≤ 16 * r ^ 3 := hr3
    _ = 16 * (2 * d) ^ ((3 : ℝ) / 2) * (dist Δ 1) ^ ((3 : ℝ) / 2) := by rw [hr3_eq]; ring

end LieAndLog

end Cslib.Quantum.Synthesis
