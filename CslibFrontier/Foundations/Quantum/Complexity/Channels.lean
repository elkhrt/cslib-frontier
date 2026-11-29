/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-dimensional quantum channels and Choi–Kraus–Stinespring theory

This module develops finite-dimensional quantum superoperators and completely positive
trace-preserving (`CPTP`) channels on top of `Cslib.Quantum.IsDensityMatrix`, `partialTraceLeft`,
`partialTraceRight`, and `traceDistance`.

## Main definitions

* `Cslib.Quantum.maximallyMixed`: the normalized maximally mixed density operator `|ι|⁻¹ • 1`.
* `Cslib.Quantum.tensorId`, `Cslib.Quantum.idTensor`: tensor extensions `Φ ⊗ id` and `id ⊗ Φ`
  of a linear superoperator.
* `Cslib.Quantum.choiMatrix`: the unnormalized Choi–Jamiołkowski matrix of a superoperator.
* `Cslib.Quantum.krausMap`: the superoperator `X ↦ ∑ j, K j * X * (K j)ᴴ` of a Kraus family.
* `Cslib.Quantum.IsCompletelyPositive`, `Cslib.Quantum.IsTracePreserving`,
  `Cslib.Quantum.IsHermiticityPreserving`: structural predicates on linear superoperators.
* `Cslib.Quantum.adjointMap`: the Heisenberg-picture Hilbert–Schmidt adjoint of a superoperator.
* `Cslib.Quantum.QuantumChannel`: bundled finite-dimensional CPTP channel, with constructors
  `id`, `comp`, `ofKraus`, `ofIsometry`, `ofUnitary`, `partialTraceLeft`, `partialTraceRight`,
  `tensorId`, `idTensor`, and `const`.

## Main results

* `Cslib.Quantum.re_trace_mul_le_mul_traceNorm`: matrix Hölder inequality pairing a Hermitian
  operator with an operator bounded in Loewner order by `±R • 1`.
* `Cslib.Quantum.isCompletelyPositive_iff_choiMatrix_posSemidef` and
  `Cslib.Quantum.isCompletelyPositive_iff_exists_kraus`: the Choi–Kraus equivalence between
  complete positivity, Choi matrix positivity, and Kraus decompositions.
* `Cslib.Quantum.isTracePreserving_iff_partialTraceLeft_choiMatrix`: trace preservation via
  the partial trace of the Choi matrix.
* `Cslib.Quantum.QuantumChannel.exists_stinespring`: Stinespring dilation of a CPTP channel.
* `Cslib.Quantum.QuantumChannel.traceNorm_le` and
  `Cslib.Quantum.QuantumChannel.traceDistance_le`: trace-norm contractivity and data processing
  under arbitrary CPTP channels.
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Density-matrix combinators and matrix Hölder duality -/

section DensityHelpers

variable {ι κ : Type*}

/-- The **maximally mixed state** `|ι|⁻¹ • 1` on `ℂ^ι`. -/
@[expose] noncomputable def maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ :=
  ((Fintype.card ι : ℝ)⁻¹ : ℂ) • (1 : Matrix ι ι ℂ)

/-- On any nonempty finite register, the maximally mixed matrix is a density matrix. -/
theorem isDensityMatrix_maximallyMixed [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsDensityMatrix (maximallyMixed ι) := by
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℂ) ≤ ((Fintype.card ι : ℝ)⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv]
      exact RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact PosSemidef.one.smul hpos
  · rw [maximallyMixed, trace_smul, trace_one, smul_eq_mul]
    have hne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Complex.ofReal_natCast]
    exact inv_mul_cancel₀ hne

/-- Any convex combination of density matrices is a density matrix. -/
theorem IsDensityMatrix.convex_sum [Fintype ι] {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hsum : ∑ a ∈ s, w a = 1) (ρ : α → Matrix ι ι ℂ)
    (hρ : ∀ a ∈ s, IsDensityMatrix (ρ a)) :
    IsDensityMatrix (∑ a ∈ s, w a • ρ a) := by
  refine ⟨posSemidef_sum s fun a ha => (hρ a ha).posSemidef.smul (hw a ha), ?_⟩
  rw [trace_sum]
  have hterm : ∑ a ∈ s, (w a • ρ a).trace = ∑ a ∈ s, (w a : ℂ) := by
    refine sum_congr rfl fun a ha => ?_
    rw [trace_smul, (hρ a ha).trace_eq_one, Complex.real_smul, mul_one]
  rw [hterm, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

/-- The Kronecker product of two density matrices is a density matrix. -/
theorem IsDensityMatrix.kronecker [Fintype ι] [Fintype κ] {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (ρ ⊗ₖ σ) := by
  refine ⟨hρ.posSemidef.kronecker hσ.posSemidef, ?_⟩
  rw [← trace_partialTraceLeft, partialTraceLeft_kronecker, hρ.trace_eq_one, one_smul,
    hσ.trace_eq_one]

/-- The real trace pairing of a positive semidefinite matrix with an operator bounded above by
`c • 1` is at most `c * Tr(ρ)`. -/
theorem re_trace_mul_le_of_le_smul_one [Fintype ι] [DecidableEq ι] {ρ A : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) {c : ℝ} (hA : A ≤ c • (1 : Matrix ι ι ℂ)) :
    (ρ * A).trace.re ≤ c * ρ.trace.re := by
  have hdiff : (c • (1 : Matrix ι ι ℂ) - A).PosSemidef := Matrix.le_iff.mp hA
  have hnn := (Complex.nonneg_iff.mp (hρ.trace_mul_nonneg hdiff)).1
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.mul_one, trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hnn
  linarith

/-- The real trace pairing of a positive semidefinite matrix with an operator bounded below by
`c • 1` is at least `c * Tr(ρ)`. -/
theorem smul_one_le_re_trace_mul [Fintype ι] [DecidableEq ι] {ρ A : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) {c : ℝ} (hA : c • (1 : Matrix ι ι ℂ) ≤ A) :
    c * ρ.trace.re ≤ (ρ * A).trace.re := by
  have hdiff : (A - c • (1 : Matrix ι ι ℂ)).PosSemidef := Matrix.le_iff.mp hA
  have hnn := (Complex.nonneg_iff.mp (hρ.trace_mul_nonneg hdiff)).1
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.mul_one, trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hnn
  linarith

/-- Monotonicity of the real trace pairing with a positive semidefinite matrix in the Loewner
order. -/
theorem re_trace_mul_mono_right [Fintype ι] {ρ A B : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hAB : A ≤ B) :
    (ρ * A).trace.re ≤ (ρ * B).trace.re := by
  have hnn := (Complex.nonneg_iff.mp (hρ.trace_mul_nonneg (Matrix.le_iff.mp hAB))).1
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at hnn
  linarith

/-- Every density matrix has trace norm equal to `1`. -/
theorem IsDensityMatrix.traceNorm_eq_one [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : ρ.traceNorm = 1 := by
  rw [hρ.posSemidef.isHermitian.traceNorm_eq_sum_abs_eigenvalues]
  have habs : ∑ a, |hρ.posSemidef.isHermitian.eigenvalues a| =
      ∑ a, hρ.posSemidef.isHermitian.eigenvalues a :=
    Finset.sum_congr rfl fun a _ => abs_of_nonneg (hρ.posSemidef.eigenvalues_nonneg a)
  rw [habs]
  have h := congrArg Complex.re hρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
  rw [hρ.trace_eq_one, Complex.one_re, Complex.re_sum] at h
  have hre : (∑ i, (RCLike.ofReal (K := ℂ) (hρ.posSemidef.isHermitian.eigenvalues i)).re) =
      ∑ i, hρ.posSemidef.isHermitian.eigenvalues i :=
    Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
  rw [hre] at h
  exact h.symm

/-- **Matrix Hölder inequality (trace-norm / spectral-bound duality)**: if `Δ` is Hermitian and
`-R • 1 ≤ X ≤ R • 1` in the Loewner order, then `Re(Tr(Δ X)) ≤ R * ‖Δ‖₁`. -/
theorem re_trace_mul_le_mul_traceNorm [Fintype ι] [DecidableEq ι] {Δ X : Matrix ι ι ℂ}
    (hΔ : Δ.IsHermitian) {R : ℝ} (hlo : -(R • (1 : Matrix ι ι ℂ)) ≤ X)
    (hhi : X ≤ R • (1 : Matrix ι ι ℂ)) :
    (Δ * X).trace.re ≤ R * Δ.traceNorm := by
  let U : Matrix ι ι ℂ := (hΔ.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hΔ.eigenvalues)
  let Y : Matrix ι ι ℂ := Uᴴ * X * U
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hΔ.eigenvectorUnitary
  have hΔeq : Δ = U * D * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, U, D] using
      hΔ.spectral_theorem
  have htr : (Δ * X).trace = (D * Y).trace := by
    rw [hΔeq]
    calc
      (U * D * Uᴴ * X).trace = (U * (D * Uᴴ * X)).trace := by
        simp only [Matrix.mul_assoc]
      _ = (D * Uᴴ * X * U).trace := by
        rw [Matrix.trace_mul_comm U]
      _ = (D * Y).trace := by simp only [Y, Matrix.mul_assoc]
  have hYhi : Y ≤ R • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.le_iff]
    have h1 : (R • (1 : Matrix ι ι ℂ) - X).PosSemidef := Matrix.le_iff.mp hhi
    have h2 := h1.conjTranspose_mul_mul_same U
    have heq : Uᴴ * (R • (1 : Matrix ι ι ℂ) - X) * U = R • (1 : Matrix ι ι ℂ) - Y := by
      simp only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hUU]
    rwa [heq] at h2
  have hYlo : -(R • (1 : Matrix ι ι ℂ)) ≤ Y := by
    rw [Matrix.le_iff]
    have h1 : (X - -(R • (1 : Matrix ι ι ℂ))).PosSemidef := Matrix.le_iff.mp hlo
    have h2 := h1.conjTranspose_mul_mul_same U
    have heq : Uᴴ * (X - -(R • (1 : Matrix ι ι ℂ))) * U = Y - -(R • (1 : Matrix ι ι ℂ)) := by
      simp only [Y, sub_neg_eq_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hUU]
    rwa [heq] at h2
  have hdiag (i : ι) : |(Y i i).re| ≤ R := by
    have hq (M : Matrix ι ι ℂ) :
        star (Pi.single i (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single i (1 : ℂ)) = M i i := by
      simp [mulVec, dotProduct, Pi.single_apply]
    have h1 := (Complex.nonneg_iff.mp
      ((Matrix.le_iff.mp hYhi).dotProduct_mulVec_nonneg (Pi.single i (1 : ℂ)))).1
    have h2 := (Complex.nonneg_iff.mp
      ((Matrix.le_iff.mp hYlo).dotProduct_mulVec_nonneg (Pi.single i (1 : ℂ)))).1
    rw [hq] at h1 h2
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Complex.sub_re, Complex.neg_re, Complex.real_smul, mul_one, Complex.ofReal_re] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hDY : (D * Y).trace.re = ∑ i, hΔ.eigenvalues i * (Y i i).re := by
    rw [Matrix.trace, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, diagonal_mul]
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [htr, hDY, hΔ.traceNorm_eq_sum_abs_eigenvalues, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    hΔ.eigenvalues i * (Y i i).re ≤ |hΔ.eigenvalues i * (Y i i).re| := le_abs_self _
    _ = |hΔ.eigenvalues i| * |(Y i i).re| := abs_mul _ _
    _ ≤ |hΔ.eigenvalues i| * R :=
      mul_le_mul_of_nonneg_left (hdiag i) (abs_nonneg _)
    _ = R * |hΔ.eigenvalues i| := mul_comm _ _

end DensityHelpers

/-! ### Superoperators, tensor extensions, Choi matrix, and Kraus decompositions -/

section Superoperators

variable {ι κ γ α : Type*}

/-- The trace of a single-entry unit matrix `Matrix.single i j 1`. -/
theorem trace_single_one [Fintype ι] [DecidableEq ι] (i j : ι) :
    (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
  rw [Matrix.trace]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
    simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun a _ => by
      simp only [diag_apply, Matrix.single_apply]
      split_ifs with h1
      · exact (h (h1.1.trans h1.2.symm)).elim
      · rfl

/-- Expand any finite matrix in the matrix-unit basis `Matrix.single i j 1`. -/
theorem matrix_eq_sum_single [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    X = ∑ i : ι, ∑ j : ι, X i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single a
    (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hi]) (by simp)]
  rw [Finset.sum_eq_single b (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- The **right tensor extension** `Φ ⊗ id_α` of a linear superoperator `Φ`. -/
@[expose] noncomputable def tensorId (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (α : Type*) :
    Matrix (ι × α) (ι × α) ℂ →ₗ[ℂ] Matrix (κ × α) (κ × α) ℂ where
  toFun X := Matrix.of fun p q => Φ (Matrix.of fun i₁ i₂ => X (i₁, p.2) (i₂, q.2)) p.1 q.1
  map_add' X Y := by
    ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
    have hfun : (Matrix.of fun i₁ i₂ => (X + Y) (i₁, a₁) (i₂, a₂)) =
        (Matrix.of fun i₁ i₂ => X (i₁, a₁) (i₂, a₂)) +
        (Matrix.of fun i₁ i₂ => Y (i₁, a₁) (i₂, a₂)) := rfl
    change Φ (Matrix.of fun i₁ i₂ => (X + Y) (i₁, a₁) (i₂, a₂)) k₁ k₂ =
      Φ (Matrix.of fun i₁ i₂ => X (i₁, a₁) (i₂, a₂)) k₁ k₂ +
      Φ (Matrix.of fun i₁ i₂ => Y (i₁, a₁) (i₂, a₂)) k₁ k₂
    rw [hfun, map_add, Matrix.add_apply]
  map_smul' c X := by
    ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
    have hfun : (Matrix.of fun i₁ i₂ => (c • X) (i₁, a₁) (i₂, a₂)) =
        c • (Matrix.of fun i₁ i₂ => X (i₁, a₁) (i₂, a₂)) := rfl
    change Φ (Matrix.of fun i₁ i₂ => (c • X) (i₁, a₁) (i₂, a₂)) k₁ k₂ =
      c * Φ (Matrix.of fun i₁ i₂ => X (i₁, a₁) (i₂, a₂)) k₁ k₂
    rw [hfun, map_smul, Matrix.smul_apply, smul_eq_mul]

@[simp] theorem tensorId_apply (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (α : Type*)
    (X : Matrix (ι × α) (ι × α) ℂ) (p q : κ × α) :
    tensorId Φ α X p q = Φ (Matrix.of fun i₁ i₂ => X (i₁, p.2) (i₂, q.2)) p.1 q.1 := rfl

/-- The **left tensor extension** `id_α ⊗ Φ` of a linear superoperator `Φ`. -/
@[expose] noncomputable def idTensor (α : Type*) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    Matrix (α × ι) (α × ι) ℂ →ₗ[ℂ] Matrix (α × κ) (α × κ) ℂ where
  toFun X := Matrix.of fun p q => Φ (Matrix.of fun i₁ i₂ => X (p.1, i₁) (q.1, i₂)) p.2 q.2
  map_add' X Y := by
    ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
    have hfun : (Matrix.of fun i₁ i₂ => (X + Y) (a₁, i₁) (a₂, i₂)) =
        (Matrix.of fun i₁ i₂ => X (a₁, i₁) (a₂, i₂)) +
        (Matrix.of fun i₁ i₂ => Y (a₁, i₁) (a₂, i₂)) := rfl
    change Φ (Matrix.of fun i₁ i₂ => (X + Y) (a₁, i₁) (a₂, i₂)) k₁ k₂ =
      Φ (Matrix.of fun i₁ i₂ => X (a₁, i₁) (a₂, i₂)) k₁ k₂ +
      Φ (Matrix.of fun i₁ i₂ => Y (a₁, i₁) (a₂, i₂)) k₁ k₂
    rw [hfun, map_add, Matrix.add_apply]
  map_smul' c X := by
    ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
    have hfun : (Matrix.of fun i₁ i₂ => (c • X) (a₁, i₁) (a₂, i₂)) =
        c • (Matrix.of fun i₁ i₂ => X (a₁, i₁) (a₂, i₂)) := rfl
    change Φ (Matrix.of fun i₁ i₂ => (c • X) (a₁, i₁) (a₂, i₂)) k₁ k₂ =
      c * Φ (Matrix.of fun i₁ i₂ => X (a₁, i₁) (a₂, i₂)) k₁ k₂
    rw [hfun, map_smul, Matrix.smul_apply, smul_eq_mul]

@[simp] theorem idTensor_apply (α : Type*) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (X : Matrix (α × ι) (α × ι) ℂ) (p q : α × κ) :
    idTensor α Φ X p q = Φ (Matrix.of fun i₁ i₂ => X (p.1, i₁) (q.1, i₂)) p.2 q.2 := rfl

/-- `(Φ ⊗ id_α)(A ⊗ₖ B) = Φ(A) ⊗ₖ B`. -/
theorem tensorId_kronecker (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (A : Matrix ι ι ℂ)
    (B : Matrix α α ℂ) :
    tensorId Φ α (A ⊗ₖ B) = Φ A ⊗ₖ B := by
  ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
  have hfun : (Matrix.of fun i₁ i₂ => (A ⊗ₖ B) (i₁, a₁) (i₂, a₂)) = B a₁ a₂ • A := by
    ext i₁ i₂
    simp only [Matrix.of_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [tensorId_apply, hfun, map_smul, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, mul_comm]

/-- `(id_α ⊗ Φ)(A ⊗ₖ B) = A ⊗ₖ Φ(B)`. -/
theorem idTensor_kronecker (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (A : Matrix α α ℂ)
    (B : Matrix ι ι ℂ) :
    idTensor α Φ (A ⊗ₖ B) = A ⊗ₖ Φ B := by
  ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
  have hfun : (Matrix.of fun i₁ i₂ => (A ⊗ₖ B) (a₁, i₁) (a₂, i₂)) = A a₁ a₂ • B := by
    ext i₁ i₂
    simp only [Matrix.of_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  rw [idTensor_apply, hfun, map_smul, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]

@[simp] theorem tensorId_id (ι α : Type*) :
    tensorId (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) α = LinearMap.id := rfl

@[simp] theorem idTensor_id (α ι : Type*) :
    idTensor α (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = LinearMap.id := rfl

/-- Functoriality of `tensorId`: `(Ψ ∘ Φ) ⊗ id_α = (Ψ ⊗ id_α) ∘ (Φ ⊗ id_α)`. -/
theorem tensorId_comp (Ψ : Matrix κ κ ℂ →ₗ[ℂ] Matrix γ γ ℂ)
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (α : Type*) :
    tensorId (Ψ.comp Φ) α = (tensorId Ψ α).comp (tensorId Φ α) := by
  ext X ⟨g₁, a₁⟩ ⟨g₂, a₂⟩
  rfl

/-- Functoriality of `idTensor`: `id_α ⊗ (Ψ ∘ Φ) = (id_α ⊗ Ψ) ∘ (id_α ⊗ Φ)`. -/
theorem idTensor_comp (α : Type*) (Ψ : Matrix κ κ ℂ →ₗ[ℂ] Matrix γ γ ℂ)
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    idTensor α (Ψ.comp Φ) = (idTensor α Ψ).comp (idTensor α Φ) := by
  ext X ⟨a₁, g₁⟩ ⟨a₂, g₂⟩
  rfl

theorem tensorId_sub (Φ₁ Φ₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (α : Type*)
    (X : Matrix (ι × α) (ι × α) ℂ) :
    tensorId (Φ₁ - Φ₂) α X = tensorId Φ₁ α X - tensorId Φ₂ α X := by
  ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
  rfl

theorem tensorId_add (Φ₁ Φ₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (α : Type*)
    (X : Matrix (ι × α) (ι × α) ℂ) :
    tensorId (Φ₁ + Φ₂) α X = tensorId Φ₁ α X + tensorId Φ₂ α X := by
  ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
  rfl

theorem tensorId_smul (c : ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (α : Type*)
    (X : Matrix (ι × α) (ι × α) ℂ) :
    tensorId (c • Φ) α X = c • tensorId Φ α X := by
  ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
  rfl

/-- The superoperator `X ↦ ∑ j, K j * X * (K j)ᴴ` defined by a finite Kraus family. -/
@[expose] noncomputable def krausMap [Fintype ι] {r : Type*} [Fintype r]
    (K : r → Matrix κ ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun X := ∑ j, K j * X * (K j)ᴴ
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem krausMap_apply [Fintype ι] {r : Type*} [Fintype r]
    (K : r → Matrix κ ι ℂ) (X : Matrix ι ι ℂ) :
    krausMap K X = ∑ j, K j * X * (K j)ᴴ := rfl

/-- Tensoring a Kraus map with the identity replaces each Kraus operator `K j` by `K j ⊗ₖ 1`. -/
theorem tensorId_krausMap [Fintype ι] [Fintype α] [DecidableEq α] {r : Type*} [Fintype r]
    (K : r → Matrix κ ι ℂ) (X : Matrix (ι × α) (ι × α) ℂ) :
    tensorId (krausMap K) α X =
      ∑ j, (K j ⊗ₖ (1 : Matrix α α ℂ)) * X * (K j ⊗ₖ (1 : Matrix α α ℂ))ᴴ := by
  ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
  rw [tensorId_apply, krausMap_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, conjTranspose_apply,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single a₂ (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp only [ite_true]
  congr 1
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single a₁ (fun y' _ hy' => by simp [Ne.symm hy']) (by simp)]
  simp

/-- Left-tensoring a Kraus map with the identity replaces each Kraus operator `K j` by
`1 ⊗ₖ K j`. -/
theorem idTensor_krausMap [Fintype ι] [Fintype α] [DecidableEq α] {r : Type*} [Fintype r]
    (K : r → Matrix κ ι ℂ) (X : Matrix (α × ι) (α × ι) ℂ) :
    idTensor α (krausMap K) X =
      ∑ j, ((1 : Matrix α α ℂ) ⊗ₖ K j) * X * ((1 : Matrix α α ℂ) ⊗ₖ K j)ᴴ := by
  ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
  rw [idTensor_apply, krausMap_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, conjTranspose_apply,
    kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single a₂
    (fun y _ hy => Finset.sum_eq_zero fun x _ => by simp [Ne.symm hy]) (by simp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_true]
  congr 1
  rw [Finset.sum_eq_single a₁
    (fun y' _ hy' => Finset.sum_eq_zero fun x' _ => by simp [Ne.symm hy']) (by simp)]
  simp only [ite_true]

/-- The **unnormalized Choi–Jamiołkowski matrix** of a linear superoperator `Φ`:
`J(Φ)_{(k₁, i₁), (k₂, i₂)} = Φ(|i₁⟩⟨i₂|)_{k₁, k₂}`. -/
@[expose] noncomputable def choiMatrix [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Matrix (κ × ι) (κ × ι) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single p.2 q.2 1) p.1 q.1

@[simp] theorem choiMatrix_apply [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (p q : κ × ι) :
    choiMatrix Φ p q = Φ (Matrix.single p.2 q.2 1) p.1 q.1 := rfl

/-- The Choi matrix is `(Φ ⊗ id_ι)(|Ω⟩⟨Ω|)` on the unnormalized maximally entangled operator
`|Ω⟩⟨Ω| = ∑_{i,j} |i, i⟩⟨j, j|`. -/
theorem choiMatrix_eq_tensorId [DecidableEq ι] (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    choiMatrix Φ =
      tensorId Φ ι
        (Matrix.of fun p q : ι × ι => if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℂ) else 0) := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  rw [choiMatrix_apply, tensorId_apply]
  have hsingle : Matrix.single i₁ i₂ (1 : ℂ) =
      Matrix.of fun x y => if x = i₁ ∧ y = i₂ then (1 : ℂ) else 0 := by
    ext x y
    simp only [Matrix.single_apply, Matrix.of_apply, eq_comm]
  rw [hsingle]
  rfl

theorem choiMatrix_sub [DecidableEq ι] (Φ₁ Φ₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    choiMatrix (Φ₁ - Φ₂) = choiMatrix Φ₁ - choiMatrix Φ₂ := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  rfl

/-- Applying `Φ ⊗ id_ι` to a pure state `|ψ⟩⟨ψ|` conjugates the Choi matrix by `1 ⊗ B`, where
`B j i = ψ (i, j)`. -/
theorem tensorId_pureState_eq_choi [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (ψ : EuclideanSpace ℂ (ι × ι)) :
    let B : Matrix ι ι ℂ := Matrix.of fun j i => ψ.ofLp (i, j)
    tensorId Φ ι (pureState ψ) =
      ((1 : Matrix κ κ ℂ) ⊗ₖ B) * choiMatrix Φ * ((1 : Matrix κ κ ℂ) ⊗ₖ B)ᴴ := by
  intro B
  ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
  let M : Matrix ι ι ℂ := Matrix.of fun i₁ i₂ => pureState ψ (i₁, j₁) (i₂, j₂)
  have hmat : M = ∑ i₁ : ι, ∑ i₂ : ι, (ψ.ofLp (i₁, j₁) * star (ψ.ofLp (i₂, j₂))) •
      Matrix.single i₁ i₂ (1 : ℂ) := by
    simpa only [M, Matrix.of_apply, pureState_apply] using matrix_eq_sum_single M
  rw [tensorId_apply]
  change Φ M k₁ k₂ = _
  rw [hmat, map_sum, Matrix.sum_apply]
  have hlhs : (∑ i₁ : ι, Φ (∑ i₂ : ι, (ψ.ofLp (i₁, j₁) * star (ψ.ofLp (i₂, j₂))) •
        Matrix.single i₁ i₂ (1 : ℂ)) k₁ k₂) =
      ∑ i₁ : ι, ∑ i₂ : ι, ψ.ofLp (i₁, j₁) * star (ψ.ofLp (i₂, j₂)) *
        choiMatrix Φ (k₁, i₁) (k₂, i₂) := by
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, choiMatrix_apply]
  rw [hlhs]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single k₂
    (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]) (by simp)]
  simp only [ite_true]
  have hinner : ∀ i₂ : ι,
      (∑ x : κ, ∑ i₁ : ι, if k₁ = x then B j₁ i₁ * choiMatrix Φ (x, i₁) (k₂, i₂) else 0) =
      ∑ i₁ : ι, B j₁ i₁ * choiMatrix Φ (k₁, i₁) (k₂, i₂) := by
    intro i₂
    rw [Finset.sum_eq_single k₁
      (fun x _ hx => Finset.sum_eq_zero fun i₁ _ => by simp [Ne.symm hx]) (by simp)]
    simp only [ite_true]
  have hrhs : (∑ i₂ : ι,
      (∑ x : κ, ∑ i₁ : ι, if k₁ = x then B j₁ i₁ * choiMatrix Φ (x, i₁) (k₂, i₂) else 0) *
        star (B j₂ i₂)) =
      ∑ i₂ : ι, ∑ i₁ : ι, B j₁ i₁ * choiMatrix Φ (k₁, i₁) (k₂, i₂) * star (B j₂ i₂) :=
    Finset.sum_congr rfl fun i₂ _ => by rw [hinner i₂, Finset.sum_mul]
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₁ _ => ?_
  have hB1 : B j₁ i₁ = ψ.ofLp (i₁, j₁) := rfl
  have hB2 : B j₂ i₂ = ψ.ofLp (i₂, j₂) := rfl
  rw [hB1, hB2]
  ring

/-- A linear superoperator is **completely positive** when `Φ ⊗ id_{Fin m}` preserves positive
semidefiniteness for every ancillary dimension `m : ℕ`. -/
@[expose] def IsCompletelyPositive (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop :=
  ∀ (m : ℕ) (X : Matrix (ι × Fin m) (ι × Fin m) ℂ),
    X.PosSemidef → (tensorId Φ (Fin m) X).PosSemidef

/-- A linear superoperator is **trace-preserving** when `Tr(Φ(X)) = Tr(X)` for all `X`. -/
@[expose] def IsTracePreserving [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop :=
  ∀ X : Matrix ι ι ℂ, (Φ X).trace = X.trace

/-- A linear superoperator is **Hermiticity-preserving** when it maps Hermitian matrices to
Hermitian matrices. -/
@[expose] def IsHermiticityPreserving (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop :=
  ∀ X : Matrix ι ι ℂ, X.IsHermitian → (Φ X).IsHermitian

/-- Reindexing the ancillary register preserves `tensorId`. -/
private theorem tensorId_submatrix {α β : Type*} (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (f : β → α) (X : Matrix (ι × α) (ι × α) ℂ) :
    tensorId Φ β (X.submatrix (Prod.map id f) (Prod.map id f)) =
      (tensorId Φ α X).submatrix (Prod.map id f) (Prod.map id f) := by
  ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
  rfl

/-- Every Kraus map is completely positive. -/
theorem isCompletelyPositive_krausMap [Fintype ι] {r : Type*} [Fintype r]
    (K : r → Matrix κ ι ℂ) : IsCompletelyPositive (krausMap K) := by
  intro m X hX
  rw [tensorId_krausMap]
  exact posSemidef_sum univ fun j _ => hX.mul_mul_conjTranspose_same _

/-- **Choi's theorem (complete positivity ↔ PSD Choi matrix)**. -/
theorem isCompletelyPositive_iff_choiMatrix_posSemidef [Finite ι] [DecidableEq ι] [Finite κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    IsCompletelyPositive Φ ↔ (choiMatrix Φ).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  constructor
  · intro hCP
    let e := Fintype.equivFin ι
    let Ω : Matrix (ι × ι) (ι × ι) ℂ :=
      Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0
    have hΩ : Ω.PosSemidef := by
      let v : ι × ι → ℂ := fun p => if p.1 = p.2 then 1 else 0
      have hEq : Ω = vecMulVec v (star v) := by
        ext ⟨a, b⟩ ⟨c, d⟩
        simp only [Ω, v, Matrix.of_apply, vecMulVec_apply, Pi.star_apply]
        by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp [h1, h2]
      rw [hEq]
      exact posSemidef_vecMulVec_self_star v
    have hΩ' : (Ω.submatrix (Prod.map id e.symm) (Prod.map id e.symm)).PosSemidef :=
      hΩ.submatrix _
    have hpos := hCP (Fintype.card ι) _ hΩ'
    have hsub := hpos.submatrix (Prod.map id e)
    rw [tensorId_submatrix, submatrix_submatrix] at hsub
    have hcomp : Prod.map (id : κ → κ) e.symm ∘ Prod.map id e = id := by
      funext ⟨k, i⟩
      simp
    rw [hcomp, submatrix_id_id, ← choiMatrix_eq_tensorId] at hsub
    exact hsub
  · intro hChoi
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hChoi.nonneg
    let K : (κ × ι) → Matrix κ ι ℂ := fun a => Matrix.of fun k i => (Cᴴ) (k, i) a
    have hΦ : Φ = krausMap K := by
      ext X k₁ k₂
      rw [matrix_eq_sum_single X, map_sum, map_sum, Matrix.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [map_sum, map_sum, Matrix.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [map_smul, map_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      congr 1
      change choiMatrix Φ (k₁, i₁) (k₂, i₂) =
        (∑ a : κ × ι, K a * Matrix.single i₁ i₂ (1 : ℂ) * (K a)ᴴ) k₁ k₂
      rw [hC, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.mul_apply, Matrix.single_apply, conjTranspose_apply, K, Matrix.of_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i₂ (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
      rw [Finset.sum_eq_single i₁ (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp
    rw [hΦ]
    exact isCompletelyPositive_krausMap K

/-- **Kraus representation theorem**: a linear superoperator is completely positive if and only if
it admits a finite Kraus decomposition `Φ(X) = ∑ j, K j * X * (K j)ᴴ`. -/
theorem isCompletelyPositive_iff_exists_kraus [Fintype ι] [Finite κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    IsCompletelyPositive Φ ↔
      ∃ (r : ℕ) (K : Fin r → Matrix κ ι ℂ), ∀ X, Φ X = ∑ j, K j * X * (K j)ᴴ := by
  classical
  let _ := Fintype.ofFinite κ
  constructor
  · intro hCP
    have hChoi : (choiMatrix Φ).PosSemidef :=
      (isCompletelyPositive_iff_choiMatrix_posSemidef Φ).mp hCP
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hChoi.nonneg
    let e := Fintype.equivFin (κ × ι)
    let K : Fin (Fintype.card (κ × ι)) → Matrix κ ι ℂ :=
      fun j => Matrix.of fun k i => (Cᴴ) (k, i) (e.symm j)
    refine ⟨Fintype.card (κ × ι), K, fun X => ?_⟩
    change Φ X = krausMap K X
    have hEq : Φ = krausMap K := by
      ext Y k₁ k₂
      rw [matrix_eq_sum_single Y, map_sum, map_sum, Matrix.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [map_sum, map_sum, Matrix.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [map_smul, map_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      congr 1
      change choiMatrix Φ (k₁, i₁) (k₂, i₂) =
        (∑ j : Fin (Fintype.card (κ × ι)), K j * Matrix.single i₁ i₂ (1 : ℂ) * (K j)ᴴ) k₁ k₂
      rw [hC, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.sum_apply]
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.mul_apply, Matrix.single_apply, conjTranspose_apply, K, Matrix.of_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i₂ (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
      rw [Finset.sum_eq_single i₁ (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp
    rw [hEq]
  · rintro ⟨r, K, hK⟩
    have hEq : Φ = krausMap K := LinearMap.ext hK
    rw [hEq]
    exact isCompletelyPositive_krausMap K

/-- Complete positivity implies `tensorId Φ α` preserves positive semidefiniteness for any
finite ancillary register `α`. -/
theorem IsCompletelyPositive.posSemidef_tensorId [Finite α]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hCP : IsCompletelyPositive Φ)
    {X : Matrix (ι × α) (ι × α) ℂ} (hX : X.PosSemidef) :
    (tensorId Φ α X).PosSemidef := by
  let _ := Fintype.ofFinite α
  let e := Fintype.equivFin α
  have hpos := hCP (Fintype.card α)
    (X.submatrix (Prod.map id e.symm) (Prod.map id e.symm)) (hX.submatrix _)
  have hsub := hpos.submatrix (Prod.map id e)
  rw [tensorId_submatrix, submatrix_submatrix] at hsub
  have hcomp : Prod.map (id : κ → κ) e.symm ∘ Prod.map id e = id := by
    funext ⟨k, a⟩
    simp
  rwa [hcomp, submatrix_id_id] at hsub

/-- Complete positivity implies `idTensor α Φ` preserves positive semidefiniteness for any
finite ancillary register `α`. -/
theorem IsCompletelyPositive.posSemidef_idTensor [Finite α]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hCP : IsCompletelyPositive Φ)
    {X : Matrix (α × ι) (α × ι) ℂ} (hX : X.PosSemidef) :
    (idTensor α Φ X).PosSemidef := by
  have hpos := hCP.posSemidef_tensorId (X := X.submatrix Prod.swap Prod.swap) (hX.submatrix _)
  have hsub := hpos.submatrix (Prod.swap : α × κ → κ × α)
  have hEq : (tensorId Φ α (X.submatrix Prod.swap Prod.swap)).submatrix Prod.swap Prod.swap =
      idTensor α Φ X := by
    ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
    rfl
  rwa [hEq] at hsub

/-- Every completely positive superoperator is positive. -/
theorem IsCompletelyPositive.posSemidef {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hCP : IsCompletelyPositive Φ) {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (Φ X).PosSemidef := by
  let X' : Matrix (ι × Fin 1) (ι × Fin 1) ℂ := X.submatrix Prod.fst Prod.fst
  have hpos := hCP 1 X' (hX.submatrix Prod.fst)
  have hsub := hpos.submatrix (fun k => (k, (0 : Fin 1)))
  have hEq : (tensorId Φ (Fin 1) X').submatrix (fun k => (k, 0)) (fun k => (k, 0)) = Φ X := by
    ext k₁ k₂
    rfl
  rwa [hEq] at hsub

/-- Every completely positive superoperator is monotone in the Loewner order. -/
theorem IsCompletelyPositive.mono {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hCP : IsCompletelyPositive Φ) {A B : Matrix ι ι ℂ} (hAB : A ≤ B) :
    Φ A ≤ Φ B := by
  rw [Matrix.le_iff, ← map_sub]
  exact hCP.posSemidef (Matrix.le_iff.mp hAB)

/-- Every completely positive superoperator preserves Hermiticity. -/
theorem IsCompletelyPositive.isHermiticityPreserving [Finite ι]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hCP : IsCompletelyPositive Φ) :
    IsHermiticityPreserving Φ := by
  classical
  let _ := Fintype.ofFinite ι
  intro X hX
  let U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  let P : Matrix ι ι ℂ := U * diagonal (fun i => ((max (hX.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ
  let N : Matrix ι ι ℂ := U * diagonal (fun i => ((max (-hX.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ
  have hP : P.PosSemidef :=
    (posSemidef_diagonal_iff.mpr fun i =>
      RCLike.ofReal_nonneg.mpr (le_max_right _ _)).mul_mul_conjTranspose_same U
  have hN : N.PosSemidef :=
    (posSemidef_diagonal_iff.mpr fun i =>
      RCLike.ofReal_nonneg.mpr (le_max_right _ _)).mul_mul_conjTranspose_same U
  have hXeq : X = P - N := by
    have hD : diagonal (RCLike.ofReal ∘ hX.eigenvalues) =
        diagonal (fun i => ((max (hX.eigenvalues i) 0 : ℝ) : ℂ)) -
        diagonal (fun i => ((max (-hX.eigenvalues i) 0 : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, Matrix.sub_apply, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal]
        norm_cast
        rcases le_total (hX.eigenvalues i) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]
          ring
        · rw [max_eq_left h, max_eq_right (by linarith)]
          ring
      · simp [hij]
    have hX1 : X = U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * Uᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, U] using
        hX.spectral_theorem
    rw [hX1, hD, Matrix.mul_sub, Matrix.sub_mul]
  rw [hXeq, map_sub]
  exact (hCP.posSemidef hP).isHermitian.sub (hCP.posSemidef hN).isHermitian

/-- A superoperator is trace-preserving if and only if the left partial trace of its Choi matrix
is the identity matrix. -/
theorem isTracePreserving_iff_partialTraceLeft_choiMatrix [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    IsTracePreserving Φ ↔ partialTraceLeft (choiMatrix Φ) = 1 := by
  constructor
  · intro hTP
    ext i₁ i₂
    rw [partialTraceLeft_apply]
    have h1 : (∑ k : κ, choiMatrix Φ (k, i₁) (k, i₂)) = (Φ (Matrix.single i₁ i₂ 1)).trace := rfl
    rw [h1, hTP, trace_single_one, Matrix.one_apply]
  · intro hpt X
    rw [matrix_eq_sum_single X, map_sum, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [map_sum, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [map_smul, trace_smul, trace_smul]
    congr 1
    have h1 := congrFun (congrFun hpt i₁) i₂
    rw [partialTraceLeft_apply, Matrix.one_apply] at h1
    change (∑ k : κ, choiMatrix Φ (k, i₁) (k, i₂)) = (Matrix.single i₁ i₂ (1 : ℂ)).trace
    rw [h1, trace_single_one]

/-- A Kraus map `X ↦ ∑ j, K j * X * (K j)ᴴ` is trace-preserving if and only if
`∑ j, (K j)ᴴ * K j = 1`. -/
theorem isTracePreserving_krausMap_iff [Fintype ι] [DecidableEq ι] [Fintype κ]
    {r : Type*} [Fintype r] (K : r → Matrix κ ι ℂ) :
    IsTracePreserving (krausMap K) ↔ ∑ j, (K j)ᴴ * K j = 1 := by
  constructor
  · intro hTP
    have hpt := (isTracePreserving_iff_partialTraceLeft_choiMatrix (krausMap K)).mp hTP
    ext i₁ i₂
    have h1 := congrFun (congrFun hpt i₂) i₁
    simp only [partialTraceLeft_apply, choiMatrix_apply, krausMap_apply, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.single_apply, conjTranspose_apply, Matrix.one_apply] at h1 ⊢
    rw [Finset.sum_comm] at h1
    have h2 : ∑ j : r, ∑ k : κ, star (K j k i₁) * K j k i₂ =
        ∑ j : r, ∑ k : κ,
          (∑ x : ι, (∑ y : ι, K j k y * if i₂ = y ∧ i₁ = x then 1 else 0) * star (K j k x)) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single i₁ (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
      rw [Finset.sum_eq_single i₂ (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp only [and_self, ite_true, mul_one, mul_comm]
    rw [h2, h1]
    by_cases h : i₁ = i₂ <;> simp [h, eq_comm]
  · intro hK X
    rw [krausMap_apply, trace_sum]
    calc
      ∑ j, (K j * X * (K j)ᴴ).trace = ∑ j, ((K j)ᴴ * K j * X).trace := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = ((∑ j, (K j)ᴴ * K j) * X).trace := by rw [← trace_sum, Finset.sum_mul]
      _ = X.trace := by rw [hK, Matrix.one_mul]

/-- The **Heisenberg-picture (Hilbert–Schmidt) adjoint** `Φ*` of a linear superoperator `Φ`,
characterized by `Tr(Φ*(Y) X) = Tr(Y Φ(X))`. -/
@[expose] noncomputable def adjointMap [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun Y := Matrix.of fun i₁ i₂ => (Y * Φ (Matrix.single i₂ i₁ 1)).trace
  map_add' Y₁ Y₂ := by
    ext i₁ i₂
    simp only [Matrix.of_apply, Matrix.add_mul, trace_add, Matrix.add_apply]
  map_smul' c Y := by
    ext i₁ i₂
    simp only [Matrix.of_apply, Matrix.smul_mul, trace_smul, RingHom.id_apply, Matrix.smul_apply]

@[simp] theorem adjointMap_apply [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Y : Matrix κ κ ℂ) (i₁ i₂ : ι) :
    adjointMap Φ Y i₁ i₂ = (Y * Φ (Matrix.single i₂ i₁ 1)).trace := rfl

/-- Fundamental duality identity `Tr(Φ*(Y) X) = Tr(Y Φ(X))`. -/
theorem trace_adjointMap_mul [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Y : Matrix κ κ ℂ) (X : Matrix ι ι ℂ) :
    (adjointMap Φ Y * X).trace = (Y * Φ X).trace := by
  calc
    (adjointMap Φ Y * X).trace
        = ∑ i₁ : ι, ∑ i₂ : ι, (Y * Φ (Matrix.single i₂ i₁ 1)).trace * X i₂ i₁ := by
          simp only [Matrix.trace, diag_apply, Matrix.mul_apply, adjointMap_apply]
    _ = ∑ i₂ : ι, ∑ i₁ : ι, X i₂ i₁ * (Y * Φ (Matrix.single i₂ i₁ 1)).trace := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = (Y * Φ (∑ i₂ : ι, ∑ i₁ : ι, X i₂ i₁ • Matrix.single i₂ i₁ (1 : ℂ))).trace := by
          simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
            smul_eq_mul]
    _ = (Y * Φ X).trace := by rw [← matrix_eq_sum_single X]

/-- The adjoint of a Kraus map `X ↦ ∑ j, K j * X * (K j)ᴴ` is `Y ↦ ∑ j, (K j)ᴴ * Y * K j`. -/
theorem adjointMap_krausMap [Fintype ι] [DecidableEq ι] [Fintype κ] {r : Type*} [Fintype r]
    (K : r → Matrix κ ι ℂ) (Y : Matrix κ κ ℂ) :
    adjointMap (krausMap K) Y = ∑ j, (K j)ᴴ * Y * K j := by
  ext i₁ i₂
  rw [adjointMap_apply, krausMap_apply, Matrix.mul_sum, trace_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    (Y * (K j * Matrix.single i₂ i₁ (1 : ℂ) * (K j)ᴴ)).trace
        = ((K j)ᴴ * Y * K j * Matrix.single i₂ i₁ (1 : ℂ)).trace := by
          rw [← Matrix.mul_assoc Y (K j * Matrix.single i₂ i₁ 1) (K j)ᴴ,
            Matrix.trace_mul_comm (Y * (K j * Matrix.single i₂ i₁ 1)) (K j)ᴴ]
          simp only [Matrix.mul_assoc]
    _ = ((K j)ᴴ * Y * K j) i₁ i₂ := by
          rw [trace_mul_comm, trace_single_mul, one_smul]

/-- A trace-preserving superoperator has a unital adjoint: `Φ*(1) = 1`. -/
theorem adjointMap_one_of_isTracePreserving [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hTP : IsTracePreserving Φ) :
    adjointMap Φ 1 = 1 := by
  ext i₁ i₂
  rw [adjointMap_apply, Matrix.one_mul, hTP, trace_single_one, Matrix.one_apply]
  by_cases h : i₁ = i₂ <;> simp [h, eq_comm]

/-- The adjoint of a completely positive map is positive. -/
theorem adjointMap_posSemidef_of_cp [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hCP : IsCompletelyPositive Φ)
    {Y : Matrix κ κ ℂ} (hY : Y.PosSemidef) :
    (adjointMap Φ Y).PosSemidef := by
  obtain ⟨r, K, hK⟩ := (isCompletelyPositive_iff_exists_kraus Φ).mp hCP
  have hEq : Φ = krausMap K := LinearMap.ext hK
  rw [hEq, adjointMap_krausMap]
  exact posSemidef_sum univ fun j _ => hY.conjTranspose_mul_mul_same (K j)

/-- The adjoint of a completely positive map is monotone in the Loewner order. -/
theorem adjointMap_mono_of_cp [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hCP : IsCompletelyPositive Φ)
    {Y₁ Y₂ : Matrix κ κ ℂ} (hY : Y₁ ≤ Y₂) :
    adjointMap Φ Y₁ ≤ adjointMap Φ Y₂ := by
  rw [Matrix.le_iff, ← map_sub]
  exact adjointMap_posSemidef_of_cp hCP (Matrix.le_iff.mp hY)

/-- The adjoint of a Hermiticity-preserving superoperator is Hermiticity-preserving. -/
theorem adjointMap_isHermitian_of_hp [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hHP : IsHermiticityPreserving Φ)
    {Y : Matrix κ κ ℂ} (hY : Y.IsHermitian) :
    (adjointMap Φ Y).IsHermitian := by
  have hstar (X : Matrix ι ι ℂ) : Φ Xᴴ = (Φ X)ᴴ := by
    let H₁ : Matrix ι ι ℂ := ((1 / 2 : ℂ)) • (X + Xᴴ)
    let H₂ : Matrix ι ι ℂ := ((-(Complex.I / 2 : ℂ))) • (X - Xᴴ)
    have hH₁ : H₁.IsHermitian := by
      change H₁ᴴ = H₁
      simp only [H₁, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
        Complex.star_def, map_div₀, map_one, map_ofNat, add_comm]
    have hH₂ : H₂.IsHermitian := by
      change H₂ᴴ = H₂
      ext a b
      simp only [H₂, conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        star_mul', star_sub, Complex.star_def, map_neg, map_div₀, Complex.conj_I,
        map_ofNat, starRingEnd_self_apply]
      ring
    have hX : X = H₁ + Complex.I • H₂ := by
      ext a b
      simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hXstar : Xᴴ = H₁ - Complex.I • H₂ := by
      ext a b
      simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    have h1 : Φ X = Φ H₁ + Complex.I • Φ H₂ := by
      rw [hX, Φ.map_add H₁ (Complex.I • H₂), Φ.map_smul Complex.I H₂]
    have h2 : Φ Xᴴ = Φ H₁ - Complex.I • Φ H₂ := by
      rw [hXstar, Φ.map_sub H₁ (Complex.I • H₂), Φ.map_smul Complex.I H₂]
    rw [h2, h1, conjTranspose_add, conjTranspose_smul, (hHP H₁ hH₁).eq, (hHP H₂ hH₂).eq,
      Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  ext i₁ i₂
  rw [conjTranspose_apply, adjointMap_apply, adjointMap_apply, ← trace_conjTranspose,
    conjTranspose_mul, hY.eq, ← hstar, conjTranspose_single, star_one, trace_mul_comm]

end Superoperators

/-! ### Bundled CPTP channels, Stinespring dilation, and data processing -/

section QuantumChannel

variable {ι κ γ α : Type*}

/-- A finite-dimensional **quantum channel**: a completely positive, trace-preserving (`CPTP`)
linear map between matrix algebras. -/
structure QuantumChannel (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] where
  /-- The underlying complex-linear superoperator. -/
  toLinearMap : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ
  /-- Complete positivity of the channel. -/
  completelyPositive : IsCompletelyPositive toLinearMap
  /-- Trace preservation of the channel. -/
  tracePreserving : IsTracePreserving toLinearMap

namespace QuantumChannel

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

instance : CoeFun (QuantumChannel ι κ) (fun _ => Matrix ι ι ℂ → Matrix κ κ ℂ) where
  coe Φ := Φ.toLinearMap

@[simp] theorem coe_toLinearMap (Φ : QuantumChannel ι κ) (X : Matrix ι ι ℂ) :
    Φ.toLinearMap X = Φ X := rfl

theorem map_add (Φ : QuantumChannel ι κ) (X Y : Matrix ι ι ℂ) :
    Φ (X + Y) = Φ X + Φ Y := Φ.toLinearMap.map_add X Y

theorem map_sub (Φ : QuantumChannel ι κ) (X Y : Matrix ι ι ℂ) :
    Φ (X - Y) = Φ X - Φ Y := Φ.toLinearMap.map_sub X Y

theorem map_smul (Φ : QuantumChannel ι κ) (c : ℂ) (X : Matrix ι ι ℂ) :
    Φ (c • X) = c • Φ X := Φ.toLinearMap.map_smul c X

theorem map_trace (Φ : QuantumChannel ι κ) (X : Matrix ι ι ℂ) :
    (Φ X).trace = X.trace := Φ.tracePreserving X

/-- Every quantum channel maps density matrices to density matrices. -/
theorem map_isDensityMatrix (Φ : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (Φ ρ) :=
  ⟨Φ.completelyPositive.posSemidef hρ.posSemidef, by rw [Φ.map_trace, hρ.trace_eq_one]⟩

/-- Construct a quantum channel from a Kraus family satisfying `∑ j, (K j)ᴴ * K j = 1`. -/
@[expose] noncomputable def ofKraus {r : Type*} [Fintype r] (K : r → Matrix κ ι ℂ)
    (hK : ∑ j, (K j)ᴴ * K j = 1) : QuantumChannel ι κ where
  toLinearMap := krausMap K
  completelyPositive := isCompletelyPositive_krausMap K
  tracePreserving := (isTracePreserving_krausMap_iff K).mpr hK

@[simp] theorem ofKraus_apply {r : Type*} [Fintype r] (K : r → Matrix κ ι ℂ)
    (hK : ∑ j, (K j)ᴴ * K j = 1) (X : Matrix ι ι ℂ) :
    ofKraus K hK X = ∑ j, K j * X * (K j)ᴴ := rfl

/-- The identity quantum channel. -/
@[expose] noncomputable def id (ι : Type*) [Fintype ι] [DecidableEq ι] : QuantumChannel ι ι where
  toLinearMap := LinearMap.id
  completelyPositive := fun _ _ hX => hX
  tracePreserving := fun _ => rfl

@[simp] theorem id_apply (X : Matrix ι ι ℂ) : id ι X = X := rfl

/-- Composition of two quantum channels. -/
@[expose] noncomputable def comp [Fintype γ] [DecidableEq γ]
    (Ψ : QuantumChannel κ γ) (Φ : QuantumChannel ι κ) : QuantumChannel ι γ where
  toLinearMap := Ψ.toLinearMap.comp Φ.toLinearMap
  completelyPositive := fun m X hX => by
    rw [tensorId_comp]
    exact Ψ.completelyPositive m _ (Φ.completelyPositive m X hX)
  tracePreserving := fun X => by
    rw [LinearMap.comp_apply, Ψ.tracePreserving, Φ.tracePreserving]

@[simp] theorem comp_apply [Fintype γ] [DecidableEq γ]
    (Ψ : QuantumChannel κ γ) (Φ : QuantumChannel ι κ) (X : Matrix ι ι ℂ) :
    Ψ.comp Φ X = Ψ (Φ X) := rfl

/-- Isometry channel `ρ ↦ V * ρ * Vᴴ` for any rectangular isometry `Vᴴ * V = 1`. -/
@[expose] noncomputable def ofIsometry (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) :
    QuantumChannel ι κ :=
  ofKraus (r := Unit) (fun _ => V) (by simpa only [Finset.univ_unique, Finset.sum_singleton]
    using hV)

@[simp] theorem ofIsometry_apply (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) (X : Matrix ι ι ℂ) :
    ofIsometry V hV X = V * X * Vᴴ := by
  simp [ofIsometry]

/-- Unitary channel `ρ ↦ U * ρ * Uᴴ`. -/
@[expose] noncomputable def ofUnitary (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    QuantumChannel ι ι :=
  ofIsometry U ((mem_unitaryGroup_iff').mp hU)

@[simp] theorem ofUnitary_apply (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    ofUnitary U hU X = U * X * Uᴴ := by
  simp [ofUnitary]

/-- The constant-state replacement channel `X ↦ Tr(X) • ρ₀` for a density matrix `ρ₀`. -/
@[expose] noncomputable def const (ι : Type*) [Fintype ι] [DecidableEq ι]
    (ρ₀ : Matrix κ κ ℂ) (hρ₀ : IsDensityMatrix ρ₀) : QuantumChannel ι κ where
  toLinearMap :=
    { toFun := fun X => X.trace • ρ₀
      map_add' := fun X Y => by rw [trace_add, add_smul]
      map_smul' := fun c X => by rw [trace_smul, smul_eq_mul, mul_smul]; rfl }
  completelyPositive := by
    rw [isCompletelyPositive_iff_choiMatrix_posSemidef]
    have hEq : choiMatrix
        { toFun := fun X : Matrix ι ι ℂ => X.trace • ρ₀
          map_add' := fun X Y => by rw [trace_add, add_smul]
          map_smul' := fun c X => by rw [trace_smul, smul_eq_mul, mul_smul]; rfl } =
        ρ₀ ⊗ₖ (1 : Matrix ι ι ℂ) := by
      ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
      rw [choiMatrix_apply]
      change ((Matrix.single i₁ i₂ (1 : ℂ)).trace • ρ₀) k₁ k₂ = _
      rw [trace_single_one, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [hEq]
    exact hρ₀.posSemidef.kronecker PosSemidef.one
  tracePreserving := fun X => by
    change (X.trace • ρ₀).trace = X.trace
    rw [trace_smul, hρ₀.trace_eq_one, smul_eq_mul, mul_one]

@[simp] theorem const_apply (ρ₀ : Matrix κ κ ℂ) (hρ₀ : IsDensityMatrix ρ₀) (X : Matrix ι ι ℂ) :
    const ι ρ₀ hρ₀ X = X.trace • ρ₀ := rfl

/-- Right tensor extension `Φ ⊗ id_α` as a quantum channel. -/
@[expose] noncomputable def tensorId (Φ : QuantumChannel ι κ) (α : Type*)
    [Fintype α] [DecidableEq α] : QuantumChannel (ι × α) (κ × α) where
  toLinearMap := Cslib.Quantum.tensorId Φ.toLinearMap α
  completelyPositive := by
    obtain ⟨r, K, hK⟩ := (isCompletelyPositive_iff_exists_kraus Φ.toLinearMap).mp
      Φ.completelyPositive
    have hEq : Cslib.Quantum.tensorId Φ.toLinearMap α =
        krausMap (fun j : Fin r => K j ⊗ₖ (1 : Matrix α α ℂ)) := by
      ext X p q
      have hΦ : Φ.toLinearMap = krausMap K := LinearMap.ext hK
      rw [hΦ, tensorId_krausMap, krausMap_apply]
    rw [hEq]
    exact isCompletelyPositive_krausMap _
  tracePreserving := fun X => by
    simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, Cslib.Quantum.tensorId_apply]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Φ.tracePreserving (Matrix.of fun i₁ i₂ => X (i₁, a) (i₂, a))

@[simp] theorem tensorId_toLinearMap (Φ : QuantumChannel ι κ) (α : Type*)
    [Fintype α] [DecidableEq α] :
    (Φ.tensorId α).toLinearMap = Cslib.Quantum.tensorId Φ.toLinearMap α := rfl

/-- Left tensor extension `id_α ⊗ Φ` as a quantum channel. -/
@[expose] noncomputable def idTensor (α : Type*) [Fintype α] [DecidableEq α]
    (Φ : QuantumChannel ι κ) : QuantumChannel (α × ι) (α × κ) where
  toLinearMap := Cslib.Quantum.idTensor α Φ.toLinearMap
  completelyPositive := by
    obtain ⟨r, K, hK⟩ := (isCompletelyPositive_iff_exists_kraus Φ.toLinearMap).mp
      Φ.completelyPositive
    have hEq : Cslib.Quantum.idTensor α Φ.toLinearMap =
        krausMap (fun j : Fin r => (1 : Matrix α α ℂ) ⊗ₖ K j) := by
      ext X p q
      have hΦ : Φ.toLinearMap = krausMap K := LinearMap.ext hK
      rw [hΦ, idTensor_krausMap, krausMap_apply]
    rw [hEq]
    exact isCompletelyPositive_krausMap _
  tracePreserving := fun X => by
    simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, Cslib.Quantum.idTensor_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Φ.tracePreserving (Matrix.of fun i₁ i₂ => X (a, i₁) (a, i₂))

@[simp] theorem idTensor_toLinearMap (α : Type*) [Fintype α] [DecidableEq α]
    (Φ : QuantumChannel ι κ) :
    (Φ.idTensor α).toLinearMap = Cslib.Quantum.idTensor α Φ.toLinearMap := rfl

/-- **No-signalling (left partial trace)**: applying a CPTP channel to the first register leaves
the reduced matrix of the second register unchanged. -/
theorem partialTraceLeft_tensorId [Fintype α] [DecidableEq α] (Φ : QuantumChannel ι κ)
    (X : Matrix (ι × α) (ι × α) ℂ) :
    Cslib.Quantum.partialTraceLeft (Φ.tensorId α X) = Cslib.Quantum.partialTraceLeft X := by
  ext a₁ a₂
  simp only [Cslib.Quantum.partialTraceLeft_apply, tensorId_toLinearMap,
    Cslib.Quantum.tensorId_apply]
  exact Φ.tracePreserving (Matrix.of fun i₁ i₂ => X (i₁, a₁) (i₂, a₂))

/-- **No-signalling (right partial trace)**: applying a CPTP channel to the second register leaves
the reduced matrix of the first register unchanged. -/
theorem partialTraceRight_idTensor [Fintype α] [DecidableEq α] (Φ : QuantumChannel ι κ)
    (X : Matrix (α × ι) (α × ι) ℂ) :
    Cslib.Quantum.partialTraceRight (Φ.idTensor α X) = Cslib.Quantum.partialTraceRight X := by
  ext a₁ a₂
  simp only [Cslib.Quantum.partialTraceRight_apply, idTensor_toLinearMap,
    Cslib.Quantum.idTensor_apply]
  exact Φ.tracePreserving (Matrix.of fun i₁ i₂ => X (a₁, i₁) (a₂, i₂))

/-- **Stinespring dilation theorem**: every CPTP channel `Φ : QuantumChannel ι κ` is given by
conjugation by a rectangular isometry `V : Matrix (κ × Fin r) ι ℂ` (`Vᴴ * V = 1`) followed by
tracing out the ancillary environment `Fin r`. -/
theorem exists_stinespring (Φ : QuantumChannel ι κ) :
    ∃ (r : ℕ) (V : Matrix (κ × Fin r) ι ℂ),
      Vᴴ * V = 1 ∧ ∀ X : Matrix ι ι ℂ, Φ X = Cslib.Quantum.partialTraceRight (V * X * Vᴴ) := by
  obtain ⟨r, K, hK⟩ := (isCompletelyPositive_iff_exists_kraus Φ.toLinearMap).mp
    Φ.completelyPositive
  have hΦ : Φ.toLinearMap = krausMap K := LinearMap.ext hK
  have hTP : ∑ j, (K j)ᴴ * K j = 1 :=
    (isTracePreserving_krausMap_iff K).mp (hΦ ▸ Φ.tracePreserving)
  let V : Matrix (κ × Fin r) ι ℂ := Matrix.of fun p i => K p.2 p.1 i
  refine ⟨r, V, ?_, fun X => ?_⟩
  · ext i₁ i₂
    calc
      (Vᴴ * V) i₁ i₂ = ∑ k : κ, ∑ j : Fin r, star (K j k i₁) * K j k i₂ := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rfl
      _ = ∑ j : Fin r, ∑ k : κ, star (K j k i₁) * K j k i₂ := Finset.sum_comm
      _ = (∑ j : Fin r, (K j)ᴴ * K j) i₁ i₂ := by
        rw [Matrix.sum_apply]
        rfl
      _ = (1 : Matrix ι ι ℂ) i₁ i₂ := by rw [hTP]
  · rw [← coe_toLinearMap, hΦ, krausMap_apply]
    ext k₁ k₂
    rw [Cslib.Quantum.partialTraceRight_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, V, Matrix.of_apply]

/-- **Trace-norm contractivity** under any CPTP channel: `‖Φ(X)‖₁ ≤ ‖X‖₁`. -/
theorem traceNorm_le (Φ : QuantumChannel ι κ) (X : Matrix ι ι ℂ) :
    (Φ X).traceNorm ≤ X.traceNorm := by
  obtain ⟨r, V, hV, hΦ⟩ := Φ.exists_stinespring
  rw [hΦ X]
  exact (traceNorm_partialTraceRight_le (V * X * Vᴴ)).trans_eq (traceNorm_isometry_conj hV X)

/-- **Data-processing inequality** for trace distance under any CPTP channel. -/
theorem traceDistance_le (Φ : QuantumChannel ι κ) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (Φ ρ) (Φ σ) ≤ traceDistance ρ σ := by
  unfold traceDistance
  rw [← Φ.map_sub]
  exact div_le_div_of_nonneg_right (Φ.traceNorm_le (ρ - σ)) (by norm_num)

/-- Left partial trace bundled as a quantum channel. -/
@[expose] noncomputable def partialTraceLeft (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] : QuantumChannel (ι × κ) κ :=
  let K : ι → Matrix κ (ι × κ) ℂ := fun i => Matrix.of fun k p => if p = (i, k) then 1 else 0
  ofKraus (r := ι) K <| by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hterm (i : ι) :
        ((K i)ᴴ * K i) (i₁, k₁) (i₂, k₂) =
          if i₁ = i ∧ i₂ = i ∧ k₁ = k₂ then (1 : ℂ) else 0 := by
      rw [Matrix.mul_apply]
      by_cases h1 : i₁ = i
      · subst h1
        rw [Finset.sum_eq_single k₁
          (fun k _ hk => by simp [K, Prod.mk.injEq, Ne.symm hk]) (by simp)]
        by_cases h2 : i₂ = i₁ <;> by_cases hk : k₁ = k₂ <;> simp [K, h2, hk, Ne.symm]
      · rw [Finset.sum_eq_zero fun k _ => by simp [K, h1]]
        simp [h1]
    simp_rw [hterm]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [Finset.sum_eq_single i₁ (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
      by_cases hk : k₁ = k₂ <;> simp [hk]
    · rw [Finset.sum_eq_zero fun i _ => by
        by_cases h : i₁ = i
        · subst h; simp [Ne.symm hi]
        · simp [h]]
      simp [hi]

@[simp] theorem partialTraceLeft_apply (X : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft ι κ X = Cslib.Quantum.partialTraceLeft X := by
  ext k₁ k₂
  rw [partialTraceLeft, ofKraus_apply, Cslib.Quantum.partialTraceLeft_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i
    (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single k₂ (fun b _ hb => by simp [hb]) (by simp)]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i
    (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single k₁ (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- Right partial trace bundled as a quantum channel. -/
@[expose] noncomputable def partialTraceRight (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] : QuantumChannel (ι × κ) ι :=
  let K : κ → Matrix ι (ι × κ) ℂ := fun k => Matrix.of fun i p => if p = (i, k) then 1 else 0
  ofKraus (r := κ) K <| by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hterm (k : κ) :
        ((K k)ᴴ * K k) (i₁, k₁) (i₂, k₂) =
          if k₁ = k ∧ k₂ = k ∧ i₁ = i₂ then (1 : ℂ) else 0 := by
      rw [Matrix.mul_apply]
      by_cases h1 : k₁ = k
      · subst h1
        rw [Finset.sum_eq_single i₁
          (fun i _ hi => by simp [K, Prod.mk.injEq, Ne.symm hi]) (by simp)]
        by_cases h2 : k₂ = k₁ <;> by_cases hi : i₁ = i₂ <;> simp [K, h2, hi, Ne.symm]
      · rw [Finset.sum_eq_zero fun i _ => by simp [K, h1]]
        simp [h1]
    simp_rw [hterm]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [Finset.sum_eq_single k₁ (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
      by_cases hi : i₁ = i₂ <;> simp [hi]
    · rw [Finset.sum_eq_zero fun k _ => by
        by_cases h : k₁ = k
        · subst h; simp [Ne.symm hk]
        · simp [h]]
      simp [hk]

@[simp] theorem partialTraceRight_apply (X : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight ι κ X = Cslib.Quantum.partialTraceRight X := by
  ext i₁ i₂
  rw [partialTraceRight, ofKraus_apply, Cslib.Quantum.partialTraceRight_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i₂
    (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i₁
    (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
  simp

end QuantumChannel

end QuantumChannel

end Cslib.Quantum
