/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate (Cslib, normalized Frobenius spectral rounding and contraction stability)

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Frobenius Spectral Rounding and Contraction Stability

This module provides normalized trace and normalized Frobenius (dimension-averaged Hilbert–Schmidt)
norm estimates for finite-dimensional complex matrices, together with spectral rounding of
approximately involutive Hermitian matrices to orthogonal projectors.

## Main definitions

* `CslibFrontier.Matrix.normTrace`: dimension-normalized trace `Tr(M) / |ι|`.
* `CslibFrontier.Matrix.hsInner`: normalized Hilbert–Schmidt inner product `Tr(Aᴴ B) / |ι|`.
* `CslibFrontier.Matrix.normFrob`: normalized Frobenius norm `√(Re(Tr(Aᴴ A) / |ι|))`.
* `CslibFrontier.Matrix.IsHermitianContraction`: Hermitian matrix satisfying `A² ≤ I`.
* `CslibFrontier.Matrix.IsBinaryInvolution`: Hermitian matrix satisfying `A² = I`.
* `CslibFrontier.Matrix.IsOrthogonalProjector`: Hermitian idempotent matrix (`Pᴴ = P`, `P² = P`).

## Main results

* `CslibFrontier.Matrix.normFrob_mul_sub_mul_le`: stability of products of contractions under
  normalized Frobenius approximation.
* `CslibFrontier.Matrix.normFrob_sq_sub_one_sq_le`: `‖Q² - I‖_2² ≤ 2 (1 - Tr̄(Q²))` for Hermitian
  contractions.
* `CslibFrontier.Matrix.exists_projector_pair_approx_sub_sq`: spectral rounding of any Hermitian
  matrix `A` to complementary orthogonal projectors `P₀, P₁` with `‖A - (P₀ - P₁)‖_2 ≤ ‖A² - I‖_2`.
* `CslibFrontier.Matrix.normFrob_sub_one_le_sq_sub_one_of_posSemidef`: `‖H - I‖_2 ≤ ‖H² - I‖_2`
  for positive semidefinite matrices.
-/

public section

namespace CslibFrontier.Matrix

open _root_.Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder

variable {ι : Type*}

/-- Dimension-normalized trace `Tr̄(M) = Tr(M) / |ι|`. -/
noncomputable def normTrace [Fintype ι] (M : Matrix ι ι ℂ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * M.trace

/-- Dimension-normalized Hilbert–Schmidt inner product `⟨A, B⟩ = Tr̄(Aᴴ B)`. -/
noncomputable def hsInner [Fintype ι] (A B : Matrix ι ι ℂ) : ℂ :=
  normTrace (Aᴴ * B)

/-- Dimension-normalized Frobenius norm `‖A‖_2 = √(Re(Tr̄(Aᴴ A)))`. -/
noncomputable def normFrob [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (hsInner A A).re

/-- A Hermitian contraction (`Aᴴ = A` and `1 - A² ≥ 0`). -/
structure IsHermitianContraction [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop where
  /-- `A` is Hermitian. -/
  isHermitian : A.IsHermitian
  /-- `1 - A * A` is positive semidefinite. -/
  posSemidef_one_sub_sq : (1 - A * A).PosSemidef

/-- A Hermitian involution (`Aᴴ = A` and `A² = 1`). -/
structure IsBinaryInvolution [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop where
  /-- `A` is Hermitian. -/
  isHermitian : A.IsHermitian
  /-- `A` squares to the identity matrix. -/
  mul_self : A * A = 1

/-- An orthogonal projector (`Pᴴ = P` and `P² = P`). -/
structure IsOrthogonalProjector [Fintype ι] (P : Matrix ι ι ℂ) : Prop where
  /-- `P` is Hermitian. -/
  isHermitian : P.IsHermitian
  /-- `P` is idempotent. -/
  mul_self : P * P = P

private theorem normTrace_sub [Fintype ι] (A B : Matrix ι ι ℂ) :
    normTrace (A - B) = normTrace A - normTrace B := by
  simp only [normTrace, trace_sub, mul_sub]

private theorem normTrace_smul [Fintype ι] (c : ℂ) (A : Matrix ι ι ℂ) :
    normTrace (c • A) = c * normTrace A := by
  simp only [normTrace, trace_smul, smul_eq_mul]; ring

private theorem normTrace_one [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    normTrace (1 : Matrix ι ι ℂ) = 1 := by
  simp only [normTrace, trace_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem normTrace_re_nonneg_of_posSemidef [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : 0 ≤ (normTrace A).re := by
  rw [normTrace, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Complex.nonneg_iff.mp hA.trace_nonneg).1

/-- Nonnegativity of `normFrob`. -/
theorem normFrob_nonneg [Fintype ι] (A : Matrix ι ι ℂ) : 0 ≤ normFrob A :=
  Real.sqrt_nonneg _

/-- Entrywise expansion of `normFrob A ^ 2`. -/
theorem normFrob_sq_eq_sum_norm_sq [Fintype ι] (A : Matrix ι ι ℂ) :
    normFrob A ^ 2 = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
  have hre : (hsInner A A).re = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
    rw [hsInner, normTrace, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [normFrob, Real.sq_sqrt (by rw [hre]; positivity), hre]

/-- `normFrob A ^ 2 = (hsInner A A).re`. -/
theorem normFrob_sq [Fintype ι] (A : Matrix ι ι ℂ) : normFrob A ^ 2 = (hsInner A A).re := by
  rw [normFrob, Real.sq_sqrt]
  exact normTrace_re_nonneg_of_posSemidef (posSemidef_conjTranspose_mul_self A)

/-- `normFrob (1 : Matrix ι ι ℂ) = 1` on a nonempty finite index type. -/
theorem normFrob_one [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    normFrob (1 : Matrix ι ι ℂ) = 1 := by
  rw [normFrob, hsInner, conjTranspose_one, Matrix.one_mul, normTrace_one, Complex.one_re,
    Real.sqrt_one]

/-- `normFrob` is invariant under conjugate transpose. -/
theorem normFrob_conjTranspose [Fintype ι] (A : Matrix ι ι ℂ) : normFrob Aᴴ = normFrob A := by
  rw [← sq_eq_sq₀ (normFrob_nonneg _) (normFrob_nonneg _), normFrob_sq_eq_sum_norm_sq,
    normFrob_sq_eq_sum_norm_sq]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [conjTranspose_apply]

/-- Triangle inequality for `normFrob`. -/
theorem normFrob_add_le [Fintype ι] (A B : Matrix ι ι ℂ) :
    normFrob (A + B) ≤ normFrob A + normFrob B := by
  let v (M : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun p => M p.1 p.2
  have hnorm (M : Matrix ι ι ℂ) :
      normFrob M = Real.sqrt ((Fintype.card ι : ℝ)⁻¹) * ‖v M‖ := by
    rw [← sq_eq_sq₀ (normFrob_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _)), normFrob_sq_eq_sum_norm_sq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [hnorm (A + B), hnorm A, hnorm B, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le (v A) (v B)) (Real.sqrt_nonneg _)

/-- Unitary conjugation invariance of `normFrob`. -/
theorem normFrob_conj_unitary [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    normFrob (U * A * Uᴴ) = normFrob A := by
  have hUU : U * Uᴴ = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU
  have hUHU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  rw [← sq_eq_sq₀ (normFrob_nonneg _) (normFrob_nonneg _), normFrob_sq, normFrob_sq, hsInner,
    hsInner, normTrace, normTrace]
  congr 2
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (U * (Aᴴ * Uᴴ) * (U * A * Uᴴ)).trace
      = (U * (Aᴴ * (Uᴴ * U) * A) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (U * (Aᴴ * A) * Uᴴ).trace := by rw [hUHU, Matrix.mul_one]
    _ = (Uᴴ * U * (Aᴴ * A)).trace := by rw [trace_mul_cycle]
    _ = (Aᴴ * A).trace := by rw [hUHU, Matrix.one_mul]

/-- Left multiplication by a matrix with `Aᴴ A ≤ c² I` scales `normFrob` by at most `c`. -/
theorem normFrob_mul_le_of_posSemidef_sub [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 ≤ c) {A : Matrix ι ι ℂ}
    (hA : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Aᴴ * A).PosSemidef) (B : Matrix ι ι ℂ) :
    normFrob (A * B) ≤ c * normFrob B := by
  rw [← sq_le_sq₀ (normFrob_nonneg _) (mul_nonneg hc (normFrob_nonneg _)), mul_pow,
    normFrob_sq, normFrob_sq, hsInner, hsInner]
  have hpsd : (Bᴴ * ((((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Aᴴ * A)) * B).PosSemidef :=
    hA.conjTranspose_mul_mul_same B
  have hnn := normTrace_re_nonneg_of_posSemidef hpsd
  have hexp : Bᴴ * ((((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Aᴴ * A)) * B =
      ((c ^ 2 : ℝ) : ℂ) • (Bᴴ * B) - (A * B)ᴴ * (A * B) := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hexp, normTrace_sub, normTrace_smul, Complex.sub_re, Complex.re_ofReal_mul] at hnn
  linarith

/-- Right multiplication by a matrix with `A Aᴴ ≤ c² I` scales `normFrob` by at most `c`. -/
theorem normFrob_mul_right_le_of_posSemidef_sub [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 ≤ c) {A : Matrix ι ι ℂ}
    (hA : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - A * Aᴴ).PosSemidef) (B : Matrix ι ι ℂ) :
    normFrob (B * A) ≤ c * normFrob B := by
  rw [← normFrob_conjTranspose, conjTranspose_mul, ← normFrob_conjTranspose B]
  have hA' : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (Aᴴ)ᴴ * Aᴴ).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hA
  exact normFrob_mul_le_of_posSemidef_sub hc hA' Bᴴ

/-- Stability of matrix multiplication under normalized Frobenius approximation: if `A₁` and `B₂`
are Hermitian contractions, then `‖A₁ B₁ - A₂ B₂‖_2 ≤ ‖B₁ - B₂‖_2 + ‖A₁ - A₂‖_2`. -/
theorem normFrob_mul_sub_mul_le [Fintype ι] [DecidableEq ι]
    {A₁ B₁ A₂ B₂ : Matrix ι ι ℂ}
    (hA₁ : IsHermitianContraction A₁) (hB₂ : IsHermitianContraction B₂) :
    normFrob (A₁ * B₁ - A₂ * B₂) ≤ normFrob (B₁ - B₂) + normFrob (A₁ - A₂) := by
  have hsplit : A₁ * B₁ - A₂ * B₂ = A₁ * (B₁ - B₂) + (A₁ - A₂) * B₂ := by
    rw [mul_sub, sub_mul]; abel
  have hL : normFrob (A₁ * (B₁ - B₂)) ≤ normFrob (B₁ - B₂) := by
    have h1 : (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - A₁ᴴ * A₁).PosSemidef := by
      simpa only [one_pow, Complex.ofReal_one, one_smul, hA₁.isHermitian.eq] using
        hA₁.posSemidef_one_sub_sq
    simpa only [one_mul] using normFrob_mul_le_of_posSemidef_sub zero_le_one h1 (B₁ - B₂)
  have hR : normFrob ((A₁ - A₂) * B₂) ≤ normFrob (A₁ - A₂) := by
    have h1 : (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - B₂ * B₂ᴴ).PosSemidef := by
      simpa only [one_pow, Complex.ofReal_one, one_smul, hB₂.isHermitian.eq] using
        hB₂.posSemidef_one_sub_sq
    simpa only [one_mul] using normFrob_mul_right_le_of_posSemidef_sub zero_le_one h1 (A₁ - A₂)
  rw [hsplit]
  exact (normFrob_add_le _ _).trans (add_le_add hL hR)

/-- For any Hermitian contraction `Q`, `‖Q² - I‖_2² ≤ 2 (1 - Tr̄(Q²))`. -/
theorem normFrob_sq_sub_one_sq_le [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι ℂ} (hQ : IsHermitianContraction Q) :
    normFrob (Q * Q - 1) ^ 2 ≤ 2 * (1 - (normTrace (Q * Q)).re) := by
  have hQ2_le : (normTrace (Q * Q * (Q * Q))).re ≤ (normTrace (Q * Q)).re := by
    have hpsd : (Q * (1 - Q * Q) * Q).PosSemidef := by
      simpa only [hQ.isHermitian.eq] using hQ.posSemidef_one_sub_sq.conjTranspose_mul_mul_same Q
    have hnn := normTrace_re_nonneg_of_posSemidef hpsd
    have hexp : Q * (1 - Q * Q) * Q = Q * Q - Q * Q * (Q * Q) := by
      rw [mul_sub, sub_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hexp, normTrace_sub, Complex.sub_re] at hnn
    linarith
  have hle1 : (normTrace (Q * Q)).re ≤ 1 := by
    have hnn := normTrace_re_nonneg_of_posSemidef hQ.posSemidef_one_sub_sq
    rw [normTrace_sub, normTrace_one, Complex.sub_re, Complex.one_re] at hnn
    linarith
  have hsq : normFrob (Q * Q - 1) ^ 2 =
      (normTrace (Q * Q * (Q * Q))).re + 1 - 2 * (normTrace (Q * Q)).re := by
    rw [normFrob_sq, hsInner, conjTranspose_sub, conjTranspose_mul, conjTranspose_one,
      hQ.isHermitian.eq, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      normTrace_sub, normTrace_sub, normTrace_sub, normTrace_one, Complex.sub_re, Complex.sub_re,
      Complex.sub_re, Complex.one_re]
    ring
  linarith

/-- Spectral rounding of a Hermitian matrix `A` to complementary orthogonal projectors `P₀, P₁`
satisfying `P₀ + P₁ = 1`, `P₀ P₁ = 0`, `(P₀ - P₁)² = 1`, and
`‖A - (P₀ - P₁)‖_2 ≤ ‖A² - 1‖_2`. -/
theorem exists_projector_pair_approx_sub_sq [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ P₀ P₁ : Matrix ι ι ℂ,
      IsOrthogonalProjector P₀ ∧ IsOrthogonalProjector P₁ ∧ P₀ + P₁ = 1 ∧ P₀ * P₁ = 0 ∧
      IsBinaryInvolution (P₀ - P₁) ∧
      normFrob (A - (P₀ - P₁)) ≤ normFrob (A * A - 1) := by
  set U : Matrix ι ι ℂ := ↑hA.eigenvectorUnitary
  have hU : U ∈ unitaryGroup ι ℂ := hA.eigenvectorUnitary.property
  have hUU : U * Uᴴ = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU
  have hUHU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  set lam : ι → ℝ := hA.eigenvalues
  have hA_eq : A = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      star_eq_conjTranspose] using hA.spectral_theorem
  let d0 : ι → ℂ := fun i => if 0 ≤ lam i then 1 else 0
  let d1 : ι → ℂ := fun i => if 0 ≤ lam i then 0 else 1
  let P₀ : Matrix ι ι ℂ := U * diagonal d0 * Uᴴ
  let P₁ : Matrix ι ι ℂ := U * diagonal d1 * Uᴴ
  have hd0_star : ∀ i, star (d0 i) = d0 i := fun i => by simp only [d0]; split_ifs <;> simp
  have hd1_star : ∀ i, star (d1 i) = d1 i := fun i => by simp only [d1]; split_ifs <;> simp
  have hP0_proj : IsOrthogonalProjector P₀ := by
    refine ⟨?_, ?_⟩
    · change (U * diagonal d0 * Uᴴ)ᴴ = U * diagonal d0 * Uᴴ
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose]
      have hstar : star d0 = d0 := funext hd0_star
      rw [hstar, Matrix.mul_assoc]
    · calc (U * diagonal d0 * Uᴴ) * (U * diagonal d0 * Uᴴ)
          = U * diagonal d0 * (Uᴴ * U) * diagonal d0 * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal d0 * diagonal d0) * Uᴴ := by
            rw [hUHU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal d0 * Uᴴ := by
            rw [diagonal_mul_diagonal]
            congr 2; congr 1; funext i; simp only [d0]; split_ifs <;> simp
  have hP1_proj : IsOrthogonalProjector P₁ := by
    refine ⟨?_, ?_⟩
    · change (U * diagonal d1 * Uᴴ)ᴴ = U * diagonal d1 * Uᴴ
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose]
      have hstar : star d1 = d1 := funext hd1_star
      rw [hstar, Matrix.mul_assoc]
    · calc (U * diagonal d1 * Uᴴ) * (U * diagonal d1 * Uᴴ)
          = U * diagonal d1 * (Uᴴ * U) * diagonal d1 * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal d1 * diagonal d1) * Uᴴ := by
            rw [hUHU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal d1 * Uᴴ := by
            rw [diagonal_mul_diagonal]
            congr 2; congr 1; funext i; simp only [d1]; split_ifs <;> simp
  have hsum : P₀ + P₁ = 1 := by
    calc U * diagonal d0 * Uᴴ + U * diagonal d1 * Uᴴ
        = U * (diagonal d0 + diagonal d1) * Uᴴ := by rw [← add_mul, ← mul_add]
      _ = U * 1 * Uᴴ := by
          congr 2; ext i j; by_cases h : i = j
          · subst h; simp only [Matrix.add_apply, diagonal_apply_eq, Matrix.one_apply_eq, d0, d1]
            split_ifs <;> simp
          · simp [h]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hmul0 : P₀ * P₁ = 0 := by
    calc (U * diagonal d0 * Uᴴ) * (U * diagonal d1 * Uᴴ)
        = U * (diagonal d0 * diagonal d1) * Uᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul]
      _ = U * 0 * Uᴴ := by
          congr 2; rw [diagonal_mul_diagonal]
          ext i j; by_cases h : i = j
          · subst h; simp only [diagonal_apply_eq, Matrix.zero_apply, d0, d1]; split_ifs <;> simp
          · simp [h]
      _ = 0 := by simp
  have hmul10 : P₁ * P₀ = 0 := by
    have h := congrArg Matrix.conjTranspose hmul0
    rwa [conjTranspose_mul, hP0_proj.isHermitian.eq, hP1_proj.isHermitian.eq,
      conjTranspose_zero] at h
  have hbin : IsBinaryInvolution (P₀ - P₁) := by
    refine ⟨hP0_proj.isHermitian.sub hP1_proj.isHermitian, ?_⟩
    rw [sub_mul, mul_sub, mul_sub, hP0_proj.mul_self, hP1_proj.mul_self, hmul0, hmul10]
    simpa [sub_zero, sub_neg_eq_add] using hsum
  refine ⟨P₀, P₁, hP0_proj, hP1_proj, hsum, hmul0, hbin, ?_⟩
  rw [← sq_le_sq₀ (normFrob_nonneg _) (normFrob_nonneg _)]
  have hdiff : A - (P₀ - P₁) =
      U * diagonal (fun i => ((lam i - if 0 ≤ lam i then 1 else -1 : ℝ) : ℂ)) * Uᴴ := by
    have h1 : P₀ - P₁ =
        U * diagonal (fun i => ((if 0 ≤ lam i then (1 : ℝ) else -1 : ℝ) : ℂ)) * Uᴴ := by
      calc U * diagonal d0 * Uᴴ - U * diagonal d1 * Uᴴ
          = U * (diagonal d0 - diagonal d1) * Uᴴ := by rw [← sub_mul, ← mul_sub]
        _ = U * diagonal (fun i => ((if 0 ≤ lam i then (1 : ℝ) else -1 : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j; by_cases h : i = j <;> simp [h, d0, d1]; split_ifs <;> simp
    rw [hA_eq, h1, ← sub_mul, ← mul_sub]
    congr 2; ext i j; by_cases h : i = j <;> simp [h]
  have hsq_eq : A * A - 1 = U * diagonal (fun i => ((lam i ^ 2 - 1 : ℝ) : ℂ)) * Uᴴ := by
    calc A * A - 1
        = U * (diagonal (fun i => (lam i : ℂ)) * diagonal (fun i => (lam i : ℂ))) * Uᴴ -
            U * (1 : Matrix ι ι ℂ) * Uᴴ := by
          rw [hA_eq, Matrix.mul_one, hUU]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul]
      _ = U * (diagonal (fun i => (lam i : ℂ)) * diagonal (fun i => (lam i : ℂ)) - 1) * Uᴴ := by
          rw [← sub_mul, ← mul_sub]
      _ = U * diagonal (fun i => ((lam i ^ 2 - 1 : ℝ) : ℂ)) * Uᴴ := by
          congr 2; rw [diagonal_mul_diagonal]
          ext i j; by_cases h : i = j <;> simp [h, sq]
  rw [hdiff, hsq_eq, normFrob_conj_unitary hU, normFrob_conj_unitary hU,
    normFrob_sq_eq_sum_norm_sq, normFrob_sq_eq_sum_norm_sq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    split_ifs with h
    · have h2 : (lam i - 1) ^ 2 * 1 ≤ (lam i - 1) ^ 2 * (lam i + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      linarith
    · push Not at h
      have h2 : (lam i - -1) ^ 2 * 1 ≤ (lam i - -1) ^ 2 * (lam i - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      linarith
  · simp [diagonal_apply_ne _ hij]

/-- For any positive semidefinite matrix `H`, `‖H - 1‖_2 ≤ ‖H² - 1‖_2`. -/
theorem normFrob_sub_one_le_sq_sub_one_of_posSemidef [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    normFrob (H - 1) ≤ normFrob (H * H - 1) := by
  set U : Matrix ι ι ℂ := ↑hH.isHermitian.eigenvectorUnitary
  have hU : U ∈ unitaryGroup ι ℂ := hH.isHermitian.eigenvectorUnitary.property
  have hUU : U * Uᴴ = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU
  have hUHU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  set lam : ι → ℝ := hH.isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hH.eigenvalues_nonneg
  have hH_eq : H = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      star_eq_conjTranspose] using hH.isHermitian.spectral_theorem
  have h1 : H - 1 = U * diagonal (fun i => ((lam i - 1 : ℝ) : ℂ)) * Uᴴ := by
    calc H - 1
        = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ - U * (1 : Matrix ι ι ℂ) * Uᴴ := by
          rw [hH_eq, Matrix.mul_one, hUU]
      _ = U * (diagonal (fun i => (lam i : ℂ)) - 1) * Uᴴ := by rw [← sub_mul, ← mul_sub]
      _ = U * diagonal (fun i => ((lam i - 1 : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext i j; by_cases h : i = j <;> simp [h]
  have h2 : H * H - 1 = U * diagonal (fun i => ((lam i ^ 2 - 1 : ℝ) : ℂ)) * Uᴴ := by
    calc H * H - 1
        = U * (diagonal (fun i => (lam i : ℂ)) * diagonal (fun i => (lam i : ℂ))) * Uᴴ -
            U * (1 : Matrix ι ι ℂ) * Uᴴ := by
          rw [hH_eq, Matrix.mul_one, hUU]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul]
      _ = U * (diagonal (fun i => (lam i : ℂ)) * diagonal (fun i => (lam i : ℂ)) - 1) * Uᴴ := by
          rw [← sub_mul, ← mul_sub]
      _ = U * diagonal (fun i => ((lam i ^ 2 - 1 : ℝ) : ℂ)) * Uᴴ := by
          congr 2; rw [diagonal_mul_diagonal]
          ext i j; by_cases h : i = j <;> simp [h, sq]
  rw [← sq_le_sq₀ (normFrob_nonneg _) (normFrob_nonneg _), h1, h2,
    normFrob_conj_unitary hU, normFrob_conj_unitary hU,
    normFrob_sq_eq_sum_norm_sq, normFrob_sq_eq_sum_norm_sq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnn := hlam i
    have hmul : (lam i - 1) ^ 2 * 1 ≤ (lam i - 1) ^ 2 * (lam i + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    linarith
  · simp [diagonal_apply_ne _ hij]

end CslibFrontier.Matrix
