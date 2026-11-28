/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Trace-Moment Spectral Norm Bounds for Real Matrices

Establishes the standard trace-moment method bounds relating the Euclidean (`L²`) operator norm of
a finite real matrix `A : Matrix α β ℝ` to the Schatten `2q`-norm `Tr((A Aᵀ)^q)^{1/(2q)}`, together
with a finite-sample Markov tail inequality for random matrices over any nonempty `Finset`.

## Main results

* `CslibFrontier.Matrix.trace_mul_transpose_pow_nonneg`: `0 ≤ ((A * Aᵀ) ^ q).trace` for every real
  matrix `A` and `q : ℕ`.
* `CslibFrontier.Matrix.l2_opNorm_pow_two_mul_le_trace`: `‖A‖ ^ (2 * q) ≤ ((A * Aᵀ) ^ q).trace`
  for every real matrix `A` and `1 ≤ q`.
* `CslibFrontier.Matrix.finset_spectralNorm_markov_bound`: for any nonempty finite sample space
  `Ω`, threshold `t > 0`, and `q ≥ 1`, the uniform fraction of samples `ω ∈ Ω` satisfying
  `t ≤ ‖M ω‖` is bounded by `(|Ω|⁻¹ * ∑ ω ∈ Ω, ((M ω * (M ω)ᵀ) ^ q).trace) / t ^ (2 * q)`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace CslibFrontier.Matrix

private lemma l2_opNorm_unitary_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℝ} (hU : U ∈ Matrix.unitaryGroup α ℝ) : ‖U‖ ≤ 1 := by
  have h1 : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self U, ← Matrix.star_eq_conjTranspose,
      Unitary.coe_star_mul_self ⟨U, hU⟩]
    by_cases hne : Nonempty α
    · rw [Matrix.l2_opNorm_def]
      have hid : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := α) (n := α)).trans
          LinearMap.toContinuousLinearMap) (1 : Matrix α α ℝ) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ α) := by
        ext x i; simp
      rw [hid, ContinuousLinearMap.norm_id]
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      have hx : x = 0 := by ext i; exact False.elim (hne ⟨i⟩)
      simp [hx]
  nlinarith [norm_nonneg U]

/-- For every real matrix `A : Matrix α β ℝ` and `q : ℕ`, `Tr((A * Aᵀ) ^ q) ≥ 0`. -/
theorem trace_mul_transpose_pow_nonneg {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (A : Matrix α β ℝ) (q : ℕ) :
    0 ≤ ((A * Aᵀ) ^ q).trace := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  let B : Matrix α α ℝ := A * Aᵀ
  have hB_psd : B.PosSemidef := by
    simpa [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  have hB : B.IsHermitian := hB_psd.isHermitian
  let U : Matrix α α ℝ := hB.eigenvectorUnitary
  let D : Matrix α α ℝ := Matrix.diagonal hB.eigenvalues
  have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hB_eq : B = U * D * Uᴴ := by
    simpa [U, D, Matrix.star_eq_conjTranspose] using hB.spectral_theorem
  have hpow : ∀ k : ℕ, B ^ k = U * D ^ k * Uᴴ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      exact (Unitary.coe_mul_star_self hB.eigenvectorUnitary).symm
    | succ k ih =>
      rw [pow_succ, ih, hB_eq, pow_succ]
      calc U * D ^ k * Uᴴ * (U * D * Uᴴ)
          = U * D ^ k * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ k * D) * Uᴴ := by
            rw [hU_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [show (A * Aᵀ) ^ q = B ^ q from rfl, hpow q, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (hB_psd.eigenvalues_nonneg i) q

/-- **Trace-moment spectral norm inequality**: for every real matrix `A : Matrix α β ℝ` and
`q ≥ 1`, `‖A‖ ^ (2 * q) ≤ Tr((A * Aᵀ) ^ q)`. -/
theorem l2_opNorm_pow_two_mul_le_trace {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ‖A‖ ^ (2 * q) ≤ ((A * Aᵀ) ^ q).trace := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  by_cases hne : Nonempty α
  · let B : Matrix α α ℝ := A * Aᵀ
    have hB_psd : B.PosSemidef := by
      simpa [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose A
    have hB : B.IsHermitian := hB_psd.isHermitian
    let U : Matrix α α ℝ := hB.eigenvectorUnitary
    let D : Matrix α α ℝ := Matrix.diagonal hB.eigenvalues
    have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
    have hB_eq : B = U * D * Uᴴ := by
      simpa [U, D, Matrix.star_eq_conjTranspose] using hB.spectral_theorem
    have hB_norm : ‖B‖ = ‖A‖ ^ 2 := by
      have h1 : B = (Aᵀ)ᴴ * Aᵀ := by simp [B, Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [h1, Matrix.l2_opNorm_conjTranspose_mul_self Aᵀ]
      have h2 : ‖Aᵀ‖ = ‖A‖ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A
      rw [h2, sq]
    have hU_le : ‖U‖ ≤ 1 := l2_opNorm_unitary_le_one hB.eigenvectorUnitary.property
    have hUstar_le : ‖Uᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]; exact hU_le
    have hB_le_D : ‖B‖ ≤ ‖hB.eigenvalues‖ := by
      calc ‖B‖ = ‖U * D * Uᴴ‖ := by rw [hB_eq]
        _ ≤ ‖U * D‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖U‖ * ‖D‖) * ‖Uᴴ‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ (1 * ‖D‖) * 1 := by gcongr
        _ = ‖hB.eigenvalues‖ := by rw [one_mul, mul_one, Matrix.l2_opNorm_diagonal]
    have hpow : ∀ k : ℕ, B ^ k = U * D ^ k * Uᴴ := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, mul_one]
        exact (Unitary.coe_mul_star_self hB.eigenvectorUnitary).symm
      | succ k ih =>
        rw [pow_succ, ih, hB_eq, pow_succ]
        calc U * D ^ k * Uᴴ * (U * D * Uᴴ)
            = U * D ^ k * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (D ^ k * D) * Uᴴ := by
              rw [hU_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    have htrace : ((A * Aᵀ) ^ q).trace = ∑ i : α, hB.eigenvalues i ^ q := by
      simp only [show (A * Aᵀ) ^ q = B ^ q from rfl, hpow q, Matrix.trace_mul_cycle, hU_mul,
        Matrix.one_mul, D, Matrix.diagonal_pow, Matrix.trace_diagonal, Pi.pow_apply]
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : α => ‖hB.eigenvalues i‖)
    have hpi_le : ‖hB.eigenvalues‖ ≤ hB.eigenvalues i₀ := by
      have h1 : ‖hB.eigenvalues‖ ≤ ‖hB.eigenvalues i₀‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i
        rw [← hi₀]
        exact Finset.le_sup' (fun j : α => ‖hB.eigenvalues j‖) (Finset.mem_univ i)
      rwa [Real.norm_of_nonneg (hB_psd.eigenvalues_nonneg i₀)] at h1
    rw [htrace, pow_mul, ← hB_norm]
    calc ‖B‖ ^ q ≤ (hB.eigenvalues i₀) ^ q :=
          pow_le_pow_left₀ (norm_nonneg _) (hB_le_D.trans hpi_le) q
      _ ≤ ∑ i : α, hB.eigenvalues i ^ q :=
          Finset.single_le_sum (fun i _ => pow_nonneg (hB_psd.eigenvalues_nonneg i) q)
            (Finset.mem_univ i₀)
  · have hA0 : ‖A‖ = 0 := by
      rw [Matrix.l2_opNorm_def]
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x => ?_) (norm_nonneg _)
      have hz : ((Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap x) = 0 := by
        ext i; exact False.elim (hne ⟨i⟩)
      simp [hz]
    rw [hA0, zero_pow (by omega), show ((A * Aᵀ) ^ q).trace = 0 from by
      simp [Matrix.trace, Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)]]

/-- **Finite-sample trace-moment Markov bound**: over any nonempty finite set `Ω`, for any
matrix-valued function `M : γ → Matrix α β ℝ`, `q ≥ 1`, and threshold `t > 0`, the fraction of
samples `ω ∈ Ω` with `t ≤ ‖M ω‖` is at most
`((|Ω|⁻¹ * ∑ ω ∈ Ω, ((M ω * (M ω)ᵀ) ^ q).trace) / t ^ (2 * q))`. -/
theorem finset_spectralNorm_markov_bound {γ α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (Ω : Finset γ) (hne : Ω.Nonempty)
    (M : γ → Matrix α β ℝ) {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    (by classical exact ((Ω.filter fun ω => t ≤ ‖M ω‖).card : ℝ) / (Ω.card : ℝ)) ≤
      ((Ω.card : ℝ)⁻¹ * ∑ ω ∈ Ω, ((M ω * (M ω)ᵀ) ^ q).trace) / t ^ (2 * q) := by
  classical
  have hcard_pos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hne.card_pos
  have htpow : 0 < t ^ (2 * q) := pow_pos ht (2 * q)
  have hsum : ((Ω.filter fun ω => t ≤ ‖M ω‖).card : ℝ) * t ^ (2 * q) ≤
      ∑ ω ∈ Ω, ((M ω * (M ω)ᵀ) ^ q).trace := by
    calc ((Ω.filter fun ω => t ≤ ‖M ω‖).card : ℝ) * t ^ (2 * q)
        = ∑ _ω ∈ Ω.filter (fun ω => t ≤ ‖M ω‖), t ^ (2 * q) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Ω.filter (fun ω => t ≤ ‖M ω‖), ((M ω * (M ω)ᵀ) ^ q).trace := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hle : t ≤ ‖M ω‖ := (Finset.mem_filter.mp hω).2
          exact (pow_le_pow_left₀ ht.le hle (2 * q)).trans
            (l2_opNorm_pow_two_mul_le_trace _ hq)
      _ ≤ ∑ ω ∈ Ω, ((M ω * (M ω)ᵀ) ^ q).trace :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun ω _ _ => trace_mul_transpose_pow_nonneg _ q
  rw [div_le_div_iff₀ hcard_pos htpow]
  have hmul : (Ω.card : ℝ) * ((Ω.card : ℝ)⁻¹ * ∑ ω ∈ Ω, ((M ω * (M ω)ᵀ) ^ q).trace) =
      ∑ ω ∈ Ω, ((M ω * (M ω)ᵀ) ^ q).trace := by
    rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
  rw [mul_comm ((Ω.card : ℝ)⁻¹ * _), hmul]
  exact hsum

end CslibFrontier.Matrix
